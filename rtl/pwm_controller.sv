`ifndef PWM_CONTROLLER_SV
`define PWM_CONTROLLER_SV
// Copyright (c) 2025-2026 Vyges. SPDX-License-Identifier: Apache-2.0
//
// pwm_controller: up to eight independent PWM channels behind an APB port.
// Each channel has its own period, duty cycle, phase, dead time, complementary output and polarity.
// Everything runs on pclk_i. sync_i and fault_i may come from any clock.

module pwm_controller #(
    parameter int NUM_CHANNELS   = 8,   // 1 to 8
    parameter int FREQ_WIDTH     = 24,  // period counter, 16 to 32
    parameter int DUTY_WIDTH     = 16,  // duty cycle as a fraction of the period, 12 to 20
    parameter int PHASE_WIDTH    = 16,  // phase as a fraction of the period, 12 to 20
    parameter int APB_ADDR_WIDTH = 12   // 9 to 16
) (
    input  logic                      pclk_i,
    input  logic                      preset_n_i,

    input  logic                      psel_i,
    input  logic                      penable_i,
    input  logic                      pwrite_i,
    input  logic [APB_ADDR_WIDTH-1:0] paddr_i,
    input  logic [31:0]               pwdata_i,
    output logic [31:0]               prdata_o,
    output logic                      pready_o,
    output logic                      pslverr_o,

    output logic [NUM_CHANNELS-1:0]   pwm_o,
    output logic [NUM_CHANNELS-1:0]   pwm_n_o,

    input  logic                      sync_i,
    output logic                      sync_o,
    input  logic                      fault_i,
    output logic                      fault_o,
    output logic                      irq_o,
    output logic                      busy_o
);

    if (NUM_CHANNELS < 1 || NUM_CHANNELS > 8) begin : g_bad_channels
        $error("pwm_controller: NUM_CHANNELS must be 1 to 8");
    end
    if (APB_ADDR_WIDTH < 9) begin : g_bad_addr
        $error("pwm_controller: APB_ADDR_WIDTH must be at least 9");
    end

    logic [NUM_CHANNELS-1:0]                  enable, comp_en, inv, inv_n, cfg_changed;
    logic [NUM_CHANNELS-1:0][FREQ_WIDTH-1:0]  period;
    logic [NUM_CHANNELS-1:0][DUTY_WIDTH-1:0]  duty;
    logic [NUM_CHANNELS-1:0][PHASE_WIDTH-1:0] phase;
    logic [NUM_CHANNELS-1:0][15:0]            deadtime;
    logic [NUM_CHANNELS-1:0]                  running, period_start, period_done;
    logic [7:0]                               prescale;
    logic [2:0]                               sync_source;
    logic                                     sync_mode, sync_soft, restart;
    logic                                     fault_en, fault_clear, fault_latched, fault_seen, fault_event;
    logic                                     stop, gate_off;
    logic [NUM_CHANNELS-1:0]                  irq_ch_pending, irq_ch_enable, irq_ch_clear;
    logic                                     irq_fault_pending, irq_fault_enable, irq_fault_clear;

    pwm_apb_slave #(
        .NUM_CHANNELS(NUM_CHANNELS), .FREQ_WIDTH(FREQ_WIDTH), .DUTY_WIDTH(DUTY_WIDTH),
        .PHASE_WIDTH(PHASE_WIDTH), .APB_ADDR_WIDTH(APB_ADDR_WIDTH)
    ) u_regs (
        .pclk_i, .preset_n_i, .psel_i, .penable_i, .pwrite_i, .paddr_i, .pwdata_i, .prdata_o, .pready_o, .pslverr_o,
        .enable_o(enable), .comp_en_o(comp_en), .inv_o(inv), .inv_n_o(inv_n), .cfg_changed_o(cfg_changed),
        .period_o(period), .duty_o(duty), .phase_o(phase), .deadtime_o(deadtime), .prescale_o(prescale),
        .sync_mode_o(sync_mode), .sync_source_o(sync_source), .sync_soft_o(sync_soft),
        .fault_en_o(fault_en), .fault_clear_o(fault_clear), .fault_latched_i(fault_latched),
        .fault_seen_i(fault_seen), .running_i(running), .stop_i(stop),
        .irq_ch_enable_o(irq_ch_enable), .irq_ch_clear_o(irq_ch_clear), .irq_ch_pending_i(irq_ch_pending),
        .irq_fault_enable_o(irq_fault_enable), .irq_fault_clear_o(irq_fault_clear),
        .irq_fault_pending_i(irq_fault_pending)
    );

    // Duty and phase are fractions of the period; one small serial multiplier turns them into counts.
    logic                          scale_idle, scale_valid;
    logic [2:0]                    scale_channel;
    logic [FREQ_WIDTH-1:0]         scale_period, scale_on, scale_offset;

    pwm_scaler #(
        .NUM_CHANNELS(NUM_CHANNELS), .FREQ_WIDTH(FREQ_WIDTH), .DUTY_WIDTH(DUTY_WIDTH), .PHASE_WIDTH(PHASE_WIDTH)
    ) u_scaler (
        .pclk_i, .preset_n_i, .changed_i(cfg_changed), .period_i(period), .duty_i(duty), .phase_i(phase),
        .idle_o(scale_idle), .valid_o(scale_valid), .channel_o(scale_channel),
        .period_o(scale_period), .on_o(scale_on), .offset_o(scale_offset)
    );

    // Common prescaler: one step every prescale + 1 clocks.
    logic [7:0] prescale_cnt;
    logic       tick;
    assign tick = (prescale_cnt >= prescale);
    always_ff @(posedge pclk_i or negedge preset_n_i) begin
        if (!preset_n_i)          prescale_cnt <= '0;
        else if (restart || tick) prescale_cnt <= '0;
        else                      prescale_cnt <= prescale_cnt + 8'd1;
    end

    for (genvar c = 0; c < NUM_CHANNELS; c++) begin : g_channel
        pwm_channel #(.FREQ_WIDTH(FREQ_WIDTH)) u_channel (
            .pclk_i, .preset_n_i, .tick_i(tick),
            .enable_i(enable[c]), .stop_i(stop), .restart_i(restart), .ready_i(scale_idle),
            .load_i(scale_valid && scale_channel == 3'(c)),
            .period_i(scale_period), .on_i(scale_on), .offset_i(scale_offset),
            .deadtime_i(deadtime[c]), .comp_en_i(comp_en[c]), .inv_i(inv[c]), .inv_n_i(inv_n[c]),
            .gate_off_i(gate_off), .pwm_o(pwm_o[c]), .pwm_n_o(pwm_n_o[c]),
            .running_o(running[c]), .period_start_o(period_start[c]), .period_done_o(period_done[c])
        );
    end

    pwm_sync_controller #(.NUM_CHANNELS(NUM_CHANNELS)) u_sync (
        .pclk_i, .preset_n_i, .sync_mode_i(sync_mode), .source_i(sync_source), .soft_i(sync_soft),
        .sync_i, .period_start_i(period_start), .restart_o(restart), .sync_o
    );

    pwm_fault_protection u_fault (
        .pclk_i, .preset_n_i, .enable_i(fault_en), .clear_i(fault_clear), .fault_i,
        .seen_o(fault_seen), .event_o(fault_event), .latched_o(fault_latched), .stop_o(stop), .gate_off_o(gate_off)
    );

    pwm_irq_controller #(.NUM_CHANNELS(NUM_CHANNELS)) u_irq (
        .pclk_i, .preset_n_i, .channel_set_i(period_done), .channel_clear_i(irq_ch_clear),
        .channel_enable_i(irq_ch_enable), .channel_pending_o(irq_ch_pending),
        .fault_set_i(fault_event), .fault_clear_i(irq_fault_clear), .fault_enable_i(irq_fault_enable),
        .fault_pending_o(irq_fault_pending), .irq_o
    );

    assign fault_o = fault_latched;
    assign busy_o  = |running;

endmodule

`endif
