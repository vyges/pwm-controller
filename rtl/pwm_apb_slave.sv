`ifndef PWM_APB_SLAVE_SV
`define PWM_APB_SLAVE_SV
// Copyright (c) 2025-2026 Vyges. SPDX-License-Identifier: Apache-2.0
//
// pwm_apb_slave: the registers (docs/PWM-Controller_design_spec.md). No wait states, 32-bit accesses.
// An address with no register, or one that is not a multiple of four, answers with pslverr_o.

module pwm_apb_slave #(
    parameter int NUM_CHANNELS   = 8,
    parameter int FREQ_WIDTH     = 24,
    parameter int DUTY_WIDTH     = 16,
    parameter int PHASE_WIDTH    = 16,
    parameter int APB_ADDR_WIDTH = 12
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

    output logic [NUM_CHANNELS-1:0]                  enable_o,
    output logic [NUM_CHANNELS-1:0]                  comp_en_o,
    output logic [NUM_CHANNELS-1:0]                  inv_o,
    output logic [NUM_CHANNELS-1:0]                  inv_n_o,
    output logic [NUM_CHANNELS-1:0]                  cfg_changed_o,
    output logic [NUM_CHANNELS-1:0][FREQ_WIDTH-1:0]  period_o,
    output logic [NUM_CHANNELS-1:0][DUTY_WIDTH-1:0]  duty_o,
    output logic [NUM_CHANNELS-1:0][PHASE_WIDTH-1:0] phase_o,
    output logic [NUM_CHANNELS-1:0][15:0]            deadtime_o,
    output logic [7:0]                               prescale_o,
    output logic                                     sync_mode_o,
    output logic [2:0]                               sync_source_o,
    output logic                                     sync_soft_o,
    output logic                                     fault_en_o,
    output logic                                     fault_clear_o,
    input  logic                                     fault_latched_i,
    input  logic                                     fault_seen_i,
    input  logic [NUM_CHANNELS-1:0]                  running_i,
    input  logic                                     stop_i,
    output logic [NUM_CHANNELS-1:0]                  irq_ch_enable_o,
    output logic [NUM_CHANNELS-1:0]                  irq_ch_clear_o,
    input  logic [NUM_CHANNELS-1:0]                  irq_ch_pending_i,
    output logic                                     irq_fault_enable_o,
    output logic                                     irq_fault_clear_o,
    input  logic                                     irq_fault_pending_i
);

    localparam int CH_BASE   = 'h100;
    localparam int CH_STRIDE = 'h18;

    logic [15:0]                  addr;
    logic                         access, write, hit, global_hit;
    logic                         global_en;
    logic [NUM_CHANNELS-1:0]      mask, ch_en, ch_sel;
    logic [NUM_CHANNELS-1:0][5:0] ch_word;  // one bit per channel register

    logic unused_wdata;  // bits no register keeps
    assign unused_wdata = ^pwdata_i;

    assign addr      = 16'(paddr_i);
    assign access    = psel_i && penable_i;
    assign write     = access && pwrite_i;
    assign pready_o  = 1'b1;
    assign pslverr_o = access && !hit;

    assign global_hit = (addr[15:5] == '0) && (addr[1:0] == 2'b00);
    always_comb begin
        for (int c = 0; c < NUM_CHANNELS; c++) begin
            for (int w = 0; w < 6; w++) begin
                ch_word[c][w] = (addr == 16'(CH_BASE + c * CH_STRIDE + w * 4));
            end
            ch_sel[c] = |ch_word[c];
        end
    end
    assign hit = global_hit || (|ch_sel);

    // A channel runs when its bit in GLOBAL_CTRL or its own CHx_CTRL.enable is set.
    assign enable_o = {NUM_CHANNELS{global_en}} & (mask | ch_en);

    logic wr_ctrl, wr_sync, wr_fault, wr_irq_en, wr_irq;
    assign wr_ctrl   = write && global_hit && addr[4:2] == 3'd0;
    assign wr_sync   = write && global_hit && addr[4:2] == 3'd4;
    assign wr_fault  = write && global_hit && addr[4:2] == 3'd5;
    assign wr_irq_en = write && global_hit && addr[4:2] == 3'd6;
    assign wr_irq    = write && global_hit && addr[4:2] == 3'd7;

    assign sync_soft_o       = wr_sync && pwdata_i[31];
    assign fault_clear_o     = wr_fault && pwdata_i[0];
    assign irq_ch_clear_o    = {NUM_CHANNELS{wr_irq}} & pwdata_i[NUM_CHANNELS-1:0];
    assign irq_fault_clear_o = wr_irq && pwdata_i[8];

    always_ff @(posedge pclk_i or negedge preset_n_i) begin
        if (!preset_n_i) begin
            global_en          <= 1'b0;
            sync_mode_o        <= 1'b0;
            fault_en_o         <= 1'b0;
            mask               <= '0;
            prescale_o         <= '0;
            sync_source_o      <= '0;
            irq_ch_enable_o    <= '0;
            irq_fault_enable_o <= 1'b0;
        end else begin
            if (wr_ctrl) begin
                global_en   <= pwdata_i[31];
                sync_mode_o <= pwdata_i[29];
                fault_en_o  <= pwdata_i[28];
                mask        <= pwdata_i[16 +: NUM_CHANNELS];
                prescale_o  <= pwdata_i[7:0];
            end
            if (wr_sync) sync_source_o <= pwdata_i[2:0];
            if (wr_irq_en) begin
                irq_ch_enable_o    <= pwdata_i[NUM_CHANNELS-1:0];
                irq_fault_enable_o <= pwdata_i[8];
            end
        end
    end

    for (genvar c = 0; c < NUM_CHANNELS; c++) begin : g_channel_regs
        always_ff @(posedge pclk_i or negedge preset_n_i) begin
            if (!preset_n_i) begin
                ch_en[c]         <= 1'b0;
                comp_en_o[c]     <= 1'b0;
                inv_o[c]         <= 1'b0;
                inv_n_o[c]       <= 1'b0;
                period_o[c]      <= '0;
                duty_o[c]        <= {1'b1, {(DUTY_WIDTH - 1){1'b0}}};  // 50 %
                phase_o[c]       <= '0;
                deadtime_o[c]    <= '0;
                cfg_changed_o[c] <= 1'b0;
            end else begin
                cfg_changed_o[c] <= write && (|ch_word[c][3:1]);
                if (write && ch_word[c][0]) begin
                    ch_en[c]     <= pwdata_i[31];
                    comp_en_o[c] <= pwdata_i[30];
                    inv_n_o[c]   <= pwdata_i[25];
                    inv_o[c]     <= pwdata_i[24];
                end
                if (write && ch_word[c][1]) period_o[c]   <= pwdata_i[FREQ_WIDTH-1:0];
                if (write && ch_word[c][2]) duty_o[c]     <= pwdata_i[DUTY_WIDTH-1:0];
                if (write && ch_word[c][3]) phase_o[c]    <= pwdata_i[PHASE_WIDTH-1:0];
                if (write && ch_word[c][4]) deadtime_o[c] <= pwdata_i[15:0];
            end
        end
    end

    always_comb begin
        prdata_o = '0;
        if (psel_i && !pwrite_i) begin
            if (global_hit) begin
                unique case (addr[4:2])
                    3'd0: prdata_o = {global_en, 1'b0, sync_mode_o, fault_en_o, 4'h0, 8'(mask), 8'h00, prescale_o};
                    3'd1: prdata_o = {8'h00, 8'(running_i), 7'h00, fault_latched_i, |running_i, 7'h00};
                    3'd4: prdata_o = {29'h0, sync_source_o};
                    3'd5: prdata_o = {30'h0, fault_seen_i, fault_latched_i};
                    3'd6: prdata_o = {23'h0, irq_fault_enable_o, 8'(irq_ch_enable_o)};
                    3'd7: prdata_o = {23'h0, irq_fault_pending_i, 8'(irq_ch_pending_i)};
                    default: prdata_o = '0;  // GLOBAL_CONFIG and CLOCK_CONFIG are reserved
                endcase
            end
            for (int c = 0; c < NUM_CHANNELS; c++) begin
                if (ch_word[c][0]) prdata_o = {ch_en[c], comp_en_o[c], 4'h0, inv_n_o[c], inv_o[c], 24'h0};
                if (ch_word[c][1]) prdata_o = 32'(period_o[c]);
                if (ch_word[c][2]) prdata_o = 32'(duty_o[c]);
                if (ch_word[c][3]) prdata_o = 32'(phase_o[c]);
                if (ch_word[c][4]) prdata_o = 32'(deadtime_o[c]);
                if (ch_word[c][5]) prdata_o = {16'h0, irq_ch_pending_i[c], stop_i, running_i[c], 13'h0};
            end
        end
    end

endmodule

`endif
