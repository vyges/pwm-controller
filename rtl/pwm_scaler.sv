`ifndef PWM_SCALER_SV
`define PWM_SCALER_SV
// Copyright (c) 2025-2026 Vyges. SPDX-License-Identifier: Apache-2.0
//
// pwm_scaler: turns duty and phase, both fractions of the period, into counts:
// on = period * duty / 2^DUTY_WIDTH, offset = period * phase / 2^PHASE_WIDTH, both rounded down.
// A duty of all ones means 100 %. One channel at a time, one bit a clock, only after a change.

module pwm_scaler #(
    parameter int NUM_CHANNELS = 8,
    parameter int FREQ_WIDTH   = 24,
    parameter int DUTY_WIDTH   = 16,
    parameter int PHASE_WIDTH  = 16
) (
    input  logic                                     pclk_i,
    input  logic                                     preset_n_i,
    input  logic [NUM_CHANNELS-1:0]                  changed_i,
    input  logic [NUM_CHANNELS-1:0][FREQ_WIDTH-1:0]  period_i,
    input  logic [NUM_CHANNELS-1:0][DUTY_WIDTH-1:0]  duty_i,
    input  logic [NUM_CHANNELS-1:0][PHASE_WIDTH-1:0] phase_i,
    output logic                                     idle_o,     // every result has been handed over
    output logic                                     valid_o,
    output logic [2:0]                               channel_o,
    output logic [FREQ_WIDTH-1:0]                    period_o,
    output logic [FREQ_WIDTH-1:0]                    on_o,
    output logic [FREQ_WIDTH-1:0]                    offset_o
);

    // Both fractions are brought to one width, so that they finish together.
    localparam int FracW = (DUTY_WIDTH > PHASE_WIDTH) ? DUTY_WIDTH : PHASE_WIDTH;
    localparam int StepW = $clog2(FracW + 1);

    logic [NUM_CHANNELS-1:0] todo;
    logic                    busy, full;
    logic [StepW-1:0]        step;
    logic [FracW-1:0]        duty_q, phase_q;
    logic [FREQ_WIDTH-1:0]   on_q;
    logic [FREQ_WIDTH:0]     on_sum, offset_sum;

    logic       pick_any;
    logic [2:0] pick;
    always_comb begin
        pick_any = 1'b0;
        pick     = '0;
        for (int c = NUM_CHANNELS - 1; c >= 0; c--) begin
            if (todo[c]) begin
                pick_any = 1'b1;
                pick     = 3'(c);
            end
        end
    end

    logic [FREQ_WIDTH-1:0]  pick_period;
    logic [DUTY_WIDTH-1:0]  pick_duty;
    logic [PHASE_WIDTH-1:0] pick_phase;
    always_comb begin
        pick_period = '0;
        pick_duty   = '0;
        pick_phase  = '0;
        for (int c = 0; c < NUM_CHANNELS; c++) begin
            if (pick == 3'(c)) begin
                pick_period = period_i[c];
                pick_duty   = duty_i[c];
                pick_phase  = phase_i[c];
            end
        end
    end

    // Lowest bit first, halving each time: the bits shifted out cannot change the result.
    logic unused_sum;
    assign unused_sum = ^{on_sum[0], offset_sum[0]};
    assign on_sum     = {1'b0, on_q}     + (duty_q[0]  ? {1'b0, period_o} : '0);
    assign offset_sum = {1'b0, offset_o} + (phase_q[0] ? {1'b0, period_o} : '0);

    assign on_o    = full ? period_o : on_q;
    assign valid_o = busy && (step == '0);
    assign idle_o  = !busy && (todo == '0) && (changed_i == '0);

    always_ff @(posedge pclk_i or negedge preset_n_i) begin
        if (!preset_n_i) begin
            todo      <= '0;
            busy      <= 1'b0;
            full      <= 1'b0;
            step      <= '0;
            channel_o <= '0;
            period_o  <= '0;
            duty_q    <= '0;
            phase_q   <= '0;
            on_q      <= '0;
            offset_o  <= '0;
        end else begin
            todo <= todo | changed_i;
            if (!busy) begin
                if (pick_any) begin
                    busy      <= 1'b1;
                    step      <= StepW'(FracW);
                    channel_o <= pick;
                    period_o  <= pick_period;
                    duty_q    <= FracW'(pick_duty) << (FracW - DUTY_WIDTH);
                    phase_q   <= FracW'(pick_phase) << (FracW - PHASE_WIDTH);
                    full      <= &pick_duty;
                    on_q      <= '0;
                    offset_o  <= '0;
                    for (int c = 0; c < NUM_CHANNELS; c++) begin
                        if (pick == 3'(c)) todo[c] <= changed_i[c];
                    end
                end
            end else if (step == '0) begin
                busy <= 1'b0;
            end else begin
                step     <= step - StepW'(1);
                duty_q   <= duty_q >> 1;
                phase_q  <= phase_q >> 1;
                on_q     <= on_sum[FREQ_WIDTH:1];
                offset_o <= offset_sum[FREQ_WIDTH:1];
            end
        end
    end

endmodule

`endif
