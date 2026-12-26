`ifndef PWM_CHANNEL_SV
`define PWM_CHANNEL_SV
// Copyright (c) 2025-2026 Vyges. SPDX-License-Identifier: Apache-2.0
//
// pwm_channel: one channel: period counter, comparison, dead time, output gate and polarity.
// New period and duty values are taken together at the end of a period, never in the middle of one.

module pwm_channel #(
    parameter int FREQ_WIDTH = 24
) (
    input  logic                  pclk_i,
    input  logic                  preset_n_i,
    input  logic                  tick_i,        // prescaled counting step

    input  logic                  enable_i,
    input  logic                  stop_i,        // fault: hold the channel
    input  logic                  restart_i,     // synchronisation: start again at the phase offset
    input  logic                  ready_i,       // no new value is still being worked out

    input  logic                  load_i,
    input  logic [FREQ_WIDTH-1:0] period_i,      // counting steps; 0 keeps the channel off
    input  logic [FREQ_WIDTH-1:0] on_i,          // 0 to period_i
    input  logic [FREQ_WIDTH-1:0] offset_i,      // below period_i

    input  logic [15:0]           deadtime_i,    // clocks
    input  logic                  comp_en_i,
    input  logic                  inv_i,
    input  logic                  inv_n_i,
    input  logic                  gate_off_i,    // both outputs to their off level, without a clock

    output logic                  pwm_o,
    output logic                  pwm_n_o,
    output logic                  running_o,
    output logic                  period_start_o,
    output logic                  period_done_o
);

    logic [FREQ_WIDTH-1:0] next_period, next_on, next_offset;  // waiting for the period to end
    logic [FREQ_WIDTH-1:0] period, on, count;
    logic                  start, last;

    always_ff @(posedge pclk_i or negedge preset_n_i) begin
        if (!preset_n_i) begin
            next_period <= '0;
            next_on     <= '0;
            next_offset <= '0;
        end else if (load_i) begin
            next_period <= period_i;
            next_on     <= on_i;
            next_offset <= offset_i;
        end
    end

    assign start         = (!running_o && ready_i) || (running_o && restart_i);
    assign last          = (count == period - FREQ_WIDTH'(1));
    assign period_done_o = running_o && enable_i && !stop_i && tick_i && last;

    always_ff @(posedge pclk_i or negedge preset_n_i) begin
        if (!preset_n_i) begin
            running_o      <= 1'b0;
            period         <= '0;
            on             <= '0;
            count          <= '0;
            period_start_o <= 1'b0;
        end else begin
            period_start_o <= 1'b0;
            if (!enable_i || stop_i) begin
                running_o <= 1'b0;
                count     <= '0;
            end else if (start) begin
                // A phase offset delays the channel: it starts that much before the end of a period.
                running_o      <= (next_period != '0);
                period         <= next_period;
                on             <= next_on;
                count          <= (next_offset == '0) ? '0 : next_period - next_offset;
                period_start_o <= (next_period != '0) && (next_offset == '0);
            end else if (running_o && tick_i) begin
                if (last) begin
                    running_o      <= (next_period != '0);
                    period         <= next_period;
                    on             <= next_on;
                    count          <= '0;
                    period_start_o <= (next_period != '0);
                end else begin
                    count <= count + FREQ_WIDTH'(1);
                end
            end
        end
    end

    // Dead time: an output goes off at once, and on only after both have been off for deadtime_i clocks.
    logic        active, want, want_n, high, low, dead_over;
    logic [15:0] dead;
    assign active    = running_o && enable_i && !stop_i;
    assign want      = active && (count < on);
    assign want_n    = active && !(count < on) && comp_en_i;
    assign dead_over = (deadtime_i == '0) || (!high && !low && dead == '0);

    always_ff @(posedge pclk_i or negedge preset_n_i) begin
        if (!preset_n_i) begin
            high <= 1'b0;
            low  <= 1'b0;
            dead <= '0;
        end else begin
            high <= want && (high || dead_over);
            low  <= want_n && (low || dead_over);
            if (high || low)    dead <= (deadtime_i == '0) ? '0 : deadtime_i - 16'd1;
            else if (dead != 0) dead <= dead - 16'd1;
        end
    end

    assign pwm_o   = (high && !gate_off_i) ^ inv_i;
    assign pwm_n_o = (low && !gate_off_i) ^ inv_n_i;

endmodule

`endif
