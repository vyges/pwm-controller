`ifndef PWM_FAULT_PROTECTION_SV
`define PWM_FAULT_PROTECTION_SV
// Copyright (c) 2025-2026 Vyges. SPDX-License-Identifier: Apache-2.0
//
// pwm_fault_protection: fault_i high switches every output off without needing a clock, always.
// With protection enabled the stop is also latched, until software clears it after fault_i has gone low.
// A pulse must last at least two clocks to be sure of being latched.

module pwm_fault_protection (
    input  logic pclk_i,
    input  logic preset_n_i,
    input  logic enable_i,
    input  logic clear_i,
    input  logic fault_i,
    output logic seen_o,      // fault_i after the synchroniser
    output logic event_o,     // one clock when a fault begins
    output logic latched_o,
    output logic stop_o,      // hold the channels
    output logic gate_off_o   // switch the outputs off
);

    logic meta_q, seen_q;

    always_ff @(posedge pclk_i or negedge preset_n_i) begin
        if (!preset_n_i) begin
            meta_q    <= 1'b0;
            seen_o    <= 1'b0;
            seen_q    <= 1'b0;
            latched_o <= 1'b0;
        end else begin
            meta_q <= fault_i;
            seen_o <= meta_q;
            seen_q <= seen_o;
            if (seen_o && enable_i)      latched_o <= 1'b1;
            else if (clear_i && !seen_o) latched_o <= 1'b0;
        end
    end

    assign event_o    = seen_o && !seen_q;
    assign stop_o     = seen_o || latched_o;
    assign gate_off_o = fault_i || meta_q || stop_o;

endmodule

`endif
