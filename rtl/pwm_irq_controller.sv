`ifndef PWM_IRQ_CONTROLLER_SV
`define PWM_IRQ_CONTROLLER_SV
// Copyright (c) 2025-2026 Vyges. SPDX-License-Identifier: Apache-2.0
//
// pwm_irq_controller: pending bits, set by events and cleared by software; an event wins over a clear in
// the same clock. irq_o is high while an enabled bit is pending.

module pwm_irq_controller #(
    parameter int NUM_CHANNELS = 8
) (
    input  logic                    pclk_i,
    input  logic                    preset_n_i,
    input  logic [NUM_CHANNELS-1:0] channel_set_i,
    input  logic [NUM_CHANNELS-1:0] channel_clear_i,
    input  logic [NUM_CHANNELS-1:0] channel_enable_i,
    output logic [NUM_CHANNELS-1:0] channel_pending_o,
    input  logic                    fault_set_i,
    input  logic                    fault_clear_i,
    input  logic                    fault_enable_i,
    output logic                    fault_pending_o,
    output logic                    irq_o
);

    always_ff @(posedge pclk_i or negedge preset_n_i) begin
        if (!preset_n_i) begin
            channel_pending_o <= '0;
            fault_pending_o   <= 1'b0;
            irq_o             <= 1'b0;
        end else begin
            channel_pending_o <= (channel_pending_o & ~channel_clear_i) | channel_set_i;
            fault_pending_o   <= (fault_pending_o && !fault_clear_i) || fault_set_i;
            irq_o             <= (|(channel_pending_o & channel_enable_i)) || (fault_pending_o && fault_enable_i);
        end
    end

endmodule

`endif
