`ifndef PWM_SYNC_CONTROLLER_SV
`define PWM_SYNC_CONTROLLER_SV
// Copyright (c) 2025-2026 Vyges. SPDX-License-Identifier: Apache-2.0
//
// pwm_sync_controller: restarts all channels together, on a rising edge of sync_i in sync mode or on a
// software request, and drives sync_o: one clock at each restart, and outside sync mode also at each
// period start of the chosen channel, so that one controller can lead others.

module pwm_sync_controller #(
    parameter int NUM_CHANNELS = 8
) (
    input  logic                    pclk_i,
    input  logic                    preset_n_i,
    input  logic                    sync_mode_i,
    input  logic [2:0]              source_i,
    input  logic                    soft_i,
    input  logic                    sync_i,
    input  logic [NUM_CHANNELS-1:0] period_start_i,
    output logic                    restart_o,
    output logic                    sync_o
);

    logic [2:0] sync_q;  // two synchroniser flops and the previous value
    logic [7:0] starts;
    assign starts = 8'(period_start_i);

    always_ff @(posedge pclk_i or negedge preset_n_i) begin
        if (!preset_n_i) begin
            sync_q    <= '0;
            restart_o <= 1'b0;
            sync_o    <= 1'b0;
        end else begin
            sync_q    <= {sync_q[1:0], sync_i};
            restart_o <= soft_i || (sync_mode_i && sync_q[1] && !sync_q[2]);
            sync_o    <= restart_o || (!sync_mode_i && starts[source_i]);
        end
    end

endmodule

`endif
