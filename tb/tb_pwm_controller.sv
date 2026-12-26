// Copyright (c) 2025-2026 Vyges. SPDX-License-Identifier: Apache-2.0
//
// Self-checking bench for pwm_controller. A model written from the register description predicts every output on
// every clock; the bench ends with PASS or FAIL. Inputs change on the falling edge, outputs are read before it.
//   +seed=N +rounds=N

`timescale 1ns/1ps

module tb_pwm_controller;
    parameter int NC = 8;
    parameter int FW = 24;
    parameter int DW = 16;
    parameter int PW = 16;

    logic clk = 0, rst_n = 0;
    logic psel = 0, penable = 0, pwrite = 0, pready, pslverr;
    logic [11:0] paddr = 0;
    logic [31:0] pwdata = 0, prdata;
    logic [NC-1:0] pwm, pwm_n;
    logic sync_in = 0, sync_out, fault_in = 0, fault_out, irq, busy;

    pwm_controller #(.NUM_CHANNELS(NC), .FREQ_WIDTH(FW), .DUTY_WIDTH(DW), .PHASE_WIDTH(PW)) dut (
        .pclk_i(clk), .preset_n_i(rst_n), .psel_i(psel), .penable_i(penable), .pwrite_i(pwrite), .paddr_i(paddr),
        .pwdata_i(pwdata), .prdata_o(prdata), .pready_o(pready), .pslverr_o(pslverr), .pwm_o(pwm), .pwm_n_o(pwm_n),
        .sync_i(sync_in), .sync_o(sync_out), .fault_i(fault_in), .fault_o(fault_out), .irq_o(irq), .busy_o(busy));

    always #5 clk = !clk;

    int errors = 0, checks = 0;
    longint now = 0;
    always @(posedge clk) now++;

    task automatic check(input string what, input logic [31:0] got, input logic [31:0] want);
        checks++;
        if (got !== want) begin
            errors++;
            if (errors < 30) $display("FAIL %s: got %08x, want %08x, clock %0d", what, got, want, now);
        end
    endtask

    // ── always true: never both on, nothing on while the fault input is high ──
    logic [NC-1:0] inv = 0, inv_n = 0;
    logic          watch = 0;
    always @(negedge clk) begin
        #4;
        if (watch) begin
            checks++;
            if (((pwm ^ inv) & (pwm_n ^ inv_n)) != 0) begin
                errors++; if (errors < 30) $display("FAIL both outputs on, clock %0d", now);
            end
            if (fault_in && (((pwm ^ inv) | (pwm_n ^ inv_n)) != 0)) begin
                errors++; if (errors < 30) $display("FAIL output on during a fault, clock %0d", now);
            end
        end
    end

    // ── bus ──
    task automatic wr(input int a, input logic [31:0] d, input logic bad = 0);
        @(negedge clk); psel = 1; penable = 0; pwrite = 1; paddr = 12'(a); pwdata = d;
        @(negedge clk); penable = 1; #1;
        check("ready", 32'(pready), 1); check($sformatf("write error at %03x", a), 32'(pslverr), 32'(bad));
        @(negedge clk); psel = 0; penable = 0; pwrite = 0;
    endtask
    task automatic rd(input int a, output logic [31:0] d, input logic bad = 0);
        @(negedge clk); psel = 1; penable = 0; pwrite = 0; paddr = 12'(a);
        @(negedge clk); penable = 1; #1;
        check($sformatf("read error at %03x", a), 32'(pslverr), 32'(bad)); d = prdata;
        @(negedge clk); psel = 0; penable = 0;
    endtask
    task automatic expect_rd(input int a, input logic [31:0] want, input logic bad = 0);
        logic [31:0] d; rd(a, d, bad); check($sformatf("register %03x", a), d, want);
    endtask
    function automatic int ch(input int c, input int off); return 'h100 + c * 'h18 + off; endfunction

    task automatic do_reset();
        watch = 0; @(negedge clk); rst_n = 0; fault_in = 0; sync_in = 0; repeat (3) @(negedge clk);
        inv = 0; inv_n = 0; check("outputs in reset", 32'({pwm, pwm_n}), 0); rst_n = 1; watch = 1;
    endtask
    task automatic settle(); repeat (NC * 24 + 8) @(negedge clk); endtask

    // ── reference: predicts the outputs of all channels, clock by clock, from a common restart ──
    int     m_per[8], m_on[8], m_off[8], m_dead[8];
    logic   m_comp[8];
    int     off_for[8];  // clocks both outputs of a channel had been off before the present one
    always @(posedge clk)
        for (int c = 0; c < NC; c++) off_for[c] <= ((pwm[c] ^ inv[c]) || (pwm_n[c] ^ inv_n[c])) ? 0 : off_for[c] + 1;
    task automatic compare(input int clocks, input int div);
        logic h[8], l[8]; longint last_on[8]; logic r;
        logic [7:0] was_h, was_l;
        was_h = 8'(pwm ^ inv); was_l = 8'(pwm_n ^ inv_n);   // the outputs in the clock in which every counter was set
        for (int c = 0; c < 8; c++) begin h[c] = was_h[c]; l[c] = was_l[c]; last_on[c] = (h[c] || l[c]) ? 0 : longint'(-1 - off_for[c]); end
        for (int t = 1; t <= clocks; t++) begin
            for (int c = 0; c < NC; c++) begin
                logic nh, nl, free;
                r    = (((t - 1) / div + m_per[c] - m_off[c]) % m_per[c]) < m_on[c];
                free = (m_dead[c] == 0) || (!h[c] && !l[c] && (t - last_on[c]) > m_dead[c]);
                nh   = r && (h[c] || free);
                nl   = !r && m_comp[c] && (l[c] || free);
                h[c] = nh; l[c] = nl; if (nh || nl) last_on[c] = t;
            end
            @(negedge clk);
            for (int c = 0; c < NC; c++) begin
                checks++;
                if ((pwm[c] ^ inv[c]) !== h[c] || (pwm_n[c] ^ inv_n[c]) !== l[c]) begin
                    errors++;
                    if (errors < 30) $display("FAIL channel %0d, %0d clocks after restart: got %b%b, want %b%b (period %0d on %0d offset %0d dead %0d div %0d)",
                        c, t, pwm[c] ^ inv[c], pwm_n[c] ^ inv_n[c], h[c], l[c], m_per[c], m_on[c], m_off[c], m_dead[c], div);
                end
            end
        end
    endtask

    function automatic int part(input int per, input int frac, input int width);
        return int'((longint'(per) * longint'(frac)) >> width);
    endfunction

    // ── tests ──
    task automatic t_registers();
        logic [31:0] v;
        do_reset(); watch = 0;  // this test turns polarities over
        for (int a = 0; a < 'h20; a += 4) expect_rd(a, 0);
        for (int c = 0; c < NC; c++) begin
            expect_rd(ch(c, 'h00), 0); expect_rd(ch(c, 'h04), 0); expect_rd(ch(c, 'h08), 32'(1) << (DW - 1));
            expect_rd(ch(c, 'h0C), 0); expect_rd(ch(c, 'h10), 0); expect_rd(ch(c, 'h14), 0);
        end
        // every channel holds its own values; the enables stay off
        for (int c = 0; c < NC; c++) begin
            wr(ch(c, 'h04), 32'hA5C3_1100 + c); wr(ch(c, 'h08), 32'hFFFF_2200 + c); wr(ch(c, 'h0C), 32'hFFFF_3300 + c);
            wr(ch(c, 'h10), 32'hFFFF_4400 + c); wr(ch(c, 'h00), 32'h7FFF_FFFF); wr(ch(c, 'h14), 32'hFFFF_FFFF);
        end
        for (int c = 0; c < NC; c++) begin
            expect_rd(ch(c, 'h00), 32'h4300_0000); expect_rd(ch(c, 'h04), (32'hA5C3_1100 + c) & ((64'd1 << FW) - 1));
            expect_rd(ch(c, 'h08), (32'hFFFF_2200 + c) & ((1 << DW) - 1)); expect_rd(ch(c, 'h0C), (32'hFFFF_3300 + c) & ((1 << PW) - 1));
            expect_rd(ch(c, 'h10), 32'h4400 + c); expect_rd(ch(c, 'h14), 0); wr(ch(c, 'h00), 0);
        end
        wr('h000, 32'h7FFF_FFFF); expect_rd('h000, 32'h3000_00FF | (((1 << NC) - 1) << 16)); wr('h000, 0);
        wr('h008, '1); expect_rd('h008, 0); wr('h00C, '1); expect_rd('h00C, 0); wr('h004, '1); expect_rd('h004, 0);
        wr('h010, 32'h7FFF_FFFF); expect_rd('h010, 7); wr('h018, '1); expect_rd('h018, 32'h100 | ((1 << NC) - 1));
        // addresses without a register
        v = 0;
        for (int a = 'h20; a < 'h100; a += 'h1C) begin expect_rd(a, 0, 1); wr(a, '1, 1); end
        expect_rd(ch(NC, 0), 0, 1); wr(ch(NC, 0), '1, 1); expect_rd('hFFC, 0, 1); expect_rd('h002, 0, 1); wr('h001, '1, 1); wr('h105, 0, 1);
        expect_rd('h000, 0); expect_rd('h104, 32'hA5C3_1100 & ((64'd1 << FW) - 1));
        check("busy", 32'(busy), 0);
    endtask

    task automatic setup(input int c, input int per, input int duty, input int phase, input int dead, input logic comp);
        wr(ch(c, 4), per); wr(ch(c, 8), duty); wr(ch(c, 'hC), phase); wr(ch(c, 'h10), dead);
        m_per[c] = per; m_on[c] = (duty == (1 << DW) - 1) ? per : part(per, duty, DW); m_off[c] = part(per, phase, PW);
        m_dead[c] = dead; m_comp[c] = comp;
    endtask

    // wait for the clock in which a software restart sets the counters
    task automatic soft_restart(); wr('h010, 32'h8000_0000); @(negedge clk); endtask

    task automatic t_random(input int rounds);
        for (int n = 0; n < rounds; n++) begin
            int div, longest, use_mask; logic [NC-1:0] mask;
            do_reset();
            div = ($urandom_range(2) == 0) ? $urandom_range(9, 1) : 1; mask = NC'($urandom);
            longest = 0; use_mask = 0;
            for (int c = 0; c < NC; c++) begin
                int per, duty, dead; logic comp;
                per  = ($urandom_range(3) == 0) ? $urandom_range(6, 1) : $urandom_range(300, 2);
                case ($urandom_range(7)) 0: duty = 0; 1: duty = (1 << DW) - 1; 2: duty = (1 << DW) - 2; default: duty = $urandom_range((1 << DW) - 1); endcase
                case ($urandom_range(3)) 0: dead = 0; 1: dead = 1; default: dead = $urandom_range(30); endcase
                comp = ($urandom_range(3) != 0);
                inv[c] = 0; inv_n[c] = 0;
                setup(c, per, duty, ($urandom_range(2) == 0) ? 0 : $urandom_range((1 << PW) - 1), dead, comp);
                watch = 0; inv[c] = 1'($urandom); inv_n[c] = 1'($urandom);
                wr(ch(c, 0), {!mask[c], comp, 4'h0, inv_n[c], inv[c], 24'h0}); watch = 1;
                if (per > longest) longest = per;
            end
            wr('h000, 32'h8000_0000 | (32'(mask) << 16) | (div - 1));  // each channel by one of its two enables
            settle(); check("busy", 32'(busy), 1);
            repeat ($urandom_range(500)) @(negedge clk);
            soft_restart(); compare(3 * longest * div + 100, div);
            // only the phase of one channel, then restart
            begin
                int c, phase; c = $urandom_range(NC - 1); phase = $urandom_range((1 << PW) - 1);
                wr(ch(c, 'hC), phase); m_off[c] = part(m_per[c], phase, PW);
                settle(); soft_restart(); compare(2 * longest * div + 100, div);
            end
            expect_rd('h004, (((1 << NC) - 1) << 16) | 32'h80);
        end
    endtask

    // channels switched on by one write start together, without a restart
    task automatic t_start();
        do_reset();
        for (int c = 0; c < NC; c++) begin setup(c, 50 + 7 * c, 'h6000 << (DW - 16), (c & 1) ? ('h4000 << (PW - 16)) : 0, 0, 1); wr(ch(c, 0), 32'h4000_0000); end
        wr('h000, 32'h8000_0000 | (((1 << NC) - 1) << 16));
        while (!busy) @(negedge clk);
        compare(400, 1);
        // off at once; one channel alone keeps running
        wr('h000, 32'h8000_0000 | (1 << 16)); @(negedge clk);
        check("others off", 32'((pwm | pwm_n) >> 1), 0); expect_rd('h004, 32'h0001_0080);
        wr('h000, 32'h0001_0000); @(negedge clk); check("all off", 32'({pwm, pwm_n, busy}), 0);
        // a period of zero keeps a channel off
        wr(ch(0, 4), 0); wr('h000, 32'h8001_0000); settle(); check("period zero", 32'({pwm, pwm_n, busy}), 0);
    endtask

    // new values: every period seen is all old or all new
    task automatic t_update();
        int per[2], on[2], hi, len, seen_new; logic prev;
        do_reset(); setup(0, 97, 'h4000 << (DW - 16), 0, 0, 0); wr('h000, 32'h8001_0000); settle();
        per[0] = 97; on[0] = m_on[0]; seen_new = 0;
        for (int n = 0; n < 40; n++) begin
            int duty; duty = $urandom_range('hF000, 'h1000) << (DW - 16);
            repeat ($urandom_range(250)) @(negedge clk);
            fork
                begin wr(ch(0, 8), duty); end
                begin
                    prev = 1; hi = 0; len = 0; on[1] = part(97, duty, DW);
                    do begin prev = pwm[0]; @(negedge clk); end while (!(pwm[0] && !prev));
                    repeat (4) begin
                        hi = 0; len = 0;
                        do begin prev = pwm[0]; hi += 32'(pwm[0]); len++; @(negedge clk); end while (!(pwm[0] && !prev));
                        check("period while changing", len, 97);
                        checks++; if (hi != on[0] && hi != on[1]) begin errors++; $display("FAIL pulse of %0d, neither %0d nor %0d", hi, on[0], on[1]); end
                        if (hi == on[1]) seen_new++;
                    end
                    check("new duty in force", hi, on[1]);
                end
            join
            on[0] = on[1];
        end
        // a new period, and then none
        wr(ch(0, 4), 40); repeat (150) @(negedge clk);
        do begin prev = pwm[0]; @(negedge clk); end while (!(pwm[0] && !prev));
        len = 0; do begin prev = pwm[0]; len++; @(negedge clk); end while (!(pwm[0] && !prev));
        check("new period", len, 40);
        wr(ch(0, 4), 0); repeat (100) @(negedge clk); check("stopped by period zero", 32'({pwm[0], busy}), 0);
    endtask

    task automatic t_fault();
        logic [31:0] d;
        for (int latch = 0; latch < 2; latch++) begin
            do_reset();
            for (int c = 0; c < NC; c++) begin setup(c, 60, 'h8000 << (DW - 16), 0, 5, 1); watch = 0; inv[c] = 1'(c); inv_n[c] = 1'(c >> 1); wr(ch(c, 0), {6'h10, inv_n[c], inv[c], 24'h0}); watch = 1; end
            wr('h018, 32'h100); wr('h000, 32'h8000_0000 | (latch << 28) | (((1 << NC) - 1) << 16)); settle();
            for (int n = 0; n < 12; n++) begin
                repeat ($urandom_range(130)) @(negedge clk);
                #2 fault_in = 1; #1;
                check("off without a clock", 32'({pwm ^ inv, pwm_n ^ inv_n}), 0);
                repeat (6) @(negedge clk); check("fault output", 32'(fault_out), latch); check("fault interrupt", 32'(irq), 1); check("stopped", 32'(busy), 0);
                expect_rd('h014, 32'(2 | latch)); wr('h014, 1); expect_rd('h014, 32'(2 | latch));  // not cleared while it lasts
                rd(ch(NC - 1, 'h14), d); check("channel status in a fault", d & 32'hFFFF_7FFF, 32'h4000);
                @(negedge clk); fault_in = 0; repeat (5) @(negedge clk);
                if (latch != 0) begin
                    repeat (100) begin @(negedge clk); check("held", 32'({pwm ^ inv, pwm_n ^ inv_n}), 0); end
                    expect_rd('h004, 32'h100); wr('h014, 2); expect_rd('h014, 1); wr('h014, 1); expect_rd('h014, 0);
                end
                @(negedge clk); check("running again", 32'(busy), 1); check("fault output cleared", 32'(fault_out), 0);
                rd('h01C, d); check("fault pending", 32'(d[8]), 1); wr('h01C, 32'h1FF);
                repeat (2) @(negedge clk); check("interrupt cleared", 32'(irq), 0);
            end
            // switching protection off neither clears the latch nor lets software clear it during the fault
            if (latch != 0) begin
                @(negedge clk); fault_in = 1; repeat (6) @(negedge clk);
                wr('h000, 32'h8000_0000 | (((1 << NC) - 1) << 16)); wr('h014, 1); expect_rd('h014, 3);
                fault_in = 0; repeat (5) @(negedge clk); expect_rd('h014, 1); wr('h014, 1); expect_rd('h014, 0);
                wr('h000, 32'h9000_0000 | (((1 << NC) - 1) << 16)); settle();
            end
            // one clock of fault never lets an output back on for a moment
            if (latch != 0) begin
                @(negedge clk); fault_in = 1; @(negedge clk); fault_in = 0;
                repeat (20) begin #1; check("short fault", 32'({pwm ^ inv, pwm_n ^ inv_n}), 0); @(negedge clk); end
            end
        end
    endtask

    task automatic t_irq();
        do_reset(); setup(0, 100, 'h8000 << (DW - 16), 0, 0, 0); setup(NC - 1, 100, 'h8000 << (DW - 16), 'h8000 << (PW - 16), 0, 0);
        wr('h000, 32'h8000_0000 | (1 << 16) | (1 << (16 + NC - 1))); settle(); repeat (200) @(negedge clk);
        expect_rd('h01C, 1 | (1 << (NC - 1))); check("masked", 32'(irq), 0);
        wr('h018, 1); repeat (2) @(negedge clk); check("raised", 32'(irq), 1);
        wr('h018, 0); repeat (2) @(negedge clk); check("masked again", 32'(irq), 0);
        // one a period, and a clear touches only its own bits
        for (int n = 0; n < 5; n++) begin
            int gap; wr('h018, 1); wr('h01C, 1); repeat (2) @(negedge clk);
            while (irq) @(negedge clk);
            while (!irq) @(negedge clk);
            wr('h01C, 1); repeat (2) @(negedge clk); check("cleared", 32'(irq), 0); gap = 5;
            while (!irq) begin @(negedge clk); gap++; end
            check("clocks between interrupts", gap, 100);
        end
        // with a prescaler the event is still a single one
        wr('h000, 32'h8000_0004 | (1 << 16) | (1 << (16 + NC - 1)));
        for (int n = 0; n < 4; n++) begin
            int gap; while (!irq) @(negedge clk);
            wr('h01C, 1); repeat (2) @(negedge clk); check("cleared, prescaled", 32'(irq), 0); gap = 5;
            while (!irq) begin @(negedge clk); gap++; end
            if (n > 0) check("clocks between interrupts, prescaled", gap, 500);
        end
        wr('h01C, 1); expect_rd('h01C, 1 << (NC - 1)); expect_rd(ch(NC - 1, 'h14), 32'hA000); expect_rd(ch(0, 'h14), 32'h2000);
    endtask

    task automatic t_sync();
        longint a;
        do_reset(); for (int c = 0; c < NC; c++) begin setup(c, 200 + c, 'h8000 << (DW - 16), c * ('h1000 << (PW - 16)), 3, 1); wr(ch(c, 0), 32'h4000_0000); end
        wr('h000, 32'h8000_0003 | (((1 << NC) - 1) << 16)); settle();
        // outside sync mode: ignored, and sync_o leads with the chosen channel
        soft_restart();
        fork
            compare(1200, 4);
            begin repeat (100) @(negedge clk); sync_in = 1; repeat (20) @(negedge clk); sync_in = 0; end
        join
        wr('h010, 1); while (!sync_out) @(negedge clk);
        a = now; @(negedge clk); check("one clock", 32'(sync_out), 0); while (!sync_out) @(negedge clk);
        check("sync_o every period of channel 1", 32'(now - a), 201 * 4);
        // sync mode: restart on the edge only
        wr('h000, 32'hA000_0003 | (((1 << NC) - 1) << 16));
        repeat (5) begin
            repeat ($urandom_range(900)) begin @(negedge clk); check("quiet", 32'(sync_out), 0); end
            sync_in = 1; repeat (3) @(negedge clk);
            check("sync_o not yet", 32'(sync_out), 0);
            @(negedge clk); check("sync_o", 32'(sync_out), 1);  // fourth clock: the counters are set
            fork
                compare(1200, 4);
                begin repeat (300) begin @(negedge clk); check("sync_o once", 32'(sync_out), 0); end sync_in = 0; end
            join
        end
    endtask

    int seed, rounds;
    initial begin
        if (!$value$plusargs("seed=%d", seed)) seed = 1;
        if (!$value$plusargs("rounds=%d", rounds)) rounds = 60;
        void'($urandom(seed));
        t_registers(); t_start(); t_irq(); t_sync(); t_update(); t_fault(); t_random(rounds);
        if (errors == 0) $display("PASS %0d checks, seed %0d, %0d channels", checks, seed, NC);
        else             $display("FAIL %0d of %0d checks, seed %0d, %0d channels", errors, checks, seed, NC);
        $finish;
    end
    initial begin #400ms; $display("FAIL timeout"); $finish; end
endmodule
