#!/usr/bin/env python3
"""mutants.py [OUT] [JOBS]: does the bench notice faults? Runs it on the RTL as it is, which must pass, then on copies with one
planted fault each, which must all fail. Exit 0 only when every fault is caught."""
import pathlib, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / "build/mutants").resolve()
JOBS = int(sys.argv[2]) if len(sys.argv) > 2 else 6
C, A, S, F, I, Y, T = ("rtl/pwm_%s.sv" % n for n in
    ("channel", "apb_slave", "scaler", "fault_protection", "irq_controller", "sync_controller", "controller"))
FAULTS = [
    (C, "count == period - FREQ_WIDTH'(1)", "count == period"),
    (C, "want      = active && (count < on)", "want      = active && (count <= on)"),
    (C, "next_period - next_offset", "next_offset"),
    (C, "(!high && !low && dead == '0)", "(dead == '0)"),
    (C, "deadtime_i - 16'd1", "deadtime_i"),
    (C, "low  <= want_n && (low || dead_over)", "low  <= want_n"),
    (C, "&& comp_en_i;", ";"),
    (C, "(low && !gate_off_i) ^ inv_n_i", "(low && !gate_off_i) ^ inv_i"),
    (C, "(high && !gate_off_i)", "high"),
    (C, "!running_o && ready_i", "!running_o"),
    (C, "if (!enable_i || stop_i)", "if (!enable_i)"),
    (C, "period_done_o = running_o && enable_i && !stop_i && tick_i && last", "period_done_o = running_o && enable_i && !stop_i && last"),
    (C, "on             <= next_on;\n                    count          <= '0;", "on             <= on_i;\n                    count          <= '0;"),
    (S, "full      <= &pick_duty", "full      <= 1'b0"),
    (S, "todo[c] <= changed_i[c]", "todo[c] <= 1'b1"),
    (S, "step      <= StepW'(FracW)", "step      <= StepW'(FracW - 1)"),
    (S, "todo <= todo | changed_i", "todo <= changed_i"),
    (A, "mask | ch_en", "mask & ch_en"),
    (A, "{1'b1, {(DUTY_WIDTH - 1){1'b0}}}", "'0"),
    (A, "|ch_word[c][3:1]", "|ch_word[c][2:1]"),
    (A, "assign pslverr_o = access && !hit", "assign pslverr_o = 1'b0"),
    (A, "wr_fault && pwdata_i[0]", "wr_fault"),
    (F, "clear_i && !seen_o", "clear_i"),
    (F, "if (seen_o && enable_i) ", "if (seen_o) "),
    (F, "fault_i || meta_q || stop_o", "stop_o"),
    (F, "fault_i || meta_q || stop_o", "fault_i || stop_o"),
    (I, "channel_pending_o & channel_enable_i", "channel_pending_o"),
    (I, "channel_pending_o & ~channel_clear_i", "channel_pending_o & ~{NUM_CHANNELS{|channel_clear_i}}"),
    (Y, "sync_q[1] && !sync_q[2]", "sync_q[1]"),
    (Y, "sync_mode_i && sync_q[1]", "sync_q[1]"),
    (Y, "starts[source_i]", "starts[0]"),
    (T, "else if (restart || tick)", "else if (tick)"),
]

def run(n, fault):
    d = OUT / f"m{n:02d}"
    shutil.rmtree(d, ignore_errors=True)
    for sub in ("rtl", "tb"):
        shutil.copytree(ROOT / sub, d / sub)
    shutil.copy(ROOT / "files.f", d)
    if fault:
        path, old, new = fault
        text = (d / path).read_text()
        if text.count(old) != 1:
            return "NOT APPLIED"
        (d / path).write_text(text.replace(old, new))
    r = subprocess.run(["bash", "tb/run.sh", "out"], cwd=d, env={**__import__("os").environ, "QUICK": "1", "SEEDS": "1 2", "ROUNDS": "25"},
                       capture_output=True, text=True)
    if r.returncode == 0:
        return "PASS"
    return "CAUGHT" if "FAIL" in r.stdout else "BROKEN"      # BROKEN: did not build, says nothing

if run(0, None) != "PASS":
    sys.exit("the RTL as it is does not pass: nothing can be said about faults")
with ThreadPoolExecutor(JOBS) as pool:
    results = list(pool.map(lambda x: run(x[0], x[1]), enumerate(FAULTS, 1)))
for n, (fault, res) in enumerate(zip(FAULTS, results), 1):
    print(f"{n:2d} {res:11s} {fault[0]}: {fault[1].splitlines()[0]}  ->  {fault[2].splitlines()[0]}")
caught = results.count("CAUGHT")
print(f"{caught} of {len(FAULTS)} faults caught")
sys.exit(caught != len(FAULTS))
