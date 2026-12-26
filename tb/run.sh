#!/bin/bash
# run.sh [OUT]: lint, then the bench in three configurations and several seeds each. Needs Verilator 5. Ends with PASS or a non-zero exit.
set -euo pipefail; cd "$(dirname "$0")/.."; o=${1:-build/tb}; mkdir -p "$o"
[ -n "${QUICK:-}" ] || verilator --lint-only -Wall --top-module pwm_controller -f files.f
cfg(){ local n=$1 seeds=$2; shift 2
    verilator --binary --timing -j 0 -Wno-fatal -Wno-WIDTH --Mdir "$o/$n" --top-module tb_pwm_controller "$@" -f files.f tb/tb_pwm_controller.sv > "$o/$n.log" 2>&1 || { tail -20 "$o/$n.log"; exit 1; }
    for s in $seeds; do "$o/$n/Vtb_pwm_controller" +seed="$s" +rounds="${ROUNDS:-60}" | tee "$o/$n-$s.log"; grep -q '^PASS' "$o/$n-$s.log" || exit 1; done; }
cfg default "${SEEDS:-1 2 3}"
[ -n "${QUICK:-}" ] || { cfg five "4 5" -GNC=5; cfg wide "6 7" -GNC=3 -GFW=32 -GDW=20 -GPW=18; }
echo "PASS all"
