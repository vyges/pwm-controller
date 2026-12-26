[![Vyges IP Template](https://img.shields.io/badge/template-vyges--ip--template-blue)](https://github.com/vyges/vyges-ip-template)
[![Use this template](https://img.shields.io/badge/Use%20this%20template-vyges--ip--template-brightgreen?style=for-the-badge)](https://github.com/vyges/vyges-ip-template/generate)
![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)

# PWM Controller IP - Quickstart

## Overview
Up to eight independent PWM channels behind an APB port, for motor control, power conversion and lighting.

- **Per channel:** 24-bit period, 16-bit duty cycle (0 to 100 %), 16-bit phase, dead time, complementary output, polarity
- **Clean updates:** a new period and duty cycle take effect together at a period boundary
- **Fault input:** switches every output off without needing a clock; can be latched until software clears it
- **Synchronisation:** common restart from a pin or by software, and an output to lead other controllers
- **Interrupts:** end of period for each channel, and fault
- **One clock**, no vendor primitives

## Directory Structure
- `rtl/` - SystemVerilog RTL; `files.f` lists it in order
- `tb/` - self-checking testbench
- `integration/` - example wrappers
- `flow/` - Vivado and OpenLane starting points
- `docs/PWM-Controller_design_spec.md` - ports, registers and behaviour
- `docs/architecture.md` - how it is built inside

## Simulation (Verilator 5)
```sh
tb/run.sh                 # lint, then the bench in three configurations; ends with PASS
python3 tb/mutants.py     # plants faults in copies of the RTL and checks that the bench notices each one
```
The bench compares every output on every clock with a model written from the register description, for random settings of all channels.

## FPGA Synthesis (Vivado)
```sh
cd flow/vivado/
vivado -mode batch -source create_project.tcl
```
Synthesizes, places and routes the controller by itself for an Arty A7-35 at 125 MHz.

## ASIC Synthesis
The RTL is synthesized with Yosys to the SkyWater 130 nm library. `flow/openlane/config.json` is a starting point for a layout; no layout has been made of this version.

## Quick start
20 kHz at 25 % on channel 0, from a 100 MHz clock:

| Write | Value | |
|---|---|---|
| `0x104` | 5000 | period in clocks |
| `0x108` | 0x4000 | 25 % |
| `0x000` | 0x80010000 | controller on, channel 0 on |

## Version 2.0.0
Ports, parameters and register addresses are those of 1.0.0. Several register bits have changed meaning: see "Changes from 1.0.0" in the design specification before moving software over.

## License

Apache-2.0 License - see [LICENSE](LICENSE) for details.

**Important**: The Apache-2.0 license applies to the **hardware IP content** (RTL, documentation, testbenches, etc.) that you create using this template. The template structure, build processes, tooling workflows, and AI context/processing engine are provided as-is for your use but are not themselves licensed under Apache-2.0.

For detailed licensing information, see [LICENSE_SCOPE.md](LICENSE_SCOPE.md).

## Support
For questions, open an issue or contact the Vyges IP team.
