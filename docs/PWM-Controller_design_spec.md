# PWM Controller: design specification

Version 2.0.0. The registers and behaviour below are what the RTL does and what `tb/tb_pwm_controller.sv` checks.

## Overview

Up to eight independent PWM channels behind an APB port. Each channel has its own period, duty cycle, phase, dead time, complementary output and polarity.

```
 APB --> pwm_apb_slave --> pwm_scaler --> pwm_channel x N --> pwm_o, pwm_n_o
               |                              ^      ^
               +--> pwm_irq_controller        |      |
                                 pwm_sync_controller pwm_fault_protection
                                       ^ sync_i         ^ fault_i
```

| Module | Does |
|---|---|
| `pwm_controller` | top: wiring and the common prescaler |
| `pwm_apb_slave` | registers |
| `pwm_scaler` | turns duty and phase (fractions of the period) into counts, with one serial multiplier for all channels |
| `pwm_channel` | period counter, comparison, dead time, output gate, polarity |
| `pwm_sync_controller` | common restart, `sync_o` |
| `pwm_fault_protection` | output shut-off and latch |
| `pwm_irq_controller` | pending bits, `irq_o` |

## Parameters

| Name | Default | Range | Meaning |
|---|---|---|---|
| `NUM_CHANNELS` | 8 | 1 to 8 | channels |
| `FREQ_WIDTH` | 24 | 16 to 32 | bits of the period |
| `DUTY_WIDTH` | 16 | 12 to 20 | bits of the duty cycle |
| `PHASE_WIDTH` | 16 | 12 to 20 | bits of the phase |
| `APB_ADDR_WIDTH` | 12 | 9 to 16 | address bits |

## Ports

| Name | Direction | Width | Description |
|---|---|---|---|
| `pclk_i` | input | 1 | the only clock |
| `preset_n_i` | input | 1 | reset, active low; release it in step with `pclk_i` |
| `psel_i`, `penable_i`, `pwrite_i` | input | 1 | APB control |
| `paddr_i` | input | `APB_ADDR_WIDTH` | APB byte address |
| `pwdata_i`, `prdata_o` | input, output | 32 | APB data |
| `pready_o` | output | 1 | always high: no wait states |
| `pslverr_o` | output | 1 | high for an address without a register, or not a multiple of four |
| `pwm_o`, `pwm_n_o` | output | `NUM_CHANNELS` | outputs and complementary outputs |
| `sync_i` | input | 1 | common restart, rising edge, any clock |
| `sync_o` | output | 1 | one-clock pulse for other controllers on the same clock |
| `fault_i` | input | 1 | high switches all outputs off, any clock |
| `fault_o` | output | 1 | a fault is latched |
| `irq_o` | output | 1 | an enabled interrupt is pending |
| `busy_o` | output | 1 | at least one channel is running |

There are no byte strobes: every write is 32 bits.

## Registers

Bits not listed read as zero and ignore writes.

| Address | Name | Access | Reset |
|---|---|---|---|
| 0x000 | `GLOBAL_CTRL` | RW | 0 |
| 0x004 | `GLOBAL_STATUS` | RO | 0 |
| 0x008, 0x00C | reserved | reads 0 | 0 |
| 0x010 | `SYNC_CONFIG` | RW | 0 |
| 0x014 | `FAULT_CONFIG` | RW | 0 |
| 0x018 | `IRQ_ENABLE` | RW | 0 |
| 0x01C | `IRQ_STATUS` | write 1 to clear | 0 |
| 0x100 + 0x18 x channel | `CHx_CTRL` | RW | 0 |
| + 0x04 | `CHx_FREQ` | RW | 0 |
| + 0x08 | `CHx_DUTY` | RW | half scale (0x8000) |
| + 0x0C | `CHx_PHASE` | RW | 0 |
| + 0x10 | `CHx_DEADTIME` | RW | 0 |
| + 0x14 | `CHx_STATUS` | RO | 0 |

| Register | Bits | Meaning |
|---|---|---|
| `GLOBAL_CTRL` | 31 | enable of the whole controller |
| | 29 | sync mode |
| | 28 | fault protection: latch a fault |
| | 23:16 | channel enables, one bit each |
| | 7:0 | prescaler P: the channels count once every P + 1 clocks |
| `GLOBAL_STATUS` | 23:16 | channels running |
| | 8 | fault latched |
| | 7 | any channel running |
| `SYNC_CONFIG` | 31 | write 1: restart all channels now; reads 0 |
| | 2:0 | channel whose period start drives `sync_o` |
| `FAULT_CONFIG` | 1 | `fault_i` now (read only) |
| | 0 | fault latched; write 1 to clear, once `fault_i` is low |
| `IRQ_ENABLE`, `IRQ_STATUS` | 8 | a fault began |
| | 7:0 | a period of the channel ended |
| `CHx_CTRL` | 31 | channel enable |
| | 30 | complementary output enable |
| | 25 | invert `pwm_n_o` |
| | 24 | invert `pwm_o` |
| `CHx_FREQ` | `FREQ_WIDTH` | period in counting steps; 0 keeps the channel off |
| `CHx_DUTY` | `DUTY_WIDTH` | duty cycle as a fraction of the period: 0x8000 is 50 %, 0xFFFF is 100 % |
| `CHx_PHASE` | `PHASE_WIDTH` | delay as a fraction of the period: 0x4000 is 90 degrees |
| `CHx_DEADTIME` | 15:0 | dead time in clocks of `pclk_i`, not prescaled |
| `CHx_STATUS` | 15 | period interrupt pending |
| | 14 | stopped by a fault |
| | 13 | running |

## Behaviour

- **Frequency:** `pclk_i` / ((P + 1) x `CHx_FREQ`). **High time:** `CHx_FREQ` x `CHx_DUTY` / 65536 steps, rounded down; phase likewise.
- **Enable:** a channel runs when `GLOBAL_CTRL` bit 31 is set together with either its bit in `GLOBAL_CTRL` or bit 31 of its `CHx_CTRL`. Clearing them stops it at once, both outputs off.
- **New values:** a new period and duty cycle take effect together at the end of a period; none is cut short. A new phase takes effect at the next start or restart.
  Working out new counts takes about 20 clocks a channel; a channel waits for that before it starts.
- **Starting together:** channels enabled by one write to `GLOBAL_CTRL` start in the same clock, at their phase offsets.
- **Dead time:** an output goes off at once, and on only after both outputs of the channel have been off for the dead time. A pulse shorter than that does not appear. The two outputs are never on together.
- **Polarity:** inverts the pin. "Off" is then the high level, also during a fault. In reset the pins are low.
- **Sync mode:** a rising edge of `sync_i` restarts all running channels at their phase offsets, four clocks later, and `sync_o` pulses. Outside sync mode `sync_i` is ignored and `sync_o`
  pulses at each period start of the chosen channel.
- **Fault:** while `fault_i` is high all outputs are off, without needing a clock and whatever the settings. Without fault protection the channels then start again by themselves; with it they stay
  off until software clears the latch. A pulse must last two clocks to be sure of being latched.
- **Interrupts:** `irq_o` stays high until every enabled pending bit is cleared. An event in the same clock as its clear is kept.

## Example: 20 kHz, 25 %, complementary outputs with 500 ns dead time, from 100 MHz

```
write 0x104 = 5000          period: 100 MHz / 20 kHz
write 0x108 = 0x4000        25 %
write 0x110 = 50            500 ns
write 0x100 = 0x40000000    complementary output on
write 0x000 = 0x90010000    controller on, fault protection on, channel 0 on
```

## Integration

- Constrain `sync_i` and `fault_i` as asynchronous. The path from `fault_i` to the outputs is combinational.
- The outputs come from flip-flops through a gate for fault and polarity.
- Choose polarity and dead time before enabling a channel.

## Changes from 1.0.0

Ports, parameters and register addresses are unchanged. For software and integration:

- Duty cycle and phase are fractions of the period, `CHx_FREQ` is the period in steps.
- The complementary output has its own enable, `CHx_CTRL` bit 30, off after reset.
- The bits of the status, fault and interrupt registers are as listed above; interrupts are held until cleared.
- `CLOCK_CONFIG` and `GLOBAL_CTRL` bit 30 are reserved: there is no PLL, the prescaler sets the counting rate.
- An address without a register answers with an error.
