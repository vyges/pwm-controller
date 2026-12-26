# Architecture: PWM Controller

How version 2.0.0 is built inside. Ports, registers and behaviour for users are in [the design specification](PWM-Controller_design_spec.md).

## Block diagram

```
            +---------------+ period, duty, phase +------------+ counts  +-----------------+
 APB <----> | pwm_apb_slave |-------------------->| pwm_scaler |-------->| pwm_channel x N |--> pwm_o
            |   registers   | dead time, polarity, enables       |       |                 |--> pwm_n_o
            |               |------------------------------------------->|                 |
            +---------------+                      prescaler ---tick---->|                 |
              ^     ^     ^                                              +-----------------+
              |     |     |                                    restart ^  stop, ^    | period start,
              |     |     |                                            |  gate  |    | period end
              |     |     |   +---------------------+                  |        |    |
 sync_i ------|-----|-----|-->| pwm_sync_controller |------------------+        |    +--> sync, irq
              |     |     |   +---------------------+--> sync_o                 |
              |     |     |   +----------------------+                          |
 fault_i -----|-----|-----+-->| pwm_fault_protection |--------------------------+
              |     |         +----------------------+--> fault_o
              |     |         +--------------------+
              +-----+-------->| pwm_irq_controller |--> irq_o
                              +--------------------+
```

Everything runs on `pclk_i`. `sync_i` and `fault_i` each pass two flip-flops before the logic uses them.

## Registers: `pwm_apb_slave`

No wait states: a write takes effect at the end of the access phase, a read is combinational. Every address is compared in full, so an address without a register answers with an error.
A write to the period, duty cycle or phase of a channel also marks that channel as changed.

## From fractions to counts: `pwm_scaler`

Duty cycle and phase are fractions of the period, the channels compare counts. One serial multiplier serves all channels:

1. It takes the lowest-numbered changed channel and copies its three settings.
2. It adds and halves, one bit of the fraction a clock, for duty cycle and phase side by side. The bits dropped on the way cannot change the result, which is the exact product rounded down.
3. It hands period, high time and phase offset to the channel together.

A write during the calculation marks the channel again, so the last value always wins. A duty cycle of all ones gives the whole period.
With the default widths a channel takes about 20 clocks. Channels start only when no calculation is waiting, so channels enabled together start together.

## Counting: `pwm_channel`

- **Two sets of values.** The scaler writes the waiting set; the channel copies period and high time from it at the end of a period, at a start and at a restart. No period is a mix of old and new.
- **Counter.** Counts from 0 to period - 1, one step for each tick of the common prescaler. The output is wanted high while the count is below the high time.
- **Phase.** A start or restart sets the counter to period - offset instead of 0, so the channel runs as if it had been delayed by the offset all along.
- **Dead time.** One counter, reloaded while either output is on, running down while both are off. An output may go on only when it has run out. Going off never waits.
  "High wanted" and "low wanted" exclude each other, so the two outputs cannot be on in the same clock, whatever the settings do.
- **Output.** Flip-flop, then the fault gate, then polarity.

## Synchronisation: `pwm_sync_controller`

The restart comes from the rising edge of `sync_i` (in sync mode) or from software. It sets every running channel and the prescaler in the same clock.

| Clock after `sync_i` rises | 1 | 2 | 3 | 4 |
|---|---|---|---|---|
| | first flip-flop | second flip-flop | restart | counters set, `sync_o` high |

## Fault: `pwm_fault_protection`

Two paths, one for speed and one for memory:

- **Direct:** `fault_i` closes the output gates combinationally. It works with the clock stopped.
- **Clocked:** the synchronised fault stops the channels and, with protection enabled, sets the latch. The first synchroniser flip-flop also holds the gates closed, so that a short fault does not
  let an output back on before the clocked path takes over.

The latch cannot be cleared while the fault lasts, and switching protection off does not clear it.

## Interrupts: `pwm_irq_controller`

One pending bit for each channel and one for faults. Setting wins over clearing in the same clock, so no event is lost. `irq_o` is a flip-flop, one clock behind the pending bits.

## Verification

`tb/run.sh` compares both outputs of every channel with a model on every clock, for random settings and three parameter sets, and checks throughout that no channel has both outputs on.
`tb/mutants.py` plants faults in copies of the RTL and checks that the bench notices each one.
