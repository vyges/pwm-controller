# Synthesis, placement and routing of pwm_controller by itself (out of context), Arty A7-35, 125 MHz.
# Run from this folder: vivado -mode batch -source create_project.tcl
set root [file normalize [file join [file dirname [info script]] ../..]]
set f [open $root/files.f]; set names [split [string trim [read $f]] "\n"]; close $f
foreach name $names { read_verilog -sv $root/$name }
synth_design -top pwm_controller -part xc7a35ticsg324-1L -mode out_of_context
create_clock -period 8 [get_ports pclk_i]
opt_design
place_design
route_design
report_utilization
report_timing_summary -no_detailed_paths
