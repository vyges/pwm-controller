# make       lint and the bench in three configurations (Verilator 5)
# make faults  check that the bench notices planted faults
.PHONY: all faults clean
all:
	./run.sh
faults:
	python3 mutants.py
clean:
	rm -rf ../build
