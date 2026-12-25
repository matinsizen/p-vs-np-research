# Reproducible build + run for all C experiments.
# Usage:  make -C c_experiments all       (build)
#         make -C c_experiments data      (build + run, writes ../data/)
CC ?= gcc
CFLAGS ?= -O2 -std=c11 -Wall

EXPERIMENTS = dpll_scaling circuit_minsize

all: $(EXPERIMENTS:%=build_%)

build_%:
	$(CC) $(CFLAGS) -o $*/$(notdir $*) $*/$(notdir $*).c

test: all
	./dpll_scaling/dpll 3 > /dev/null && echo "dpll_scaling: OK (smoke)"
	./circuit_minsize/minsize > /dev/null && echo "circuit_minsize: OK (smoke)"

data: all test
	./dpll_scaling/dpll 200 > ../data/dpll_scaling.csv
	./circuit_minsize/minsize > ../data/circuit_minsize_n3.csv

clean:
	rm -f dpll_scaling/dpll circuit_minsize/minsize

.PHONY: all test data clean
