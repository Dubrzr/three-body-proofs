#!/bin/bash
# compile kam3/ (le calcul du developpement d'ordre 3 le long de l'orbite 8, 12, 15)
set -e
. outils/env.sh; ulimit -s unlimited
coqdep -R kam3 "" kam3/*.v > deps3.mk 2>/dev/null
cat > bib3.mk <<'M'
V := $(wildcard kam3/*.v)
all: $(V:.v=.vo)
%.vo: %.v
	@$(COQN) -R kam3 "" $< > $<.log 2>&1 || { tail -20 $<.log; exit 1; }
include deps3.mk
M
time make -f bib3.mk -j4 all
