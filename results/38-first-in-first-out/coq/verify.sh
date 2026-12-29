#!/bin/bash
# bash coq/verify.sh [-j N] : compiles the whole proof with Coq 8.18 and prints its axioms.
# The flight plans (Cases*.v and Tube*.v, packed in flight-plans.tar.xz) use native_compute and take up to twenty minutes each. COQC chooses the compiler (default: coqc); ../../37-a-trio-that-never-separates/coq/native-coq.sh builds one with the native compiler, which the Ubuntu package lacks.
cd "$(dirname "$0")"; J=4; [ "$1" = -j ] && J=$2; export COQC=${COQC:-coqc}; ulimit -s unlimited
[ -e flight-plans.tar.xz ] && tar xJf flight-plans.tar.xz
coqdep -R . "" *.v > .deps 2>/dev/null
printf 'V := $(wildcard *.v)\nall: $(V:.v=.vo)\n%%.vo: %%.v\n\t@$(COQC) -R . "" $< > $<.log 2>&1 || { echo "REJECTED $<"; tail -20 $<.log; exit 1; }\n\t@echo "accepted $<"\ninclude .deps\n' > .make
make -f .make -j $J ${CIBLES:-all} && echo "ALL ACCEPTED" && { [ -z "$CIBLES" ] || exit 0; } && grep -A200 "^Axioms" Fin38.v.log
