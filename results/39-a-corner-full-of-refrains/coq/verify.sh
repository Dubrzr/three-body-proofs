#!/bin/bash
# bash coq/verify.sh [-j N] : puts the files of result XXXVII and those of this folder together in coq/all, compiles everything with Coq 8.18 and prints the axioms.
# The sixteen files W4_*.v use native_compute and take about an hour and a half each. COQC chooses the compiler (default: coqc); native-coq.sh, in result XXXVII, builds one with the native compiler, which the Ubuntu package lacks.
cd "$(dirname "$0")"; J=4; [ "$1" = -j ] && J=$2; export COQC=${COQC:-coqc}; ulimit -s unlimited
mkdir -p all; cp ../../37-a-trio-that-never-separates/coq/*.v *.v all/; cd all
coqdep -R . "" *.v > .deps 2>/dev/null
printf 'V := $(wildcard *.v)\nall: $(V:.v=.vo)\n%%.vo: %%.v\n\t@$(COQC) -R . "" $< > $<.log 2>&1 || { echo "REJECTED $<"; tail -20 $<.log; exit 1; }\n\t@echo "accepted $<"\ninclude .deps\n' > .make
make -f .make -j $J all && echo "ALL ACCEPTED" && grep -A200 "^Axioms" Total39.v.log
