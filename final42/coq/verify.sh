#!/bin/bash
# Compiles the proof of the one-star part of result XLII, then prints the axioms used by its theorem (FiveOrbits.v).
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
# One file at a time, about three hours: bash verify.sh        On several cores (needs make): bash verify.sh -j 4
cd "$(dirname "$0")" || exit 1
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
if [ "$1" = "-j" ]; then
  command -v make >/dev/null || { echo "make was not found: install it, or run this script without -j."; exit 1; }
  coq_makefile -f _CoqProject -o CoqMakefile && make -f CoqMakefile -j "${2:-2}" || { echo "NOT ACCEPTED: see the message above"; exit 1; }
  touch FiveOrbits.v; coqc -R . "" FiveOrbits.v || { echo "NOT ACCEPTED: FiveOrbits"; exit 1; }
  echo "ALL ACCEPTED"; exit 0
fi
t0=$(date +%s)
for m in $(cat order.txt); do
  t=$(date +%s); coqc -R . "" "$m.v" > "$m.log" 2>&1 || { echo "$m NOT ACCEPTED"; tail -5 "$m.log"; exit 1; }
  echo "$m accepted, $(( $(date +%s)-t )) s"
done
sed -n '/^Axioms/,$p' FiveOrbits.log; echo "ALL ACCEPTED in $(( $(date +%s)-t0 )) s"
