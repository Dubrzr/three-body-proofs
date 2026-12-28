#!/bin/bash
# Compiles the four theorems of « only equals can follow one another » and prints their axioms.  Usage: bash verify.sh   (about fifteen seconds)
# Needs Coq 8.18 with Coquelicot. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot
cd "$(dirname "$0")" || exit 1
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
# the tools, the heart of the proof, the statements, then the four theorems
for m in Renverse Suivre Follow Equals Springs Circle; do
  coqc -Q . "" "$m.v" > "$m.log" 2>&1 && echo "$m accepted" || { echo "$m NOT ACCEPTED"; tail -5 "$m.log"; exit 1; }
done
echo 'Require Import Equals Springs Circle. Print Assumptions only_equals. Print Assumptions every_attraction. Print Assumptions springs. Print Assumptions equals_do.' > Axioms34.v
echo "Axioms:"; coqc -Q . "" Axioms34.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | sort -u; rm -f Axioms34.* .Axioms34.aux; echo "ALL ACCEPTED"
