#!/bin/bash
# Compiles the three theorems of « a group which stays together must breathe » and prints their axioms.  Usage: bash verify.sh     (about ten seconds)
# Needs Coq 8.18 with Coquelicot. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot
cd "$(dirname "$0")" || exit 1
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
for m in Bend Bodies Settle Crossing; do coqc -R . "" "$m.v" > "$m.log" 2>&1 && echo "$m accepted" || { echo "$m NOT ACCEPTED"; tail -5 "$m.log"; exit 1; }; done
echo 'Require Import Crossing. Print Assumptions every_bounded_motion_crosses. Print Assumptions no_motion_stays_below. Print Assumptions again_and_again.' > Axioms24.v
echo "Axioms:"; coqc -R . "" Axioms24.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | sort -u; rm -f Axioms24.* .Axioms24.aux; echo "ALL ACCEPTED"
