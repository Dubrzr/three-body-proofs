#!/bin/bash
# Compiles the proof about the Pythagorean three-body problem and prints its axioms.  Usage: bash verify.sh     (about 30 minutes on two cores)
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
one() { coqc "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; exit 255; }; }
export -f one
for m in Statement19 Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Base Cert Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Long2 Cube Local Outils Fuite Fuite2 Fuite3 Newton19 Unic19 Total19 Fin19 Num19; do one $m || exit 1; done
# the 2016 steps, in eight pieces: this is the long part, shared between the cores
seq 1 8 | xargs -P "$(nproc)" -I{} bash -c 'one V_{}' || exit 1
one PythagoreanProblem || exit 1
echo 'Require Import PythagoreanProblem. Print Assumptions pythagorean_problem.' > Axioms19.v
echo "Axioms:"; coqc Axioms19.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | grep -v Int63 | grep -v Uint63 | sort -u; rm -f Axioms19.* .Axioms19.aux
echo "(and the 63-bit integers of Coq, with their specifications)"; echo "ALL ACCEPTED"
