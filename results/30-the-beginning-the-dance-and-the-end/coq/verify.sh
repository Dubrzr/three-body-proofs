#!/bin/bash
# Compiles the proof « the beginning, the dance and the end » and prints its axioms.  Usage: bash verify.sh     (about one minute)
# Compile results X, XI, XII and XIII first (this is the long part), each with its own verify.sh:
#   for r in 10-every-family 11-every-braid 12-from-rest-to-rest 13-the-ending; do bash ../../$r/coq/verify.sh -j 4; done
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
X=../../10-every-family/coq; B=../../11-every-braid/coq; Y=../../12-from-rest-to-rest/coq; E=../../13-the-ending/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $E/EveryEnding.vo ] || { echo "Compile results X, XI, XII and XIII first (see the top of this script)."; exit 1; }
O=(-R $X "" -R $B "" -R $Y "" -R $E "" -R . "")
for m in Deux32 Chaine32 Mouv32 Mots32 Trajet32 Sansfin32 Capture32 Final32 BeginningDanceEnd; do coqc "${O[@]}" "$m.v" > "$m.log" 2>&1 && echo "$m accepted" || { echo "$m NOT ACCEPTED"; tail -5 "$m.log"; exit 1; }; done
echo 'Require Import BeginningDanceEnd. Print Assumptions the_beginning_the_dance_and_the_end. Print Assumptions captured_for_ever. Print Assumptions free_at_last.' > Axioms30.v
echo "Axioms:"; coqc "${O[@]}" Axioms30.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | grep -v Int63 | grep -v Uint63 | sort -u; rm -f Axioms30.* .Axioms30.aux
echo "(and the 63-bit integers of Coq, with their specifications)"; echo "ALL ACCEPTED"
