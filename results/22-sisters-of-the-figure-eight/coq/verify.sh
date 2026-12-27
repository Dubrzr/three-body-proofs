#!/bin/bash
# Compiles the proof « the figure eight has infinitely many sisters » and prints its axioms.  Usage: bash verify.sh     (about one minute)
# Compile results X and XI first: bash ../../10-every-family/coq/verify.sh -j 4 ; bash ../../11-every-braid/coq/verify.sh -j 4
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
X=../../10-every-family/coq; XI=../../11-every-braid/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $XI/EveryBraid.vo ] || { echo "Compile results X and XI first: bash $X/verify.sh -j 4 && bash $XI/verify.sh -j 4"; exit 1; }
O=(-R $X "" -R $XI "" -R . "")
for m in Glisse ReseauG Periode Miroirs22 Sisters; do coqc "${O[@]}" "$m.v" > "$m.log" 2>&1 && echo "$m accepted" || { echo "$m NOT ACCEPTED"; tail -5 "$m.log"; exit 1; }; done
echo 'Require Import Sisters. Print Assumptions mirror_words. Print Assumptions sisters. Print Assumptions twins. Print Assumptions types.' > Axioms22.v
echo "Axioms:"; coqc "${O[@]}" Axioms22.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | grep -v Int63 | grep -v Uint63 | sort -u; rm -f Axioms22.* .Axioms22.aux
echo "(and the 63-bit integers of Coq, with their specifications)"; echo "ALL ACCEPTED"
