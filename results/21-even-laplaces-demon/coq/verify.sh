#!/bin/bash
# Compiles the proof « even Laplace's demon cannot tell » and prints its axioms.  Usage: bash verify.sh     (about one minute)
# Compile result XX first: bash ../../20-any-past-any-future/coq/verify.sh
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
XX=../../20-any-past-any-future/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $XX/AnyPastAnyFuture.vo ] || { echo "Compile result XX first: bash $XX/verify.sh"; exit 1; }
for m in Cheminf Rat Machine Arbre Arc Outils2 Serie Ana Flotana Temps Boucle NoMethod Usual; do coqc -R $XX "" -R . "" "$m.v" > "$m.log" 2>&1 && echo "$m accepted" || { echo "$m NOT ACCEPTED"; tail -5 "$m.log"; exit 1; }; done
echo 'Require Import NoMethod. Print Assumptions no_method. Print Assumptions no_method_s.' > Axioms21.v
echo "Axioms:"; coqc -R $XX "" -R . "" Axioms21.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | grep -v Int63 | grep -v Uint63 | sort -u; rm -f Axioms21.* .Axioms21.aux
echo "(and the 63-bit integers of Coq, with their specifications)"; echo "ALL ACCEPTED"
