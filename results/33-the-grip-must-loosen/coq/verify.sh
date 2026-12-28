#!/bin/bash
# Compiles the three theorems of « the grip must loosen » and prints their axioms.  Usage: bash verify.sh
# The files of this folder take less than a minute. Result XXIII, and the general tools of result XX which it needs, are compiled first if they are not there yet: about five minutes more.
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
export XX=../../20-any-past-any-future/coq V=../../23-a-visitor-that-leaves-no-trace/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $XX/Flot.v ] && [ -f $V/Once.v ] || { echo "The folders of results XX and XXIII are needed next to this one: their definitions and some of their tools are used here."; exit 1; }
one() { coqc "${@:2}" "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; exit 1; }; }
ici() { one "$1" -R $XX "" -R $V "" -R . ""; }
# result XXIII: a visitor that leaves no trace
[ -f $V/Once.vo ] && [ -f $V/NoTrace.vo ] || bash $V/verify.sh | grep -v "Axioms\|ALL ACCEPTED" || exit 1
[ -f $V/Once.vo ] && [ -f $V/NoTrace.vo ] || { echo "Result XXIII was not accepted."; exit 1; }
# 1. the first passage, for any masses, then the way out: if the pair does not open when the visitor stops, the visitor could not have stopped
for m in Serrage Arrivee Ineg Sortie Etreinte; do (ici $m) || exit 1; done
# 2. a visitor which is slow enough is always stopped, however light it is
for m in Lent Zero Capture0; do (ici $m) || exit 1; done
# 3. the statements, from Newton's equations
for m in Grip Loosens Slightly; do (ici $m) || exit 1; done
echo 'Require Import Loosens Slightly. Print Assumptions the_grip_must_loosen. Print Assumptions the_grip_loosens_slightly. Print Assumptions the_exact_threshold.' > Axioms33.v
echo "Axioms:"; coqc -R $XX "" -R $V "" -R . "" Axioms33.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | sort -u; rm -f Axioms33.* .Axioms33.aux; echo "ALL ACCEPTED"
