#!/bin/bash
# Compiles the theorem « any shape in, any shape out » and prints its axioms.  Usage: bash verify.sh
# About 35 minutes of computation in all, shared between the cores of the machine (10 minutes with four cores).
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
export XX=../../20-any-past-any-future/coq V=../../23-a-visitor-that-leaves-no-trace/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $XX/Flot.v ] && [ -f $V/Vis.v ] || { echo "The folders of results XX and XXIII are needed next to this one: some of their general tools are used here."; exit 1; }
one() { coqc "${@:2}" "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; exit 1; }; }
ici() { one "$1" -R $XX "" -R $V "" -R . ""; }
export -f one ici
# twelve general tools of result XX (exact computation, existence and continuity of motions) and five of result XXIII, compiled only if they are not there yet
for m in Num Gen1 Gen2 Gen3 Gen4 Gen5 Local Flot Outils Topo1 ModCode ModRing; do [ -f $XX/$m.vo ] || (cd $XX && one $m) || exit 1; done
for m in ProgV Vis Pol3 Pol3P Pol3Q; do [ -f $V/$m.vo ] || (cd $V && one $m -R $XX "" -R . "") || exit 1; done
for m in Conti ProgD Pas25 Pas25P Mouv Asy Fin25 Contf Damier Fuite25 Depart25 Carre25 Cellule Route Asym25 AnyShape Newton25 Infini25; do (ici $m) || exit 1; done
# the only long computations: 13,617 steps of motion, for all the masses of the third body and all the starts of the edge of the square, in nine files
printf '%s\n' CertZ0 CertZ1 CertZ2 CertZ3 CertZ7 CertZ5 CertZ6 CertZ4 CertW | xargs -P "$(nproc)" -I{} bash -c 'ici {} || exit 255' || exit 1
for m in Tous Scatter; do (ici $m) || exit 1; done
echo 'Require Import Scatter. Print Assumptions any_shape_in_any_shape_out. Print Assumptions from_equilateral_to_line.' > Axioms25.v
echo "Axioms:"; coqc -R $XX "" -R $V "" -R . "" Axioms25.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | grep -v Int63 | grep -v Uint63 | sort -u; rm -f Axioms25.* .Axioms25.aux
echo "(and the 63-bit integers of Coq, with their specifications)"; echo "ALL ACCEPTED"
