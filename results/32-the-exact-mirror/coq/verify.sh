#!/bin/bash
# Compiles the theorem « exact mirror » (any three masses), and prints its axioms.  Usage: bash verify.sh
# The files of this folder take about five minutes. The files of result XXVIII, and the general tools which they need, are compiled first if they are not there yet: about fifteen minutes more.
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
export XX=../../20-any-past-any-future/coq V=../../23-a-visitor-that-leaves-no-trace/coq T=../../26-any-triangle-in-almost-any-triangle-out/coq S=../../28-the-same-triangle-turned-as-you-like/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $XX/Flot.v ] && [ -f $V/Vis.v ] && [ -f $T/Triangles.v ] && [ -f $S/Final30.v ] || { echo "The folders of results XX, XXIII, XXVI and XXVIII are needed next to this one: some of their tools are used here."; exit 1; }
one() { coqc "${@:2}" "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; exit 1; }; }
ici() { one "$1" -R $XX "" -R $V "" -R $T "" -R $S "" -R . ""; }
# result XXVIII and its tools (the cheapest path, its near-collisions, the words of the statement)
[ -f $S/Final30.vo ] || bash $S/verify.sh | grep -v "Axioms\|ALL ACCEPTED" || exit 1
[ -f $S/Final30.vo ] || { echo "Result XXVIII was not accepted."; exit 1; }
# 1. a motion which comes out of a triple collision cannot be the cheapest one: the area of the triangle, the shape near the collision, the price, and the detour (checked with whole numbers)
for m in Monde35 Aire35 Equi35 Forme35 Quasi35 Relev35 Cout35 Depart35 Refl35 Coin35 Bas35 Detour35 Detreel35 Piece35 Pres35 Concu35 Total35 Triple35 Fini35; do (ici $m) || exit 1; done
# 2. the cheapest path from the line to a large triangle exists, it starts at right angles to the line, and it ends with the right velocities
for m in Petit35 Depmin35 Var35 Essai35 Calib35; do (ici $m) || exit 1; done
# 3. it stays away from the collisions, except perhaps at the start
for m in Demi35 Corde35 Demic35 Loin35 Paires35 Gros35 Suivi35 Recolle35 Limit35 Sanstriple35; do (ici $m) || exit 1; done
# 4. at the start, two stars may be very close: the true motion passes the collision by a hair, and stays symmetric
for m in Demir35 Demit35 Cible35 Eject35 Symdep35 Suitsym35; do (ici $m) || exit 1; done
# 5. for ever, in the past and in the future, then the statement
for m in Coeur35 ExactMirror Mots35 Fin35 Hors35 Exact35; do (ici $m) || exit 1; done
echo 'Require Import Exact35. Print Assumptions exact_mirror.' > Axioms35.v
echo "Axioms:"; coqc -R $XX "" -R $V "" -R $T "" -R $S "" -R . "" Axioms35.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | sort -u; rm -f Axioms35.* .Axioms35.aux; echo "ALL ACCEPTED"
