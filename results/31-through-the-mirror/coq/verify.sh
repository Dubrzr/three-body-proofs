#!/bin/bash
# Compiles the theorems « mirror image », « crossed triangles » and « good pairs » (three equal stars, two triangles which go round in opposite senses), and prints their axioms.  Usage: bash verify.sh
# The files of this folder take about two minutes. The files of results XXVIII and XXIX, and the general tools which they need, are compiled first if they are not there yet: about twenty-five minutes more.
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
export XX=../../20-any-past-any-future/coq V=../../23-a-visitor-that-leaves-no-trace/coq T=../../26-any-triangle-in-almost-any-triangle-out/coq S=../../28-the-same-triangle-turned-as-you-like/coq N=../../29-any-triangle-in-any-triangle-out/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $XX/Flot.v ] && [ -f $V/Vis.v ] && [ -f $T/Triangles.v ] && [ -f $S/Final30.v ] && [ -f $N/Final31.v ] || { echo "The folders of results XX, XXIII, XXVI, XXVIII and XXIX are needed next to this one: some of their tools are used here."; exit 1; }
one() { coqc "${@:2}" "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; exit 1; }; }
ici() { one "$1" -R $XX "" -R $V "" -R $T "" -R $S "" -R $N "" -R . ""; }
# results XXVIII and XXIX and their tools (the cheapest path, its near-collisions, the sixteen kinds of paths, the words of the statement)
[ -f $N/Final31.vo ] || bash $N/verify.sh | grep -v "Axioms\|ALL ACCEPTED" || exit 1
[ -f $N/Final31.vo ] || { echo "Result XXIX was not accepted."; exit 1; }
# 1. near a triple collision, a detour is cheaper when the triangle must turn over: ten detours, checked with whole numbers, for all the angles
for m in Data33 Lagr33 Angle33 Choc33 Face33 Comp33; do (ici $m) || exit 1; done
# 2. the cheapest path of a kind stays away from a triple collision, and it starts and ends with the right velocities
for m in Niveau33 Milieu33 Debut33 Coeur33; do (ici $m) || exit 1; done
# 3. the crossed triangles: when a path has to go through two gates, or through three, it cannot take a short cut
for m in Echange33 Mots33 Trois33 Paires33 Classes33; do (ici $m) || exit 1; done
# 4. the special cases, then the three theorems
for m in Strict33 Ouvert33 Mirror Miroir33 Toutes33 Plupart33; do (ici $m) || exit 1; done
echo 'Require Import Miroir33 Plupart33. Print Assumptions mirror_image. Print Assumptions crossed_triangles. Print Assumptions good_pairs.' > Axioms33.v
echo "Axioms:"; coqc -R $XX "" -R $V "" -R $T "" -R $S "" -R $N "" -R . "" Axioms33.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | sort -u; rm -f Axioms33.* .Axioms33.aux; echo "ALL ACCEPTED"
