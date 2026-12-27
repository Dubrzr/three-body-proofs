#!/bin/bash
# Compiles the theorems « any pair » (three equal stars: any triangle in, any triangle out, in the same sense) and « identical stars », and prints their axioms.  Usage: bash verify.sh
# The files of this folder take about six minutes. The general tools of results XX, XXIII and XXVI and the files of result XXVIII are compiled first if they are not there yet: about a quarter of an hour more.
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
export XX=../../20-any-past-any-future/coq V=../../23-a-visitor-that-leaves-no-trace/coq T=../../26-any-triangle-in-almost-any-triangle-out/coq S=../../28-the-same-triangle-turned-as-you-like/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $XX/Flot.v ] && [ -f $V/Vis.v ] && [ -f $T/Triangles.v ] && [ -f $S/Final30.v ] || { echo "The folders of results XX, XXIII, XXVI and XXVIII are needed next to this one: some of their tools are used here."; exit 1; }
one() { coqc "${@:2}" "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; exit 1; }; }
ici() { one "$1" -R $XX "" -R $V "" -R $T "" -R $S "" -R . ""; }
# result XXVIII and its own tools (existence of motions, the cheapest path, near-collisions, the words of the statement)
[ -f $S/Final30.vo ] || bash $S/verify.sh | grep -v "Axioms\|ALL ACCEPTED" || exit 1
[ -f $S/Final30.vo ] || { echo "Result XXVIII was not accepted."; exit 1; }
# 1. three points of the plane, seen as two complex numbers (sixteen ways to lift each triangle), and the classes of paths
for m in Spin31 Disque31 Calib31 Coupe31 Exis31 Conc31 Loc31 Rel31 Deck31 Traverse31 Topo31 Lisse31 Relie31 RotS31 Seg31 Tour31 Iso31 Hopf31 Signe31 Pli31; do (ici $m) || exit 1; done
# 2. near a triple collision, a detour is always cheaper: six detours, checked with whole numbers, for all the angles
for m in Cert31 Data31 Lagr31 Angle31 Equi31 Ech31 Choc31 Forme31 Lagc31 Chem31 Descente31 Desc31 Comp31; do (ici $m) || exit 1; done
# 3. the cheapest path of a class exists, is a motion, and stays away from a triple collision
for m in Euler31 Limite31 Suivi31 Minim31 Mini31 Niveau31; do (ici $m) || exit 1; done
# 4. without the extra force: near-collisions of two stars, one after the other, inside a class
for m in Cordes31 Bornes31 Creux31 Rebond31 Trajet31 Passage31 Permut31 Permab31 Etapes31 Milieu31; do (ici $m) || exit 1; done
# 5. it starts and ends with the right velocities, in a class which is always free; then the statement
for m in Suite31 Evene31 Debut31 Coeur31 Classe31 Generic31 Strict31 AnyPair Final31; do (ici $m) || exit 1; done
echo 'Require Import Final31. Print Assumptions any_pair. Print Assumptions identical_stars.' > Axioms31.v
echo "Axioms:"; coqc -R $XX "" -R $V "" -R $T "" -R $S "" -R . "" Axioms31.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | sort -u; rm -f Axioms31.* .Axioms31.aux; echo "ALL ACCEPTED"
