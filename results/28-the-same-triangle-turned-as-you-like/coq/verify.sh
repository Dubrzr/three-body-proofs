#!/bin/bash
# Compiles the theorem « any angle » (the same triangle, turned as you like), and prints its axioms.  Usage: bash verify.sh
# The files of this folder take about eight minutes. The general tools of results XX, XXIII and XXVI are compiled first if they are not there yet: about six minutes more.
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
export XX=../../20-any-past-any-future/coq V=../../23-a-visitor-that-leaves-no-trace/coq T=../../26-any-triangle-in-almost-any-triangle-out/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $XX/Flot.v ] && [ -f $V/Vis.v ] && [ -f $T/Triangles.v ] || { echo "The folders of results XX, XXIII and XXVI are needed next to this one: some of their general tools are used here."; exit 1; }
one() { coqc "${@:2}" "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; exit 1; }; }
ici() { one "$1" -R $XX "" -R $V "" -R $T "" -R . ""; }
# general tools of results XX, XXIII and XXVI (exact computation, existence of motions, the words of the statement), compiled only if they are not there yet
for m in Num Gen1 Gen2 Gen3 Gen4 Gen5 Local Flot Outils Topo1; do [ -f $XX/$m.vo ] || (cd $XX && one $m) || exit 1; done
for m in ProgV Vis; do [ -f $V/$m.vo ] || (cd $V && one $m -R $XX "" -R . "") || exit 1; done
for m in Miranda Outil26 Kep Passage26 Demi Prog26 Flot26 Fam26 Cote Cote2 Milieu Croix Croix2 Exact Triangles Absolu FlotH; do [ -f $T/$m.vo ] || (cd $T && one $m -R $XX "" -R $V "" -R . "") || exit 1; done
# 1. the cheapest path, with a tiny extra force, exists and is a motion  2. it starts and ends with the right velocities  3. it stays away from a triple collision
for m in Mini30 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Prog30 Flot30 Conv30 Etat30 Limite30 Minim30 Rot30 Donnee30 Taille30 Triple30 Choix30 Pastriple30 Coer30 Debut30; do (ici $m) || exit 1; done
# 4. without the extra force: near-collisions of two stars, one after the other
for m in Voisin30 Clock30 Vol30 CasA30 ProgLc Lc30 Lcb30 Retour30 Paire30 Corde30 Bornes30 Creux30 Rebond30 Lips30 Rate30 Trajet30 Passage30 Permut30 Permab30 Etapes30; do (ici $m) || exit 1; done
# 5. for ever, in the past and in the future, then the statement
for m in Infini30 Toujours30 Milieu30 Pont30 Coeur30 Angle Final30; do (ici $m) || exit 1; done
echo 'Require Import Final30. Print Assumptions any_angle.' > Axioms30.v
echo "Axioms:"; coqc -R $XX "" -R $V "" -R $T "" -R . "" Axioms30.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | sort -u; rm -f Axioms30.* .Axioms30.aux; echo "ALL ACCEPTED"
