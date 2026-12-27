#!/bin/bash
# Compiles the theorems « from any triangle to almost any triangle », « from an equilateral triangle to a straight line » and « two encounters », and prints their axioms.  Usage: bash verify.sh
# About half an hour of computation in all.
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
export XX=../../20-any-past-any-future/coq V=../../23-a-visitor-that-leaves-no-trace/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $XX/Flot.v ] && [ -f $V/Vis.v ] || { echo "The folders of results XX and XXIII are needed next to this one: some of their general tools are used here."; exit 1; }
one() { coqc "${@:2}" "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; exit 1; }; }
ici() { one "$1" -R $XX "" -R $V "" -R . ""; }
# general tools of result XX (exact computation, existence and continuity of motions) and one of result XXIII, compiled only if they are not there yet
for m in Num Gen1 Gen2 Gen3 Gen4 Gen5 Local Flot Outils Topo1; do [ -f $XX/$m.vo ] || (cd $XX && one $m) || exit 1; done
for m in ProgV Vis; do [ -f $V/$m.vo ] || (cd $V && one $m -R $XX "" -R . "") || exit 1; done
# two encounters, then the straight line and the comparable masses
for m in Miranda Outil26 Kep Passage26 Demi Prog26 Flot26 Fam26 Cote Cote2 Milieu Croix Croix2 Exact Echelle Carrefour Triangles Absolu Deux26 Paire Couvre Dense Ouvert Fin26; do (ici $m) || exit 1; done
# as many encounters as needed, for any three masses
for m in FlotH Passage27 Demi27 Leg27 Vol27 Lip27 Reg27 Noeud27 Fut27 Outil27 Rebond27 Pas27 Pas27b Base27 Base27b Joint27 Joint27b Viser27 Suite27 Chaine27 Vise27 Chemin27 Chemin27b Chemin27c Angles27 Toutes27 Masses27 Final27; do (ici $m) || exit 1; done
echo 'Require Import Final27 Fin26 Deux26. Print Assumptions any_triangle. Print Assumptions equilateral_to_line. Print Assumptions two_encounters.' > Axioms26.v
echo "Axioms:"; coqc -R $XX "" -R $V "" -R . "" Axioms26.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | sort -u; rm -f Axioms26.* .Axioms26.aux; echo "ALL ACCEPTED"
