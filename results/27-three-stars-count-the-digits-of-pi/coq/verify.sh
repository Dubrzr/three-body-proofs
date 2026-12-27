#!/bin/bash
# Compiles the theorems « half a turn », « never more », « always reached » and « the digits of pi », and prints their axioms.  Usage: bash verify.sh
# The new files take about three minutes. The tools of result XXVI are compiled first if they are not there yet: about half an hour.
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
export XX=../../20-any-past-any-future/coq V=../../23-a-visitor-that-leaves-no-trace/coq G=../../24-a-group-must-breathe/coq T=../../26-any-triangle-in-almost-any-triangle-out/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $XX/Flot.v ] && [ -f $V/Vis.v ] && [ -f $G/Bodies.v ] && [ -f $T/Chaine27.v ] || { echo "The folders of results XX, XXIII, XXIV and XXVI are needed next to this one: some of their general tools are used here."; exit 1; }
one() { coqc "${@:2}" "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; exit 1; }; }
ici() { one "$1" -R $XX "" -R $V "" -R $G "" -R $T "" -R . ""; }
# any number of bodies: Lagrange's identity (result XXIV), then half a turn, and never more
for m in Bend Bodies Settle Crossing; do [ -f $G/$m.vo ] || (cd $G && one $m -R . "") || exit 1; done
# general tools of results XX and XXIII, and the ping-pong of result XXVI, compiled only if they are not there yet
for m in Num Gen1 Gen2 Gen3 Gen4 Gen5 Local Flot Outils Topo1; do [ -f $XX/$m.vo ] || (cd $XX && one $m) || exit 1; done
for m in ProgV Vis; do [ -f $V/$m.vo ] || (cd $V && one $m -R $XX "" -R . "") || exit 1; done
for m in Miranda Outil26 Kep Passage26 Demi Prog26 Flot26 Fam26 Cote Cote2 Milieu Croix Croix2 Exact Echelle Carrefour Triangles Absolu Deux26 Paire Couvre Dense Ouvert Fin26 FlotH Passage27 Demi27 Leg27 Vol27 Lip27 Reg27 Noeud27 Fut27 Outil27 Rebond27 Pas27 Pas27b Base27 Base27b Joint27 Joint27b Viser27 Suite27 Chaine27 Vise27 Chemin27 Chemin27b Chemin27c Angles27 Toutes27 Masses27; do
 [ -f $T/$m.vo ] || (cd $T && one $m -R $XX "" -R $V "" -R . "") || exit 1; done
for m in Meeting HalfTurn NeverMore Approche28 Visite28 Trans28 Pas28 Chaine28 Viser28 Chemin28 Joint28 Reached PiIrrational Digits; do (ici $m) || exit 1; done
echo 'Require Import HalfTurn NeverMore Reached Digits. Print Assumptions half_turn. Print Assumptions sharp. Print Assumptions never_more. Print Assumptions reached. Print Assumptions digits_of_pi. Print Assumptions first_digits.' > Axioms28.v
echo "Axioms:"; coqc -R $XX "" -R $V "" -R $G "" -R $T "" -R . "" Axioms28.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | sort -u; rm -f Axioms28.* .Axioms28.aux; echo "ALL ACCEPTED"
