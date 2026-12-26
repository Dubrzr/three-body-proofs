#!/bin/bash
# Compiles the proof that there is exactly one figure eight, and prints its axioms.  Usage: bash verify.sh     (about 20 minutes on two cores)
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
one() { coqc "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; exit 255; }; }
export -f one
for m in Statement9 Gen1 Gen2 Gen5 Prog Champ Flot Ech Num Gen3 Gen4 Poly Poly2 Pas Loc Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe Depart Locok1 Ham Locok2 Locok3 Bloc1 Bloc2 Bloc3 Bloc4 Lien2 Trois Lien4 Aire Mono Ricc Croit Nouv Libre ProgH Huit1 Huit2 Huit3 Huit5 Huit6 Huit7 Huit8 Huit4 Huit9 Huit10 Huit11 Huit12 Huit13 Huit14 Huit15 Huit16 Huit17 Huit18 Net Huit19 Huit20 Huit22 Huit23 Centre Huit24 Boites; do one $m || exit 1; done
# the 729 rectangles of starting points, in 32 packets: this is the long part, shared between the cores
seq -f 'Cel%02g' 1 32 | xargs -P "$(nproc)" -I{} bash -c 'one {}' || exit 1
for m in Arbre8 Huit21 Huit25 Huit26 Huit27 Huit28 Huit29 Huit30 TheFigureEight NeededConditions; do one $m || exit 1; done
echo 'Require Import TheFigureEight. Print Assumptions the_figure_eight_exists. Print Assumptions the_figure_eight_is_unique. Print Assumptions one_figure_eight_for_each_period. Print Assumptions an_arc_exists. Print Assumptions the_arc_is_unique.' > Axioms18.v
echo "Axioms:"; coqc Axioms18.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | grep -v Int63 | grep -v Uint63 | sort -u; rm -f Axioms18.* .Axioms18.aux
echo "(and the 63-bit integers of Coq, with their specifications)"; echo "ALL ACCEPTED"
