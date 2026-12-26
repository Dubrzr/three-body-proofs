#!/bin/bash
# Compiles the proof « any past, any future » and prints its axioms.  Usage: bash verify.sh     (about 10 minutes; one core is enough)
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
one() { coqc "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; exit 1; }; }
# CertOK is the only long computation: the 138 steps of the passage, about 5 minutes
for m in Fates Num Gen1 Gen2 Gen3 Gen4 Gen5 Outils Local Prog6 ProgP Flot Topo1 Phy Loin Orb ModCode ModRing ModRing2 PasCode2 ModPas ModSol CertC CertOK Lift Depart Passage Fen Chemin Chemin2 Chemin3 Limite2 Orbite Absence Suites Seize Asym Horloge Final20 AnyPastAnyFuture; do one $m; done
echo 'Require Import AnyPastAnyFuture. Print Assumptions every_fate.' > Axioms20.v
echo "Axioms:"; coqc Axioms20.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | grep -v Int63 | grep -v Uint63 | sort -u; rm -f Axioms20.* .Axioms20.aux
echo "(and the 63-bit integers of Coq, with their specifications)"; echo "ALL ACCEPTED"
