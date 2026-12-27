#!/bin/bash
# Compiles the three theorems of « a visitor that leaves no trace » and prints their axioms.  Usage: bash verify.sh     (about 5 minutes; one core is enough)
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
XX=../../20-any-past-any-future/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $XX/Flot.v ] || { echo "The folder of result XX is needed next to this one: some of its general tools are used here."; exit 1; }
one() { coqc "${@:2}" "$1.v" > "$1.log" 2>&1 && echo "$1 accepted" || { echo "$1 NOT ACCEPTED"; tail -5 "$1.log"; exit 1; }; }
# twelve general tools of result XX (exact computation, existence and continuity of motions), compiled only if they are not there yet
for m in Num Gen1 Gen2 Gen3 Gen4 Gen5 Local Flot Outils Topo1 ModCode ModRing; do [ -f $XX/$m.vo ] || (cd $XX && one $m) || exit 1; done
# CertA and CertB are the only long computations: the 236 steps which show that a heavy visitor is always stopped, about 2 minutes in all
for m in ProgV Vis Appr Deux Speciale Limite23 Famille Contin Depuis Faible Seuil Retour ProgC Pol3 Pol3P Pol3Q Pas3 Pas3P Cert3 CertA CertB Capture Symetrie Fin23 Visitor Newton23 NoTrace Premier Once; do one $m -R $XX "" -R . ""; done
echo 'Require Import NoTrace Once. Print Assumptions two_passages_are_enough. Print Assumptions one_passage_is_never_enough. Print Assumptions first_passage.' > Axioms23.v
echo "Axioms:"; coqc -R $XX "" -R . "" Axioms23.v 2>/dev/null | grep -E '^[A-Za-z0-9_.]+( :|$)' | sed 's/ :.*//' | grep -v Int63 | grep -v Uint63 | sort -u; rm -f Axioms23.* .Axioms23.aux
echo "(and the 63-bit integers of Coq, with their specifications)"; echo "ALL ACCEPTED"
