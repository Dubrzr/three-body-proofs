#!/bin/bash
# Compiles the whole proof, then prints the axioms used by the three theorems of DifferentMasses.v.
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
# One file at a time: bash verify.sh        On several cores (needs make): bash verify.sh -j 4
# The files of result X which have nothing to do with the masses are used here too: they are compiled first, in their own folder.
cd "$(dirname "$0")" || exit 1
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
X=../../10-every-family/coq
G="Suite Flot Arc Enum Mecanique Moteur Psi Donnees Elim Grand Reel Sous Forme2 Etats2 Limite2 Continu2 Mouvement2 Croissance2 Perm2 Taille2 Borne2 Bornee2 Loin2 Globale2 Final2 Num Reduit10 Suites2"
if [ "$1" = "-j" ]; then
  command -v make >/dev/null || { echo "make was not found: install it, or run this script without -j."; exit 1; }
  ( cd $X && coq_makefile -f _CoqProject -o CoqMakefile && make -f CoqMakefile -j "${2:-2}" $(for m in $G; do echo $m.vo; done) ) || { echo "NOT ACCEPTED: see the message above"; exit 1; }
  coq_makefile -f _CoqProject -o CoqMakefile && make -f CoqMakefile -j "${2:-2}" || { echo "NOT ACCEPTED: see the message above"; exit 1; }
else
  for m in $G; do [ -f $X/$m.vo ] || ( cd $X && coqc -R . "" "$m.v" > "$m.log" 2>&1 ) || { echo "$m NOT ACCEPTED"; tail -5 "$X/$m.log"; exit 1; }; done; echo "the $(echo $G | wc -w) general files of result X: accepted"
  for m in $(cat order.txt); do
    t=$(date +%s); coqc -R $X "" -R . "" "$m.v" > "$m.log" 2>&1 || { echo "$m NOT ACCEPTED"; tail -5 "$m.log"; exit 1; }
    echo "$m accepted, $(( $(date +%s)-t )) s"
  done
fi
rm -f DifferentMasses.vo; coqc -R $X "" -R . "" DifferentMasses.v > DifferentMasses.log 2>&1 || { echo "NOT ACCEPTED: DifferentMasses"; exit 1; }
sed -n '/^Axioms/,$p' DifferentMasses.log | grep -iv "^ \|int63"; echo "ALL ACCEPTED"
