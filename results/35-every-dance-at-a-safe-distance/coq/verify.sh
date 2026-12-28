#!/bin/bash
# Compiles the proof of result XXXV and prints the axioms used by its two theorems (SafeDistance.v).
# Compile result X first: bash ../../10-every-family/coq/verify.sh -j 4        Then this takes about one minute.
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
cd "$(dirname "$0")" || exit 1
X=../../10-every-family/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $X/AllFamilies.vo ] || { echo "Compile result X first: bash $X/verify.sh -j 4"; exit 1; }
for m in Blocs38 Palin38 Arret38 Proche38 Voisin38 Local38 Decale38 Chaines38 Eventail38 Continu38 Sur38 Famille38 SafeDistance; do coqc -R $X "" -R . "" "$m.v" > "$m.log" 2>&1 || { echo "$m NOT ACCEPTED"; tail -5 "$m.log"; exit 1; }; echo "$m accepted"; done
sed -n '/^Axioms/,$p' SafeDistance.log | grep -iv "^ \|int63" ; echo "ALL ACCEPTED"
