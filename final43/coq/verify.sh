#!/bin/bash
# Compiles the algebra of result XLIII (both papers) and prints the axioms which are used. Less than a minute.
# It does not check the long integrations of part II: see ../numerics.
# Needs Coq 8.18 with Coquelicot. On Ubuntu 24.04: sudo apt install coq libcoq-coquelicot
cd "$(dirname "$0")" || exit 1
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
for m in $(cat order.txt); do coqc -R . "" "$m.v" > "$m.log" 2>&1 || { echo "$m NOT ACCEPTED"; tail -5 "$m.log"; exit 1; }; echo "$m accepted"; done
echo "axioms, all of them from the standard library of Coq:"; cat *.log | grep -o "^[A-Z][A-Za-z_]*\.[A-Za-z_]*" | sort -u
echo "ALL ACCEPTED"
