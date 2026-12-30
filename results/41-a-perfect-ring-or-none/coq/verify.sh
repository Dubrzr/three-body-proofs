#!/bin/bash
# Compiles the proof of result XLI and prints the axioms used by its two theorems (Statement41.v). Less than a minute.
# Needs Coq 8.18 with Coquelicot. On Ubuntu 24.04: sudo apt install coq libcoq-coquelicot
cd "$(dirname "$0")" || exit 1
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
for m in $(cat order.txt); do coqc -R . "" "$m.v" > "$m.log" 2>&1 || { echo "$m NOT ACCEPTED"; tail -5 "$m.log"; exit 1; }; echo "$m accepted"; done
sed -n '/^Axioms/,$p' Statement41.log; echo "ALL ACCEPTED"
