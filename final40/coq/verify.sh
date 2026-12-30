#!/bin/bash
# Compiles the proof of result XL, then prints the axioms used by its theorem (BigBang.v).
# Compile result X first: bash ../../10-every-family/coq/verify.sh -j 4. Two files of result XII are also used: this script compiles them if needed.
# Needs Coq 8.18 with Coquelicot and Bignums. On Ubuntu 24.04: sudo apt install make coq libcoq-coquelicot libcoq-bignums
# One file at a time: bash verify.sh        On several cores (needs make): bash verify.sh -j 4
cd "$(dirname "$0")" || exit 1
X=../../10-every-family/coq; Y=../../12-from-rest-to-rest/coq
command -v coqc >/dev/null || { echo "coqc was not found: install Coq first (see the top of this script)."; exit 1; }
[ -f $X/AllFamilies.vo ] || { echo "Compile result X first: bash $X/verify.sh -j 4"; exit 1; }
for m in Frein13 Mots13; do [ -f $Y/$m.vo ] || (cd $Y && coqc -R ../../10-every-family/coq "" -R . "" $m.v) || { echo "$m NOT ACCEPTED"; exit 1; }; done
if [ "$1" = "-j" ]; then
  command -v make >/dev/null || { echo "make was not found: install it, or run this script without -j."; exit 1; }
  coq_makefile -f _CoqProject -o CoqMakefile && make -f CoqMakefile -j "${2:-2}" || { echo "NOT ACCEPTED: see the message above"; exit 1; }
  rm -f BigBang.vo; coqc -R $X "" -R $Y "" -R . "" BigBang.v || { echo "NOT ACCEPTED: BigBang"; exit 1; }
  echo "ALL ACCEPTED"; exit 0
fi
t0=$(date +%s)
for m in $(cat order.txt); do
  t=$(date +%s); coqc -R $X "" -R $Y "" -R . "" "$m.v" > "$m.log" 2>&1 || { echo "$m NOT ACCEPTED"; tail -5 "$m.log"; exit 1; }
  echo "$m accepted, $(( $(date +%s)-t )) s"
done
sed -n '/^Axioms/,$p' BigBang.log; echo "ALL ACCEPTED in $(( $(date +%s)-t0 )) s"
