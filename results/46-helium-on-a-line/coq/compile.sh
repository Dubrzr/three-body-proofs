#!/bin/bash
# bash compile.sh DIR : compiles in the folder DIR all the files of result XLVI. Five minutes, or two with four processors.
# Needed : Coq 8.18, Coquelicot, Interval.
H="$(cd "$(dirname "$0")" && pwd)"; W="${1:?folder}"; mkdir -p "$W"; cp "$H"/*.v "$W"/; cd "$W" || exit 1
if grep -nE "^ *(admit|Admitted|Axiom|Parameter|Conjecture)" ./*.v; then echo "unproved statement"; exit 1; fi
coq_makefile -Q . "" ./*.v -o Makefile.coq > /dev/null && make -f Makefile.coq -j "$(nproc)" > make.log 2>&1 || { grep -A12 Error make.log | head -40; exit 1; }
for f in *.v; do [ -f "${f%.v}.vo" ] || { echo "$f : not compiled"; exit 1; }; done; echo "COMPILED : $(ls ./*.v | wc -l) files"
