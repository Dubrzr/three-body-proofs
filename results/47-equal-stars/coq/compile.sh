#!/bin/bash
# bash compile.sh DIR : compiles in the folder DIR all the files of result XLVII, except the searches for six and seven bodies and the final statement (search.sh, end.sh).
# About a quarter of an hour with four processors. Needed : Coq 8.18, Coquelicot, Interval, and Mathematical Components (algebra, real-closed, analysis, algebra-tactics).
H="$(cd "$(dirname "$0")" && pwd)"; W="${1:?folder}"; mkdir -p "$W"; cp "$H"/*.v "$W"/; cd "$W" || exit 1
L="Taylor Tri Sums Plane Waves Pairs Small Ten Nine Close Eight Main Spectrum Modes Blocks Glue Reel Near Heavy Three Lp Heur Cell Low Prog Sound Sym Cover Four Five Words Newton"
if grep -nE "^ *(admit|Admitted|Axiom|Parameter|Conjecture)" ./*.v; then echo "unproved statement"; exit 1; fi
coq_makefile -Q . "" $(for f in $L; do echo $f.v; done) -o Makefile.coq > /dev/null && make -f Makefile.coq -j "$(nproc)" > make.log 2>&1 || { grep -A12 Error make.log | head -40; exit 1; }
for f in $L; do [ -f $f.vo ] || { echo "$f.v : not compiled"; exit 1; }; done; echo "COMPILED : $(echo $L | wc -w) files"
