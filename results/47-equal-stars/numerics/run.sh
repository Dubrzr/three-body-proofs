#!/bin/bash
# Compiles and runs the proofs by interval arithmetic and the tests of result XLVII. "bash run.sh figure" also draws the figure.
cd "$(dirname "$0")" || exit 1
T=$(mktemp -d); O="-O2 -march=native -frounding-math"; bad=0
for p in one_length triangles small list; do g++ $O -o "$T/$p" $p.cpp || exit 1; done
echo "== one variable (Lemmas 2 and 3)"; "$T/one_length" || bad=1
echo "== triangles, n = 9"; "$T/triangles" nine.txt 6.54 9 || bad=1
echo "== triangles, n = 8, close pairs"; "$T/triangles" close.txt 5.9 13 || bad=1
echo "== triangles, n = 8"; "$T/triangles" eight.txt 5.9 13 || bad=1
echo "== n = 3, ..., 7"; "$T/small" || bad=1
if python3 -c "import numpy" 2>/dev/null; then echo "== tests, not used in the proof"; python3 tests.py; fi
if [ "$1" = figure ]; then "$T/list" 3 10 60000 > list.txt; python3 figure.py; fi
[ $bad = 0 ] && echo "RESULT XLVII, numerics : all proved" || { echo "PROBLEM"; exit 1; }
