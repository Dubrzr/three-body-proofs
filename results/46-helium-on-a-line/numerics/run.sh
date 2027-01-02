#!/bin/bash
# Result XLVI : compiles and runs the programs. Needs g++ ; python3 with numpy and Pillow for the figure only (bash run.sh figure).
cd "$(dirname "$0")" || exit 1
B=$(mktemp -d)
g++ -O2 -frounding-math -o "$B/inequality" inequality.cpp && "$B/inequality" 0 0.5 0.03 || exit 1
g++ -O3 -std=c++17 -o "$B/orbits" orbits.cpp && echo "periodic motions, Z = 2" && "$B/orbits" 0.5 5
g++ -O3 -std=c++17 -o "$B/tests" tests.cpp && "$B/tests" 1
if [ "$1" = figure ]; then g++ -O3 -ffast-math -std=c++17 -o "$B/figure" figure.cpp && "$B/figure" "$B/f.bin" && python3 figure.py "$B/f.bin" ../paper/figure.png; fi
