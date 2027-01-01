#!/bin/bash
# The short checks of part II. bash short_checks.sh [cover] [programs]   (without argument: both, about one minute)
#   cover     do the certified rectangles of the folder "results" cover all the masses? (python3, exact fractions)
#   programs  the walls, the small inequalities and the level (Lemmas 4, 6, 7 and 9), computed again (g++, a processor with AVX2)
# The long programs (encounter, start, tiny, heavy) are not run here: see README.md.
cd "$(dirname "$0")" || exit 1
what="${*:-cover programs}"
yes() { echo "$2"; grep -q "$1" <<< "$2" || { echo "FAILURE"; exit 1; }; }
if [[ $what == *cover* ]]; then
  yes "ALL COVERED" "$(python3 results/cover.py results/tiny.txt.xz)"
  yes "ALL COVERED" "$(python3 results/cover.py results/start.txt.xz 1/8192 3/64)"
  yes "ALL COVERED" "$(python3 results/cover.py results/heavy.txt.xz 3/64 1)"
fi
if [[ $what == *programs* ]]; then
  B=$(mktemp -d); F="-O3 -march=native -frounding-math"
  for p in walls inequalities level; do g++ $F programs/$p.cpp -o "$B/$p" || exit 1; done
  a=$("$B/walls" .9 .07); echo "$a"; [[ $(grep -c "failures 0 " <<< "$a") == 4 ]] || { echo "FAILURE"; exit 1; }
  yes "EVERYTHING IS TRUE" "$("$B/inequalities")"
  yes "^failures 0 " "$("$B/level" | tail -1)"
fi
echo "ALL THE SHORT CHECKS ARE PASSED"
