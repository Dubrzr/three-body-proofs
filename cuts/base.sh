#!/bin/bash
# compiles the files which every part needs
set -e
cd "$(dirname "$0")"; for f in Taylor Tri Sums Plane Lp Heur Cell Low Prog Sound Sym Cover; do coqc -w none $f.v; done; ls *.vo | wc -l
