#!/bin/bash
# bash together.sh N : puts the parts together
cd "$(dirname "$0")"; n=$1; f=$(basename $(ls parts$n/[A-Z]*.v | grep -v Part) .v); cp parts$n/$f.v .; echo "Print Assumptions $(echo $f | tr A-Z a-z)." >> $f.v
echo "parts: $(ls parts$n/Part*.v | wc -l), done: $(ls Part${n}_*.vo | wc -l)"
ulimit -s unlimited; time coqc -w none $f.v && echo "TOGETHER $n ok"
