#!/bin/bash
# bash cut.sh N : writes the parts of the search for N points
cd "$(dirname "$0")"; n=$1; C=$(cat size$n)
xz -dc plan$n.txt.xz | python3 gen.py Part$n $n 400 $C 0.7 parts$n
