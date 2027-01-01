#!/bin/bash
# lance.sh I N : la part I sur N des cellules, quatre processus
set -e; I=$1; N=$2; g++ -O3 -march=native -frounding-math -DDEG=3 -DKT=16 cr18.cpp -o cr18; mkdir -p sortie; P=$(nproc); for p in $(seq 0 $((P-1))); do awk -v i=$I -v n=$N -v p=$p -v q=$P 'NR%n==i && int(NR/n)%q==p' ${3:-cellules.txt} > l_$p.txt; (timeout 20500 ./cr18 n=20000 t=3000 < l_$p.txt > sortie/s_${I}_$p.txt 2> sortie/e_${I}_$p.txt || echo "fin $?" >> sortie/s_${I}_$p.txt) & done; wait; grep -h CELLULE sortie/s_${I}_*.txt | wc -l
