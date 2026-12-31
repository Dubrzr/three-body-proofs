#!/bin/bash
# lance.sh I N : la part I sur N des cellules, quatre processus
set -e; I=$1; N=$2; g++ -O3 -march=native -frounding-math -DDEG=5 -DKT=16 pet.cpp -o pet; mkdir -p sortie; P=$(nproc); for p in $(seq 0 $((P-1))); do awk -v i=$I -v n=$N -v p=$p -v q=$P 'NR%n==i && int(NR/n)%q==p' ${3:-cellules.txt} > l_$p.txt; (timeout 20500 ./pet n=16 h=4 < l_$p.txt > sortie/s_${I}_$p.txt 2> sortie/e_${I}_$p.txt || echo "fin $?" >> sortie/s_${I}_$p.txt) & done; wait; grep -h CELLULE sortie/s_${I}_*.txt | wc -l
