#!/bin/bash
# travail.sh NN : fait les taches de taches/NN.txt, quatre a la fois, et s'arrete avant la limite de GitHub
N=$1; mkdir -p sortie; . outils/env.sh
g++ -O3 -std=c++17 -w -o gen/genm gen/carte/genm.cpp -lflint -lmpfr -lgmp
g++ -O2 -std=c++17 -w -o gen/gen2n gen/q6/gen2.cpp -lflint -lmpfr -lgmp
g++ -O3 -std=c++17 -w -o gen/sonde gen/carte/sonde.cpp -lflint -lmpfr -lgmp
cp taches/$N.txt /tmp/moi.txt; wc -l < /tmp/moi.txt
export FIN=$(( $(date +%s) + ${DUREE:-19200} ))
timeout ${DUREE_MAX:-20400} xargs -a /tmp/moi.txt -d '\n' -P 4 -I{} bash -c 'if [ $(date +%s) -lt $FIN ]; then {} ; else echo "{}" >> sortie/pas_faites.txt; fi'
echo "code $?"; ls sortie | wc -l; exit 0
