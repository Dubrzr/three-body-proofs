#!/bin/bash
# travail2.sh NN : comme travail.sh, pour taches2/ ; pile sans limite (les gros certificats en ont besoin)
N=$1; mkdir -p sortie; . outils/env.sh; ulimit -s unlimited
g++ -O2 -std=c++17 -w -o gen/gen2n gen/q6/gen2.cpp -lflint -lmpfr -lgmp
grep -q dir3 taches2/$N.txt && bash outils/kam3.sh
cp taches2/$N.txt /tmp/moi.txt; export FIN=$(( $(date +%s) + ${DUREE:-19200} ))
timeout ${DUREE_MAX:-20400} xargs -a /tmp/moi.txt -d '\n' -P 4 -I{} bash -c 'if [ $(date +%s) -lt $FIN ]; then {} ; else echo "{}" >> sortie/pas_faites.txt; fi'
echo "code $?"; [ -f sortie/pas_faites.txt ] && cat sortie/pas_faites.txt; exit 0
