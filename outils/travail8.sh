#!/bin/bash
# travail8.sh NN : le tube de sortie du bloc (quatre variables), cases de taches8/NN.json
N=$1; mkdir -p sortie; . outils/env.sh; ulimit -s unlimited
for f in Regles Blocg Concl6 Casg Sortes; do $COQN -R lib "" -R fifo/coq "" fifo/coq/$f.v > sortie/$f.log 2>&1 || { tail -5 sortie/$f.log; exit 1; }; done
(cd fifo/gen && g++ -DNV=4 -O2 -march=native -std=c++17 -w -o tub tube2.cpp -lflint -lmpfr -lgmp) || exit 1
python3 outils/tube8.py $N
exit 0
