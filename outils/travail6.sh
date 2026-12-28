#!/bin/bash
# travail6.sh NN : question 6, cases de taches6/NN.json
mkdir -p sortie; . outils/env.sh; ulimit -s unlimited
g++ -O2 -march=native -std=c++17 -w -o gen/gen2n gen/q6/gen2.cpp -lflint -lmpfr -lgmp && python3 outils/q6d.py $1
exit 0
