#!/bin/bash
# travail7.sh NN : « premiere entree, premiere sortie » ; NN < 90 : cases de depart de taches7/NN.json ; NN >= 90 : un quart des fichiers du tube
N=$1; mkdir -p sortie; . outils/env.sh; ulimit -s unlimited
for f in Regles Blocg Concl6 Casg Sortes; do $COQN -R lib "" -R fifo/coq "" fifo/coq/$f.v > sortie/$f.log 2>&1 || { tail -5 sortie/$f.log; exit 1; }; done
if [ $((10#$N)) -ge 90 ]; then
  python3 -c "import json;L=json.load(open('fifo/tub/liste.json'));print('\n'.join(L[$((10#$N-90))::4]))" | xargs -P 4 -I{} bash -c 't=$(date +%s); $COQN -R lib "" -R fifo/coq "" fifo/tub/{}.v > sortie/{}.log 2>&1; c=$?; echo "{\"tube\": \"{}\", \"code\": $c, \"coq\": $(( $(date +%s)-t ))}"; [ $c = 0 ] || tail -c 400 sortie/{}.log'
  exit 0
fi
(cd fifo/gen && g++ -O2 -march=native -std=c++17 -w -o gen gen2.cpp -lflint -lmpfr -lgmp && g++ -O2 -march=native -std=c++17 -w -o mots5 mots5.cpp) || exit 1
python3 outils/${OUTIL:-fifo.py} $N
exit 0
