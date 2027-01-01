#!/bin/bash
# builds the library CAPD, then tests random pairs of masses with the independent program
set -e; git clone -q --depth 1 https://github.com/CAPDGroup/CAPD capd; mkdir capd/build; cd capd/build; cmake .. -DCAPD_BUILD_ALL=OFF -DCAPD_ENABLE_MULTIPRECISION=OFF -DCMAKE_BUILD_TYPE=Release > /dev/null; make -j4 > make.log 2>&1 || (tail -5 make.log; exit 1); cd ../..
g++ controle.cpp -o controle $(capd/build/bin/capd-config --cflags --libs | tr '\n' ' '); mkdir -p sortie
for s in 101 102 103 104; do (timeout 17000 python3 hasard.py $s 400 > sortie/s_$s.txt 2>&1 || true) & done; wait; grep -h -c CONFIRME sortie/s_*.txt || true
