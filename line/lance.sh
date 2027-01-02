#!/bin/bash
# lance.sh I N [list] : builds the library CAPD, then runs the tasks number I modulo N, four at a time
set -e; I=$1; N=$2; [ -f limite.txt ] && export LIM=$(cat limite.txt)
git clone -q https://github.com/CAPDGroup/CAPD capd; cd capd; git checkout -q 99f53fd; mkdir build; cd build; cmake .. -DCAPD_BUILD_ALL=OFF -DCAPD_BUILD_EXAMPLES=OFF -DCAPD_BUILD_TESTS=OFF -DCAPD_INTERVAL_TYPE=FILIB -DCAPD_ENABLE_MULTIPRECISION=OFF -DCMAKE_BUILD_TYPE=Release > /dev/null; make -j4 > make.log 2>&1 || (tail -5 make.log; exit 1); cd ../..
FL=$(capd/build/bin/capd-config --cflags --libs | tr '\n' ' '); for p in H I F G; do g++ -O2 -std=c++17 $p.cpp -o $p $FL; done; mkdir -p sortie
awk -v i=$I -v n=$N 'NR%n==i' ${3:-taches.txt} > l.txt; wc -l l.txt
une(){ s=$(date +%s); r=$(timeout ${LIM:-14000} ./$1 2>&1 | tail -1) || true; echo "$1 | $(( $(date +%s)-s )) s | $r"; }
export -f une; timeout 20400 xargs -a l.txt -d '\n' -P 4 -I{} bash -c 'set -- "{}"; une "$1"' > sortie/s_$I.txt || echo "stopped" >> sortie/s_$I.txt
grep -c "| OK" sortie/s_$I.txt || true; grep -v "| OK" sortie/s_$I.txt | head -20
