#!/bin/bash
# sizes of the parts of a search : bash lance.sh INDEX NUMBER
set -e
I=$1; N=$2; g++ -O3 -ffp-contract=off -march=native -o s s.cpp; mkdir -p sortie
./s 4 count - | grep -q "etapes 1539 echecs 0"; ./s 5 count - | grep -q "etapes 43659 echecs 0"
python3 - $I $N > liste.txt <<'PY'
import random,sys
i,n=int(sys.argv[1]),int(sys.argv[2]); d=13
l=[format(k,'0%db'%d) for k in range(1<<d)]; random.Random(7).shuffle(l)
for p in l[i::n]: print(p)
PY
export I; xargs -P 4 -n 1 sh -c './s 7 plan2 $0 20000 > sortie/$0.part && mv sortie/$0.part sortie/$0.txt' < liste.txt || true
ls sortie | grep -c part || true
cat sortie/*.txt | grep TOTAL | awk '{s+=$3; f+=$5; if($3>m)m=$3} END {print NR" done", s" steps", f" failures", m" largest"}' | tee sortie/resume_$I
cat sortie/*.txt > sortie/plan_$I; rm -f sortie/*.txt
