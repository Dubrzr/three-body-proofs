#!/bin/bash
# bash share.sh N INDEX NUMBER : the parts INDEX, INDEX+NUMBER, ... of the search for N points
cd "$(dirname "$0")"; n=$1; i=$2; m=$3; mkdir -p done
ls parts$n/Part${n}_*.v | sort -t_ -k2 -n | awk -v i=$i -v m=$m '(NR-1)%m==i' > mine.txt; wc -l < mine.txt; cp $(cat mine.txt) .
one(){ b=$(basename $1 .v); s=$(date +%s); if coqc -w none $b.v > $b.log 2>&1; then echo "$b ok $(( $(date +%s)-s ))"; mv $b.vo done/; else echo "$b FAILED $(( $(date +%s)-s ))"; mv $b.log done/; fi; }
export -f one; xargs -P 4 -n 1 bash -c 'one $0' < mine.txt | tee done/times_${n}_$i.txt
! grep -q FAILED done/times_${n}_$i.txt
