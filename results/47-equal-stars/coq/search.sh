#!/bin/bash
# bash search.sh N DIR [I M] : the search for N = 6 or 7 bodies, done by Coq in the folder DIR, where compile.sh has been run.
# The work is cut in parts (search/planN.txt, made by numerics/search.cpp) ; I M : only the parts I, I+M, I+2M, ... , to share the work between M computers.
# One processor needs about six hours for N = 6, and about three hundred hours for N = 7. That the parts cover everything is checked by Coq in end.sh.
H="$(cd "$(dirname "$0")" && pwd)"; n=${1:?6 or 7}; W="${2:?folder}"; i=${3:-0}; m=${4:-1}; cd "$W" || exit 1
bash "$H/parts.sh" $n parts$n || exit 1
ls parts$n/Part${n}_*.v | sort -t_ -k2 -n | awk -v i=$i -v m=$m '(NR-1)%m==i' > mine$n.txt; cp $(cat mine$n.txt) .
one(){ b=$(basename $1 .v); [ -f $b.vo ] && return; s=$(date +%s); coqc -w none $b.v > $b.log 2>&1 && echo "$b : ok, $(( $(date +%s)-s )) s" || echo "$b : FAILED, $(( $(date +%s)-s )) s"; }
export -f one; xargs -P "$(nproc)" -n 1 bash -c 'one $0' < mine$n.txt | tee times${n}_$i.txt
if grep -q FAILED times${n}_$i.txt; then echo "PROBLEM"; exit 1; fi; echo "SEARCH $n : $(wc -l < mine$n.txt) parts done"
