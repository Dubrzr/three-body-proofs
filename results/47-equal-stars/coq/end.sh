#!/bin/bash
# bash end.sh DIR : puts the parts of the two searches together, checks that they cover everything, and proves the final statement, in the folder DIR, where compile.sh and search.sh have been run.
H="$(cd "$(dirname "$0")" && pwd)"; W="${1:?folder}"; cd "$W" || exit 1; ulimit -s unlimited 2> /dev/null
for n in 6 7; do bash "$H/parts.sh" $n parts$n || exit 1; done; cp parts6/Six.v parts7/Seven.v .
for f in Six Seven Statement47; do coqc -w none $f.v > $f.log 2>&1 || { echo "$f.v : ERROR"; head -c 2000 $f.log; exit 1; }; echo "$f.v : ok"; done
echo "axioms :"; grep -hE "^[A-Za-z][A-Za-z0-9_.]*( :.*)?$" Statement47.log | grep -v "^Axioms" | cut -d: -f1 | sort -u | tr '\n' ' '; echo
echo "RESULT XLVII : verified"
