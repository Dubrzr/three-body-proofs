#!/bin/bash
# Compiles the Coq files of result XLVI, then checks that altered versions are rejected.
cd "$(dirname "$0")" || exit 1
W=$(mktemp -d); cp ./*.v "$W"; cd "$W" || exit 1
for f in Slopes Ineq Comp Growth Motion Hits; do coqc $f.v > $f.log 2>&1 || { echo "$f.v : ERROR"; head -c 2000 $f.log; exit 1; }; echo "$f.v : accepted"; done
grep -q "growth" Motion.log && echo "theorem growth : accepted"
if grep -E "^(admit|Admitted|Axiom|Parameter)" ./*.v; then echo "unproved statement"; exit 1; fi
n=0; bad=0
# test FILE 'old text' 'new text' [files to compile before, in the altered version]
t(){ n=$((n+1)); A=$(mktemp -d); cp "$W"/*.v "$W"/*.vo "$A"; cd "$A" || exit 1
  python3 - "$1" "$2" "$3" <<'P' || { echo "altered version $n : text not found"; bad=1; return; }
import sys; f,a,b=sys.argv[1:]; s=open(f).read(); assert s.count(a)>=1; open(f,'w').write(s.replace(a,b,1))
P
  r=accepted; for f in ${1%.v} $4; do timeout 600 coqc $f.v > /dev/null 2>&1 || { r=rejected; break; }; done
  echo "altered version $n ($1 : $2 -> $3) : $r"; [ $r = accepted ] && bad=1; cd "$W" || exit 1; }
t Slopes.v "(I.mul pr (cen y) u) in" "(I.mul pr (cen x) u) in"
t Ineq.v "36 ** (x2 * y)" "35 ** (x2 * y)" "Comp Growth"
t Comp.v "check 50 (seg 3 4 8)" "check 12 (seg 3 4 8)"
t Growth.v "36*x^2*y + 45*x*y^2 + 15*y^2*(3*Pj - P)" "36*x^2*y + 46*x*y^2 + 15*y^2*(3*Pj - P)"
t Growth.v "Definition cc e s x y p1 p2 := 2*e/s" "Definition cc e s x y p1 p2 := 3*e/s"
t Motion.v "-/r^2 + e/(r+r')^2" "-/r^2 - e/(r+r')^2"
t Motion.v "Hypothesis He : 0 < e <= 1/2." "Hypothesis He : 0 < e <= 3/5."
t Motion.v "2*s*(mu t - psi t*lam t)^2" "3*s*(mu t - psi t*lam t)^2"
t Motion.v "3*e/(100*s^4)*(lam t)^2 <= dL" "4*e/(100*s^4)*(lam t)^2 <= dL"
t Hits.v "-2*(12-e)" "-2*(11-e)"
[ $bad = 0 ] && echo "RESULT XLVI : verified, $n altered versions rejected" || { echo "PROBLEM"; exit 1; }
