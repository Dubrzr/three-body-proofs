#!/bin/bash
# bash altered.sh DIR : altered versions of the files must be rejected by Coq. DIR is the folder where compile.sh has been run.
W="${1:?folder}"; W="$(cd "$W" && pwd)"; n=0; bad=0
# t FILE 'old text' 'new text' [next files] : the altered file must be rejected, either the file itself or one of the next files, which use it
t(){ n=$((n+1)); A=$(mktemp -d); cp "$W"/*.v "$W"/*.vo "$A"; cd "$A" || exit 1
  python3 - "$1" "$2" "$3" <<'P' || { echo "altered version $n : text not found"; bad=1; return; }
import sys; f,a,b=sys.argv[1:]; s=open(f).read(); assert s.count(a)>=1; open(f,'w').write(s.replace(a,b,1))
P
  r=accepted; for f in ${1%.v} $4; do timeout 600 coqc "$f.v" > err.log 2>&1 || { r="rejected, in $f.v"; break; }; done
  echo "altered version $n ($1 : $2 -> $3) : $r"; [ "$r" = accepted ] && bad=1; cd "$W" || exit 1; rm -rf "$A"; }
# first a control : the same procedure accepts the files which are not altered
c(){ A=$(mktemp -d); cp "$W"/*.v "$W"/*.vo "$A"; cd "$A" || exit 1; for f in $1; do timeout 600 coqc "$f.v" > err.log 2>&1 || { echo "control $f.v : REJECTED"; head -5 err.log; bad=1; break; }; done; cd "$W" || exit 1; rm -rf "$A"; }
T="Atom One Clock Regular Build Scale Bound Final Flights Final2"
c "Statement $T"; c "Ineq2 Bar Bar2"; c "Curve Order Exist Strip Limit Uniq"; c "Growth"; c "Omega Matrix Chain"
[ $bad = 0 ] && echo "control : the files which are not altered are accepted"
# the statement
t Statement.v "forall Z E : R, 2 <= Z -> E < 0 ->" "forall Z E : R, 1 <= Z -> E < 0 ->" "$T"
t Statement.v "forall Z E : R, 2 <= Z -> E < 0 ->" "forall Z E : R, 2 <= Z -> E <= 0 ->" "$T"
t Statement.v "- A/R1 t - A/R2 t + B/(R1 t+R2 t) = E" "- A/R1 t - A/R2 t - B/(R1 t+R2 t) = E" "$T"
t Statement.v "(- (A/R1 t^2) + B/(R1 t+R2 t)^2)) /\\" "(- (A/R1 t^2) - B/(R1 t+R2 t)^2)) /\\" "$T"
t Statement.v "(exists k, (n <= k)%Z /\\ c k = b) /\\ (exists k, (k <= n)%Z /\\ c k = b)." "(exists k, (n <= k)%Z /\\ c k = b)." "$T"
t Statement.v "(1+1/(10*Z))^(changes l) <= L^2" "(1+1/(5*Z))^(changes l) <= L^2" "$T"
t Statement.v "((Z-3/10)*a + fst x^2*snd x*b)*b" "((Z-4/10)*a + fst x^2*snd x*b)*b" "$T"
# the equations and the increasing quantity
t Ineq.v "36 ** (x2 * y)" "35 ** (x2 * y)" "Comp Growth"
t Comp.v "check 50 (seg 3 4 8)" "check 12 (seg 3 4 8)"
t Growth.v "36*x^2*y + 45*x*y^2 + 15*y^2*(3*Pj - P)" "36*x^2*y + 46*x*y^2 + 15*y^2*(3*Pj - P)"
t Motion.v "3*e/(100*s^4)*(lam t)^2 <= dL" "4*e/(100*s^4)*(lam t)^2 <= dL"
t Omega.v "(dc1 z q*r 2%nat - dc1 z r*q 2%nat) + (dc2 z q*r 3%nat" "(dc1 z q*r 2%nat - dc1 z r*q 2%nat) - (dc2 z q*r 3%nat"
# the two barriers
t Ineq2.v "763/1000*s^2 - 374/1000*s^4" "563/1000*s^2 - 374/1000*s^4" "Bar Bar2"
t Bar.v "0 < snd x /\\ -(33/100)*e <= e2 x" "0 < snd x /\\ -(50/100)*e <= e2 x"
t Bar2.v "snd x <= 0 /\\ -(701/1000)*e + 7/10*e*fst x^2 <= e1 x" "snd x <= 0 /\\ -(801/1000)*e + 7/10*e*fst x^2 <= e1 x"
# order, existence, uniqueness
t Curve.v "Definition turn (s o : bool) := if s then o else negb o." "Definition turn (s o : bool) := o." "Order Exist"
t Limit.v "e1 x <= -(701/1000)*e + 7/10*e*fst x^2." "e1 x <= -(701/1000)*e + 6/10*e*fst x^2."
t Uniq.v "(if f k then 1 else 1+e/10)" "(if f k then 1+e/10 else 1+e/10)"
[ $bad = 0 ] && echo "ALTERED VERSIONS : $n, all rejected" || { echo "PROBLEM"; exit 1; }
