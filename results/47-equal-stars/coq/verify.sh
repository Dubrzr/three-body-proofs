#!/bin/bash
# Compiles the Coq files of result XLVII (about a quarter of an hour), then checks that altered versions are rejected.
cd "$(dirname "$0")" || exit 1
W=$(mktemp -d); cp ./*.v "$W"; cd "$W" || exit 1
for f in Taylor Tri Sums Plane Waves Pairs Small Ten Nine Close Eight Main; do coqc $f.v > $f.log 2>&1 || { echo "$f.v : ERROR"; head -c 2000 $f.log; exit 1; }; echo "$f.v : accepted"; done
grep -A40 "Axioms:" Main.log | grep -E "^[A-Za-z].* :" | cut -d: -f1 | sort -u | tr '\n' ' '; echo
if grep -nE "^ *(admit|Admitted|Axiom|Parameter)" ./*.v; then echo "unproved statement"; exit 1; fi
n=0; bad=0
# t FILE 'old text' 'new text' : the altered file must be rejected
t(){ n=$((n+1)); A=$(mktemp -d); cp "$W"/*.v "$W"/*.vo "$A"; cd "$A" || exit 1
  python3 - "$1" "$2" "$3" <<'P' || { echo "altered version $n : text not found"; bad=1; return; }
import sys; f,a,b=sys.argv[1:]; s=open(f).read(); assert s.count(a)>=1; open(f,'w').write(s.replace(a,b,1))
P
  r=accepted; timeout 900 coqc "$1" > /dev/null 2>&1 || r=rejected
  echo "altered version $n ($1 : $2 -> $3) : $r"; [ $r = accepted ] && bad=1; cd "$W" || exit 1; }
t Taylor.v "I.inv pr (iz 4 [*] a)" "I.inv pr (iz 2 [*] a)"
t Tri.v "(/s*/s')*(1/2)" "(/s*/s')*(1/3)"
t Sums.v "= (INR n - 2) * s2 n f." "= (INR n - 1) * s2 n f."
t Plane.v "trS2 : R := 5*s2" "trS2 : R := 4*s2"
t Plane.v "+ 9/2*(sm n" "+ 7/2*(sm n"
t Waves.v "- cos x*(1/2)*(d*d)" "- cos x*(1/3)*(d*d)"
t Small.v "233 100 3365 1000" "233 100 3465 1000"
t Ten.v "Hypothesis Hn : (10 <= n)%nat." "Hypothesis Hn : (9 <= n)%nat."
t Nine.v "(-1000);508],Po [179" "(-1000);608],Po [179"
t Nine.v "c9_tau := (720362329" "c9_tau := (740362329"
t Main.v "(8 <= n)%nat ->" "(7 <= n)%nat ->"
[ $bad = 0 ] && echo "RESULT XLVII : verified, $n altered versions rejected" || { echo "PROBLEM"; exit 1; }
