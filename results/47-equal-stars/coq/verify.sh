#!/bin/bash
# Compiles the Coq files of result XLVII (about a quarter of an hour), then checks that altered versions are rejected.
# The statements are at the beginning and at the end of Statement47.v. Needed : Coq 8.18, Coquelicot, Interval, and Mathematical Components (algebra, real-closed, analysis, algebra-tactics).
cd "$(dirname "$0")" || exit 1
W=$(mktemp -d); cp ./*.v "$W"; cd "$W" || exit 1
for f in Taylor Tri Sums Plane Waves Pairs Small Ten Nine Close Eight Main Spectrum Modes Blocks Glue Reel Near Heavy Three Statement47; do coqc $f.v > $f.log 2>&1 || { echo "$f.v : ERROR"; head -c 2000 $f.log; exit 1; }; echo "$f.v : accepted"; done
grep -hE "^[A-Za-z][A-Za-z0-9_.]*( :.*)?$" Main.log Statement47.log | grep -v "^Axioms" | cut -d: -f1 | sort -u | tr '\n' ' '; echo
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
t Spectrum.v "\\tr (sq (sq B)) = \\tr (sq (sq A)) - \\tr (sq (sq T))" "\\tr (sq (sq B)) = \\tr (sq (sq A)) + \\tr (sq (sq T))"
t Modes.v "(block_mx 3%:R%:M 0 0 0)" "(block_mx 2%:R%:M 0 0 0)"
t Blocks.v "bxx (i j : nat) : R := w i j*(3*" "bxx (i j : nat) : R := w i j*(2*"
t Blocks.v "else - (h i*h j)*b i j." "else (h i*h j)*b i j."
t Near.v "/(4*INR n) <= Plane.r x y i j" "/(2*INR n) <= Plane.r x y i j"
t Three.v "-> 3/2 < /(a*a*a)" "-> 9/5 < /(a*a*a)"
t Heavy.v "243/100*/(t*t*t)*(t*t*F t - qq) <= A3" "245/100*/(t*t*t)*(t*t*F t - qq) <= A3"
t Heavy.v "7/8 - 7/32*/(v*v) <= W v" "9/10 - 7/32*/(v*v) <= W v"
t Statement47.v "(6*K)^3 <= INR n" "(5*K)^3 <= INR n"
t Statement47.v "(n = 3 \\/ 8 <= n)%nat -> Near.good n" "(n = 3 \\/ 7 <= n)%nat -> Near.good n"
t Statement47.v "sin (w*t)*X i + cos (w*t)*Y i." "sin (w*t)*X i - cos (w*t)*Y i."
[ $bad = 0 ] && echo "RESULT XLVII : verified, $n altered versions rejected" || { echo "PROBLEM"; exit 1; }
