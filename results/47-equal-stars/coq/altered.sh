#!/bin/bash
# bash altered.sh DIR : altered versions of the files must be rejected by Coq. DIR is the folder where compile.sh has been run.
W="${1:?folder}"; W="$(cd "$W" && pwd)"; n=0; bad=0
# t FILE 'old text' 'new text' : the altered file must be rejected, either the file itself or one of the next files which use it
declare -A after=( [Prog.v]="Sound.v" [Low.v]="" [Sym.v]="" )
t(){ n=$((n+1)); A=$(mktemp -d); cp "$W"/*.v "$W"/*.vo "$A"; cd "$A" || exit 1
  python3 - "$1" "$2" "$3" <<'P' || { echo "altered version $n : text not found"; bad=1; return; }
import sys; f,a,b=sys.argv[1:]; s=open(f).read(); assert s.count(a)>=1; open(f,'w').write(s.replace(a,b,1))
P
  r=accepted; for f in $1 ${after[$1]}; do timeout 900 coqc "$f" > /dev/null 2>&1 || r=rejected; done
  echo "altered version $n ($1 : $2 -> $3) : $r"; [ $r = accepted ] && bad=1; cd "$W" || exit 1; rm -rf "$A"; }
# first a control : the same procedure accepts the files which are not altered
for f in Low.v Prog.v Modes.v Cover.v Newton.v; do A=$(mktemp -d); cp "$W"/*.v "$W"/*.vo "$A"; cd "$A" || exit 1; for g in $f ${after[$f]}; do timeout 900 coqc "$g" > /dev/null 2>&1 || { echo "control $g : REJECTED"; bad=1; }; done; cd "$W" || exit 1; rm -rf "$A"; done
[ $bad = 0 ] && echo "control : the files which are not altered are accepted"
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
t Newton.v "(6*K)^3 <= INR n" "(5*K)^3 <= INR n"
t Newton.v "(3 <= n)%nat -> Near.good n" "(2 <= n)%nat -> Near.good n"
t Modes.v "complex.Re p1' * complex.Re p1' + complex.Re p1' * complex.Re p1' < complex.Re p2'" "complex.Re p1' * complex.Re p1' < complex.Re p2' + complex.Re p2'"
t Low.v "(p*(o*o3 + u6))" "(p*(o*o3 + u3))"
t Prog.v "ipos (p2 - t*p1)" "ipos (p2 - p1)"
t Prog.v "(- (one (emu c)*P)" "(one (emu c)*P"
t Prog.v "I.lower_extent (r*inv k)" "I.lower_extent (r*inv k - u1)"
t Prog.v "ipos (sq (fst (body z i)) + sq (snd (body z i)) - r0)" "ipos (sq (fst (body z i)) + sq (snd (body z i)) + u1 - r0)"
t Sym.v "0 <= Y 1%nat + Y (Nat.pred n) ->" "0 <= Y 1%nat ->"
t Cover.v "then covers d (tails true l) else false" "then true else false"
t Four.v "search_target 4 200" "search_target 4 20"
t Four.v "target 4" "target 5"
[ $bad = 0 ] && echo "ALTERED VERSIONS : $n, all rejected" || { echo "PROBLEM"; exit 1; }
