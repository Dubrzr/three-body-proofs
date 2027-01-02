#!/bin/bash
# bash altered.sh DIR: altered versions of the files must be rejected by Coq. DIR is the folder where verify.sh has compiled the files.
W="${1:?folder}"; W="$(cd "$W" && pwd)"; n=0; bad=0
F="Statement Lips Area Room Sit Air Launch Window Final Past Uniform Newton"
# all the files from the altered one on are compiled again: one of them must be rejected
run(){ r=accepted; on=0; for f in $F; do [ "$f" = "$1" ] && on=1; [ $on = 1 ] || continue; timeout 600 coqc -w none "$f.v" > err.log 2>&1 || { r="rejected, in $f.v"; break; }; done; }
t(){ n=$((n+1)); A=$(mktemp -d); cp "$W"/*.v "$W"/*.vo "$A"; cd "$A" || exit 1
  python3 - "$1" "$2" "$3" <<'P' || { echo "altered version $n: text not found"; bad=1; return; }
import sys; f,a,b=sys.argv[1:]; s=open(f).read(); assert s.count(a)>=1; open(f,'w').write(s.replace(a,b,1))
P
  run "${1%.v}"; echo "altered version $n ($1: $2 -> $3): $r"; [ "$r" = accepted ] && bad=1; cd "$W" || exit 1; rm -rf "$A"; }
# first a control: the same procedure accepts the files which are not altered
A=$(mktemp -d); cp "$W"/*.v "$W"/*.vo "$A"; cd "$A" || exit 1; run Statement; [ "$r" = accepted ] && echo "control: the files which are not altered are accepted" || { echo "control: $r"; bad=1; }; cd "$W" || exit 1; rm -rf "$A"
# the statement
t Statement.v "forall e, 0 < e < 1 ->" "forall e, 0 <= e < 1 ->"
t Statement.v "m j*(q j c t-q i c t)/dist q i j t^3" "m j*(q i c t-q j c t)/dist q i j t^3"
t Statement.v "/dist q i j t^3" "/dist q i j t^2"
t Statement.v "match i with 2%nat => 0 | _ => /2 end" "match i with 2%nat => /2 | _ => /2 end"
t Statement.v "sqrt (1-e^2)*sin (U t)/2" "sqrt (1-e)*sin (U t)/2"
t Statement.v "(forall t0 U, open_set U -> connected_set U ->" "(forall t0 U, open_set U ->"
t Statement.v "(forall t0 U, open_set U -> connected_set U ->" "(forall t0 U, connected_set U ->"
t Statement.v "U (height q t0) (speed v t0) -> ~ escapes (height q)) ->" "U (height q t0) (speed v t0) -> ~ unbounded (height q) \\/ True) ->"
# the equation
t Sit.v "Definition fz u z := rho u*z*K u z^3." "Definition fz u z := rho u*z*K u z^2."
t Sit.v "Definition rho u := 1-e*cos u." "Definition rho u := 1-e*sin u."
# area
t Area.v "Definition shear (O : pset) : pset := fun x y => O x (y-g x)." "Definition shear (O : pset) : pset := fun x y => O x (2*(y-g x))."
t Area.v "cont O s -> s <= 4*X*Y." "cont O s -> s <= 3*X*Y."
# the star in the air, and the two launches
t Air.v "Definition lau (z w : R -> R) u := 0 < z u /\\ 0 < w u /\\ 2 < w u^2*z u." "Definition lau (z w : R -> R) u := 0 < z u /\\ 0 < w u /\\ 1 < w u^2*z u."
t Air.v "z1 a = z2 a -> 0 <= z1 a -> w1 a < w2 a -> (forall s, a < s <= b -> 0 < z1 s)" "z1 a = z2 a -> 0 <= z1 a -> w1 a <= w2 a -> (forall s, a < s <= b -> 0 < z1 s)"
t Launch.v "e/4*0.43 <= En z w PI" "e/4*0.53 <= En z w PI"
t Launch.v "En z w PI <= - (e/4*0.27)" "En z w PI <= - (e/4*0.37)"
t Launch.v "Theorem closing z w : mot z w -> z (-(PI/2)) = 0 -> w (-(PI/2)) = 2" "Theorem closing z w : mot z w -> z (-(PI/2)) = 0 -> w (-(PI/2)) = 3"
# the windows, and the past
t Window.v "let c := -(PI/2)+2*PI*IZR k in z c = 0 -> w c <> 0 -> (exists c', c' < c /\\ z c' = 0) ->" "let c := -(PI/2)+2*PI*IZR k in z c = 0 -> w c <> 0 ->"
t Window.v "z s = 0 -> w s <> 0.
Hypothesis before" "z s = 0 -> True.
Hypothesis before"
t Past.v "(forall z w, mot z w -> sq x1 y1 r (z b) (w b) -> forall u, b <= u -> ~ thrown z w u) -> False." "False."
[ $bad = 0 ] && echo "ALTERED VERSIONS: $n, all rejected" || { echo "PROBLEM"; exit 1; }
