#!/bin/bash
# The abstract argument, which is also used for the two other problems: Oscillatory.v, then eight altered versions, which must be rejected.
set -e
cd "$(dirname "$0")"; d=$(mktemp -d); cp Oscillatory.v "$d"; cd "$d"
coqc Oscillatory.v > ok.txt; echo "Oscillatory.v: accepted"; grep -A12 "Axioms" ok.txt | head -14
n=0; rej=0
try() { n=$((n+1)); python3 - "$1" "$2" <<'P'
import sys
s=open('Oscillatory.v').read(); a,b=sys.argv[1:3]; assert s.count(a)>=1,a; open('Alt.v','w').write(s.replace(a,b,1))
P
if coqc Alt.v >/dev/null 2>&1; then echo "ACCEPTED (bad): $1"; else rej=$((rej+1)); fi; }
try "forall s, 0 <= s <= 1 -> t1 s - t0 s > t1 0 - t0 0 - 2." "forall s, 0 <= s <= 1 -> t1 s - t0 s > t1 0 - t0 0 - 1."
try "(forall s k, 0 <= s <= 1 -> t1 s - t0 s > A0 -> t1 s <> IZR k + b) ->" ""
try "t1 0 - t0 0 > A0 + 2 ->" "t1 0 - t0 0 > A0 ->"
try "Hypothesis uneven : vstar (- ta) < vstar ta." "Hypothesis uneven : vstar (- ta) <= vstar ta."
try "Hypothesis phi_img : forall p, D0 p -> D1 (phi p)." ""
try "Hypothesis long_small : forall eps, eps > 0 -> exists A, area (fun x => D0 x /\\ T x > A) < eps.

  (* a patch" "Hypothesis long_small : forall eps, eps > 0 -> exists A, area (fun x => D0 x /\\ T x > A) < 1 + eps.

  (* a patch"
try "Hypothesis faster : w1 0 < w2 0." "Hypothesis faster : w1 0 <= w2 0."
try "Theorem faster_stays_ahead : forall t, 0 < t <= tau -> z1 t < z2 t." "Theorem faster_stays_ahead : forall t, 0 <= t <= tau -> z1 t < z2 t."
echo "altered versions rejected: $rej of $n"
