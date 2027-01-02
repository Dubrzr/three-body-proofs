#!/bin/bash
# Checks Line.v, then checks that altered versions are rejected.
set -e
cd "$(dirname "$0")"; d=$(mktemp -d); cp Line.v "$d"; cd "$d"
coqc Line.v > ok.txt; echo "Line.v: accepted"; grep -A12 "Axioms" ok.txt | head -12
n=0; rej=0
try() { n=$((n+1)); python3 - "$1" "$2" <<'P'
import sys
s=open('Line.v').read(); a,b=sys.argv[1:3]; assert s.count(a)>=1,a; open('Alt.v','w').write(s.replace(a,b,1))
P
if coqc Alt.v >/dev/null 2>&1; then echo "ACCEPTED (bad): $1"; else rej=$((rej+1)); fi; }
try "a'*d'-b'*c' < 0 -> 0 <= y" "a'*d'-b'*c' > 0 -> 0 <= y"
try "Hypothesis X3 : c + th*a < 0." "Hypothesis X3 : c + th*a < 1."
try "Hypothesis Y2 : b' + th*d' < 0." "Hypothesis Y2 : b' - th*d' < 0."
try "(1+2*(b*c))*(p*q) <= (a*p+b*q)*(c*p+d*q)." "(1+3*(b*c))*(p*q) <= (a*p+b*q)*(c*p+d*q)."
try "2 < c^2*th^3*r -> 0 <= t ->" "1 < c^2*th^3*r -> 0 <= t ->"
try "7/2 <= v ->" "3 <= v ->"
try "  - u (k-1)%nat <= S (E (k-1)%nat) -> (- u" "  (- u"
try "1 / (a*r+b*s)^2 <= a / r^2 + b / s^2." "1 / (a*r+b*s)^2 < a / r^2 + b / s^2."
try "somme l <= sqrt (sy l*sv l)." "2*somme l <= sqrt (sy l*sv l)."
echo "altered versions rejected: $rej of $n"
