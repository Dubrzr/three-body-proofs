#!/bin/bash
# The whole proof of Theorem 1 of result XLIV by Coq, from Newton's law on; then altered versions, which must be rejected; then the abstract argument (abstract.sh).
# What is proved is written in Statement.v. Needed: Coq 8.18 and Coquelicot. One minute, and ten more for the altered versions.
H="$(cd "$(dirname "$0")" && pwd)"; W="${1:-$(mktemp -d)}"; mkdir -p "$W"; W="$(cd "$W" && pwd)"
F="Statement Lips Area Room Sit Air Launch Window Final Past Uniform Newton"
for f in $F; do cp "$H/$f.v" "$W/"; done; cd "$W" || exit 1
if grep -nE "^ *(admit|Admitted|Axiom|Parameter|Conjecture)" ./*.v; then echo "unproved statement"; exit 1; fi
for f in $F; do coqc -w none "$f.v" > "$f.log" 2>&1 || { echo "$f.v: REJECTED"; head -20 "$f.log"; exit 1; }; echo "$f.v: accepted"; done
cat > End.v <<'V'
Require Import Statement Newton.
Definition result : boomerang_theorem := boomerang.
Check result.
Print Assumptions result.
V
coqc -w none End.v > End.log 2>&1 || { cat End.log; exit 1; }
# only the usual axioms: real numbers, classical logic, choice, functional extensionality
python3 - <<'P' || exit 1
import re,sys
s=open('End.log').read(); s=s[s.index('Axioms:')+7:]
names=re.findall(r'^([A-Za-z_][\w.]*)(?= *:|$)',s,re.M)
bad=[n for n in names if not re.match(r'(ClassicalDedekindReals\.sig_(forall|not)_dec|Classical_Prop\.classic|FunctionalExtensionality\.functional_extensionality_dep|RelationalChoice\.relational_choice|ClassicalUniqueChoice\.dependent_unique_choice)$',n)]
print('axioms:',', '.join(names)); print('not usual:',bad or 'none'); sys.exit(1 if bad or len(names)<4 else 0)
P
echo "RESULT XLIV: Theorem 1 is verified, for every eccentricity between 0 and 1"
bash "$H/altered.sh" "$W" || exit 1
bash "$H/abstract.sh"
