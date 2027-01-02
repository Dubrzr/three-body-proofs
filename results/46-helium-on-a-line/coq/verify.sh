#!/bin/bash
# The whole proof of Theorems 1 and 2 of result XLVI by Coq, from Newton's equations on ; then altered versions, which must be rejected.
# What is proved is written in Statement.v. Needed : Coq 8.18, Coquelicot, Interval. With two processors : three minutes, and ten more for the altered versions.
H="$(cd "$(dirname "$0")" && pwd)"; W="${1:-$(mktemp -d)}"; bash "$H/compile.sh" "$W" || exit 1; W="$(cd "$W" && pwd)"; cd "$W" || exit 1
mkdir -p end && cat > end/End.v <<'V'
Require Import Statement Final Final2.
Definition result : theorem1 /\ theorem2 := conj main main2.
Check result.
Print Assumptions result.
V
coqc -Q . "" end/End.v > end/end.log 2>&1 || { cat end/end.log; exit 1; }
grep -A1 "^result" end/end.log | head -2
# only the usual axioms : real numbers, classical logic, functional extensionality, and the arithmetic of the processor used by Interval
python3 - <<'P' || exit 1
import re,sys
s=open('end/end.log').read(); s=s[s.index('Axioms:')+7:]
names=re.findall(r'^([A-Za-z_][\w.]*)(?= *:|$)',s,re.M)
bad=[n for n in names if not re.match(r'(ClassicalDedekindReals\.sig_(forall|not)_dec|Classical_Prop\.classic|FunctionalExtensionality\.functional_extensionality_dep|PrimInt63\.|PrimFloat\.|Uint63\.|FloatAxioms\.|FloatOps\.)',n)]
print('axioms :',len(names),'; not usual :',bad or 'none'); sys.exit(1 if bad or len(names)<4 else 0)
P
echo "RESULT XLVI : Theorems 1 and 2 are verified, for all Z >= 2 and E < 0"
bash "$H/altered.sh" "$W"
