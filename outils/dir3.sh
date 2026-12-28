#!/bin/bash
# dir3.sh k : le developpement le long de la direction k (0 a 19), par le calcul natif de Coq
. outils/env.sh; ulimit -s unlimited
k=$1; t0=$(date +%s); mkdir -p /tmp/dir$k; cat > /tmp/dir$k/Dir$k.v <<F
From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Gen1 Gen2 Gen3 Gen4 Prog2 Prog3 Pas2 Nomb2 Dep2 Etats2 Pas3 Fin3. Import ListNotations. Open Scope bigZ_scope.
Definition R := Eval native_compute in match chaine3 70 40 36 8 12 lpas etat_0 [ini etat_0 (vect (nth $k dirs []))] with Some (s,[D]) => match fin3 6 8 s D with Some l => Some (map (fun x => (BigZ.to_Z (bm x),BigZ.to_Z (be x))) l,map BigZ.to_Z [dn1 D;dn2 D;dn3 D]) | None => None end | _ => None end.
Set Printing Width 100000. Print R.
F
$COQN -R kam3 "" -R /tmp/dir$k "" /tmp/dir$k/Dir$k.v > sortie/dir$k.log 2>&1; c=$?
echo "direction $k code $c $(( $(date +%s)-t0 )) s"; grep -v "^\[\|coercion\|ambiguous\|^New\|^Warning" sortie/dir$k.log | tail -c 6000
exit 0
