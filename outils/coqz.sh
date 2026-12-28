#!/bin/bash
# coqz.sh fichier.v : fait verifier un fichier de certificats par Coq, avec le calcul natif
. outils/env.sh
f=$1; b=$(basename $f .v); d=$(dirname $f); t0=$(date +%s)
$COQN -R lib "" -R carte "" -R $d "" $f > sortie/$b.log 2>&1; c=$?
echo "$b code $c $(( $(date +%s)-t0 )) s" | tee -a sortie/compil.txt
[ $c = 0 ] && cp $d/$b.vo sortie/
exit 0
