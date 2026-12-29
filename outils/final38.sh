#!/bin/bash
# final38.sh base | morceaux K N | fin : verification complete du resultat XXXVIII, dans final38/coq
. outils/env.sh; ulimit -s unlimited; cd final38/coq; export COQC="$COQN"; tar xJf flight-plans.tar.xz
case $1 in
base) CIBLES="$(ls *.v | grep -v '^Cases\|^Tube\|^Fin38' | sed 's/\.v$/.vo/')" bash verify.sh -j 4;;
morceaux) touch *.vo; ls Cases*.v Tube*.v | sort | awk -v k=$2 -v n=$3 'NR%n==k' > /tmp/liste; cat /tmp/liste
  xargs -P 4 -I{} bash -c 't=$(date +%s); $COQC -R . "" {} > {}.log 2>&1 && echo "accepted {} ($(( $(date +%s)-t )) s)" || { echo "REJECTED {}"; tail -5 {}.log; echo {} >> /tmp/refus; }' < /tmp/liste
  [ ! -e /tmp/refus ];;
fin) touch *.vo; ls Cases*.v Tube*.v | sed 's/\.v$/.vo/' | while read f; do [ -e $f ] || { echo "manque $f"; exit 1; }; done || exit 1
  $COQC -R . "" Fin38.v 2>&1 | grep -v "^Warning\|^New coercion\|ambiguous-paths" | tee Fin38.v.log; [ -e Fin38.vo ] && echo "ALL ACCEPTED" || exit 1
  bash ../pieges.sh;;
esac
