#!/bin/bash
# kam4.sh base | morceaux i j k l | fin : le trio 8, 12, 15 lache de l'arret qui ne se separe jamais (calcul a 400 bits)
. outils/env.sh; ulimit -s unlimited
if [ "$1" = base ]; then coqdep -R kam4 "" kam4/*.v > deps4.mk 2>/dev/null
cat > bib4.mk <<'M'
V := $(filter-out kam4/W4_%.v kam4/Total4.v,$(wildcard kam4/*.v))
all: $(V:.v=.vo)
%.vo: %.v
	@$(COQN) -R kam4 "" $< > $<.log 2>&1 || { echo "ECHEC $<"; tail -20 $<.log; exit 1; }
include deps4.mk
M
time make -f bib4.mk -j4 all; exit $?; fi
if [ "$1" = morceaux ]; then shift; for i in "$@"; do ( t=$(date +%s); $COQN -R kam4 "" kam4/W4_$i.v > kam4/W4_$i.log 2>&1; c=$?; echo "morceau $i : code $c en $(( $(date +%s)-t )) s"; [ $c = 0 ] || tail -5 kam4/W4_$i.log ) & done; wait; ls kam4/W4_*.vo; exit 0; fi
ls kam4/W4_*.vo | wc -l; time $COQN -R kam4 "" kam4/Total4.v > kam4/Total4.log 2>&1; c=$?; echo "theoreme : code $c"; grep -v "^\[\|coercion\|ambiguous\|^New" kam4/Total4.log | tail -60; exit $c
