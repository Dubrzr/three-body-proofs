#!/bin/bash
# final39.sh base | morceaux i... | fin : verification complete de la question 5. Les fichiers du resultat XXXVII (kam4, identiques a ceux qui sont publies) et les nouveaux (final39/coq), ensemble dans final39/tout
. outils/env.sh; ulimit -s unlimited; T=final39/tout; mkdir -p $T; cp -n kam4/*.v final39/coq/*.v $T/
if [ "$1" = base ]; then coqdep -R $T "" $T/*.v > deps39.mk 2>/dev/null
cat > bib39.mk <<'M'
V := $(filter-out final39/tout/W4_%.v final39/tout/Total4.v final39/tout/Total39.v,$(wildcard final39/tout/*.v))
all: $(V:.v=.vo)
%.vo: %.v
	@$(COQN) -R final39/tout "" $< > $<.log 2>&1 || { echo "REJECTED $<"; tail -20 $<.log; exit 1; }
	@echo "accepted $<"
include deps39.mk
M
time make -f bib39.mk -j4 all; exit $?; fi
if [ "$1" = morceaux ]; then shift; for i in "$@"; do ( t=$(date +%s); $COQN -R $T "" $T/W4_$i.v > $T/W4_$i.log 2>&1; c=$?; echo "W4_$i.v : code $c, $(( $(date +%s)-t )) s"; [ $c = 0 ] || tail -5 $T/W4_$i.log ) & done; wait; n=$(ls $T/W4_*.vo | wc -l); [ $n -ge $# ]; exit $?; fi
ls $T/W4_*.vo | wc -l; for f in Total4 Total39; do time $COQN -R $T "" $T/$f.v > $T/$f.log 2>&1 && echo "accepted $f.v" || { echo "REJECTED $f.v"; tail -20 $T/$f.log; exit 1; }; done
echo "ALL ACCEPTED"; grep -v "^\[\|coercion\|ambiguous\|^New\|^Warning" $T/Total39.log | tail -90; [ -e final39/pieges.sh ] && bash final39/pieges.sh
