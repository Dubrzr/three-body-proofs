#!/bin/bash
# compile lib/ puis carte/ ; quatre fichiers a la fois
set -e
. outils/env.sh
coqdep -R lib "" -R carte "" lib/*.v carte/*.v > deps.mk 2>/dev/null
cat > bib.mk <<'M'
V := $(wildcard lib/*.v carte/*.v)
all: $(V:.v=.vo)
%.vo: %.v
	@$(COQN) -R lib "" -R carte "" $< > $<.log 2>&1 || { tail -20 $<.log; exit 1; }
include deps.mk
M
time make -f bib.mk -j4 all
ls lib/*.vo carte/*.vo | wc -l
