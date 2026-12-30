LIB = Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk ControleOk2 Cones Cones2 Phys Passage Passage2 Passage3 Passage5 Passage6 Reseau
DATA = $(basename $(sort $(wildcard D_*.v)))
G ?= 0
N ?= 1
PART = $(shell i=0; for f in $(DATA); do [ $$((i % $(N))) -eq $(G) ] && echo $$f.vo; i=$$((i+1)); done)
lib:
	for f in $(LIB); do coqc $$f.v > /dev/null || exit 1; done; touch lib
part: lib
	$(MAKE) $(PART) && echo "$(words $(PART)) data files accepted by Coq"
D_%.vo: D_%.v
	coqc $< && echo "ok $<"
