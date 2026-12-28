#!/bin/bash
# construit coqc 8.18.0 avec le compilateur natif (le paquet Ubuntu ne l'a pas) ; la bibliotheque standard reste celle d'Ubuntu
set -e
I=$HOME/natif; mkdir -p $HOME/bat; cd $HOME/bat
curl -sSL -o coq.tar.gz https://github.com/rocq-prover/rocq/archive/refs/tags/V8.18.0.tar.gz; tar xzf coq.tar.gz; cd rocq-8.18.0
./configure -prefix $I -native-compiler ondemand > /tmp/conf.log 2>&1 || { tail -20 /tmp/conf.log; exit 1; }
dune build -p coq-core @install > /tmp/dune.log 2>&1 || { tail -30 /tmp/dune.log; exit 1; }
dune install --prefix $I coq-core > /tmp/inst.log 2>&1 || { tail -30 /tmp/inst.log; exit 1; }
ls $I $I/bin | head -40; du -sh $I
