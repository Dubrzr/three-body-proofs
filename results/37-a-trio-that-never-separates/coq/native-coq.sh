#!/bin/bash
# Ubuntu 24.04: installs the packages, then builds coqc 8.18.0 with the native compiler in ~/natif. Then: export COQC="$HOME/natif/bin/coqc -coqlib /usr/lib/ocaml/coq" OCAMLPATH=$HOME/natif/lib COQCORELIB=$HOME/natif/lib/coq-core
sudo apt-get update -qq; sudo apt-get install -y -qq --no-install-recommends coq libcoq-coquelicot libcoq-flocq libcoq-bignums libcoq-mathcomp-ssreflect ocaml-nox ocaml-dune ocaml-findlib libfindlib-ocaml-dev libzarith-ocaml-dev libflint-dev libmpfr-dev libgmp-dev g++ > /tmp/apt.log 2>&1 || { tail -20 /tmp/apt.log; exit 1; }
coqc --version
set -e
I=$HOME/natif; mkdir -p $HOME/bat; cd $HOME/bat
curl -sSL -o coq.tar.gz https://github.com/rocq-prover/rocq/archive/refs/tags/V8.18.0.tar.gz; tar xzf coq.tar.gz; cd rocq-8.18.0
./configure -prefix $I -native-compiler ondemand > /tmp/conf.log 2>&1 || { tail -20 /tmp/conf.log; exit 1; }
dune build -p coq-core @install > /tmp/dune.log 2>&1 || { tail -30 /tmp/dune.log; exit 1; }
dune install --prefix $I coq-core > /tmp/inst.log 2>&1 || { tail -30 /tmp/inst.log; exit 1; }
ls $I $I/bin | head -40; du -sh $I
