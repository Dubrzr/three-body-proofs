#!/bin/bash
# paquets Ubuntu 24.04
sudo apt-get update -qq; sudo apt-get install -y -qq --no-install-recommends coq libcoq-coquelicot libcoq-flocq libcoq-bignums libcoq-mathcomp-ssreflect ocaml-nox ocaml-dune ocaml-findlib libfindlib-ocaml-dev libzarith-ocaml-dev libflint-dev libmpfr-dev libgmp-dev g++ > /tmp/apt.log 2>&1 || { tail -20 /tmp/apt.log; exit 1; }
coqc --version
