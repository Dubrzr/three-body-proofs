#!/bin/bash
# bash parts.sh N FOLDER : writes the Coq files of the parts of the search for N bodies (6 or 7), and the file which puts them together
H="$(cd "$(dirname "$0")" && pwd)"; case $1 in 6) S=9000;; 7) S=40000;; *) exit 1;; esac
rm -rf "$2"; python3 "$H/search/parts.py" $1 $S "$2" < "$H/search/plan$1.txt"
