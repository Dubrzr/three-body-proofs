#!/bin/bash
# versions alterees : chacune doit etre refusee. Les morceaux longs (Cases*, Tube*) ne dependent pas des fichiers changes, sauf mention.
cd "$(dirname "$0")"; D=$PWD/piege; mal=0
essai(){ # nom fichier avant apres fichiers-a-recompiler...
  n="$1"; f=$2; a="$3"; b="$4"; shift 4; rm -rf $D; cp -rl coq $D; rm -f "$D/$f"; cp "coq/$f" "$D/$f"; for g in "$@"; do rm -f $D/$g.vo $D/$g.glob $D/$g.vos $D/$g.vok; done
  python3 - "$D/$f" "$a" "$b" <<'P' || { echo "INTROUVABLE : $n"; mal=1; return; }
import sys
p,a,b=sys.argv[1:]; s=open(p).read(); assert s.count(a)>=1,(p,a); open(p,'w').write(s.replace(a,b,1))
P
  for g in "$@"; do $COQC -R $D "" $D/$g.v > /tmp/piege.log 2>&1 || { echo "refusee : $n (dans $g.v)"; tail -3 /tmp/piege.log | cut -c1-200; return; }; done
  echo "ACCEPTEE A TORT : $n"; mal=1; }
essai "temoin, sans changement (doit passer : ligne ACCEPTEE A TORT attendue)" Fin38.v "Print Assumptions" "Print Assumptions" Fin38; mal=0
essai "le cinquieme est c au lieu de a" Fin38.v "milieu m x t5 -> x = a" "milieu m x t5 -> x = c" Fin38
essai "a et c peuvent etre la meme etoile" Fin38.v "b<>c -> a<>c -> milieu" "b<>c -> milieu" Fin38
essai "un alignement oublie avant le cinquieme" Fin38.v "t = t1 \\/ t = t2 \\/ t = t3 \\/ t = t4 \\/ t = t5" "t = t1 \\/ t = t2 \\/ t = t3 \\/ t = t4 \\/ t = t5 \\/ (t4<t<t5)%R" Fin38
essai "les etoiles ne partent pas de l'arret" Fin38.v "arret m 0%R -> ~aligne" "~aligne" Fin38
essai "un paquet de departs manque" Fin38.v " Cases00" "" Fin38
essai "un paquet du tube manque" Fin38.v " Tube00" "" Fin38
essai "la troisieme etoile pese deux fois plus" Trois.v "1 => (attr m z 1 2 t+attr m z 1 3 t)%R" "1 => (attr m z 1 2 t+2*attr m z 1 3 t)%R" Trois Lien4 Lien5 Lien6 Mot Horl Bati Bati2 Fin1 Dom
essai "dans la regle A, les autres peuvent passer deux fois" Regles.v "Nat.eqb a 2 && Nat.leb b 1 && Nat.leb c 1" "Nat.eqb a 2 && Nat.leb b 2 && Nat.leb c 1" Regles Blocg Concl6 Casg Sortes Dom6 Fin6
exit $mal
