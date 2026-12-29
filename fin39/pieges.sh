#!/bin/bash
# versions alterees de la preuve de la question 5 : chacune doit etre refusee par Coq. Les seize longs calculs (W4_*.v) ne dependent pas des fichiers changes.
# (essais precedents : preuve acceptee, versions alterees refusees ; cette fois la liste des axiomes est imprimee en entier)
# usage : pieges.sh DOSSIER (deja compile) ; COQC choisit le compilateur
S=$(cd "$1" && pwd); D=$S-piege; COQC=${COQC:-coqc}; mal=0
essai(){ # nom fichier avant apres fichiers-a-recompiler...
  n="$1"; f=$2; a="$3"; b="$4"; shift 4; rm -rf $D; cp -rl $S $D; rm -f "$D/$f"; cp "$S/$f" "$D/$f"; for g in "$@"; do rm -f $D/$g.vo $D/$g.glob $D/$g.vos $D/$g.vok; done
  python3 - "$D/$f" "$a" "$b" <<'P' || { echo "INTROUVABLE : $n"; mal=1; return; }
import sys
p,a,b=sys.argv[1:]; s=open(p).read(); assert s.count(a)>=1,(p,a); open(p,'w').write(s.replace(a,b,1))
P
  for g in "$@"; do $COQC -R $D "" $D/$g.v > $D.log 2>&1 || { echo "refusee : $n (dans $g.v)"; tail -3 $D.log | cut -c1-200; return; }; done
  echo "ACCEPTEE : $n"; mal=1; }
essai "temoin, sans changement (doit etre ACCEPTEE)" Enonce39.v "Definition" "Definition" Enonce39 Fin39 Total39; mal=0
essai "la troisieme etoile pese 16" Enonce39.v "newton 8 12 15" "newton 8 12 16" Enonce39 Fin39
essai "les departs qui se repetent ont eux-memes une aire (sans passer a la limite)" Enonce39.v "area_at_least c (closure periodic_start)" "area_at_least c periodic_start" Enonce39 Fin39
essai "la danse dure exactement 1" Enonce39.v "same_state q (t+T) t" "same_state q (t+1) t" Enonce39 Fin39
essai "l'aire vaut au moins 1" Enonce39.v "exists c, 0<c /\\ area_at_least c" "exists c, 1<=c /\\ area_at_least c" Enonce39 Fin39
essai "les tours tombent N fois plus pres du retour" Ferme.v "b2 (INR N*fst w-2*PI*IZR m1,INR N*snd w-2*PI*IZR m2) et" "b2 (INR N*fst w-2*PI*IZR m1,INR N*snd w-2*PI*IZR m2) (et/INR N)" Ferme
essai "l'ecart avec le tore est vingt fois plus petit" Proche.v "b2 (J j) (4*(C*U))) /\\ forall j i" "b2 (J j) (C*U/5)) /\\ forall j i" Proche
essai "l'erreur locale est cubique et non carree" Tours.v "<=Cc*(ka*ka)+Ke*xi." "<=Cc*(ka*ka*ka)+Ke*xi." Tours
essai "la danse revient au depart sans s'arreter au milieu" Kam5.v "(forall i, mir (Y N) i = Y N i)" "(forall i, Y N i = Y 0%nat i)" Kam5
essai "le temps change comme l'echelle, sans la puissance 3/2" Fin39.v "mu*mu = Rabs a^3 -> newton" "mu*mu = Rabs a^2 -> newton" Fin39
rm -rf $D; exit $mal
