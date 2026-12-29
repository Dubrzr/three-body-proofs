(* Question 5, the final theorem: for the masses 8, 12 and 15, the closure of the starts from rest whose motion repeats itself does not have area zero.
   The long computations are those of result XXXVII (Total4.v and the sixteen files W4_*.v). *)
From Coq Require Import Reals ZArith Lra Lia List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Rel2 Pas3 Pas3ok Chaine3 Verif3c Verif3 Fin3 Juge Carte5 Carte6 Enonce Fin37 Dernier Etats4 Dirs4 W4_1 W4_2 W4_3 W4_4 W4_5 W4_6 W4_7 W4_8 W4_9 W4_10 W4_11 W4_12 W4_13 W4_14 W4_15 W4_16 Fin39 Enonce39 Total4. Import ListNotations. Open Scope R_scope.
Theorem question_5_yes : question_5.
Proof. destruct PP as [W [M [C _]]]. exact (tests5 etat_16 L_16 12 8 (orbite_ex etat_0 etat_16 lpas J400 wf0 W M ex_ok_ dep0 st_ok_ dp) W M C nd_ tous_ juge_). Qed.
Print Assumptions question_5_yes.
