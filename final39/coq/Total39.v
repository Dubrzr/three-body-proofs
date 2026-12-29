(* Question 5, the final theorem: for the masses 8, 12 and 15, the closure of the starts from rest whose motion repeats itself does not have area zero.
   The long computations are those of result XXXVII (Total4.v and the sixteen files W4_*.v). *)
From Coq Require Import Reals ZArith Lra Lia List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Dep2 Etats2 Inv2 Rel2 Pas3 Chaine3 Verif3 Etats4 Dirs4 Dernier Fin39 Enonce39 Total4. Import ListNotations. Open Scope R_scope.
Theorem question_5_yes : question_5.
Proof. destruct PP as [W [M [C _]]]. exact (tests5 etat_16 L_16 12 8 (orbite_ex etat_0 etat_16 lpas J400 wf0 W M ex_ok_ dep0 st_ok_ dp) W M C nd_ tous_ juge_). Qed.
Print Assumptions question_5_yes.
