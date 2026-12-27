(* La chaine, avec les visites : n rebonds, puis la derniere rencontre, donc n+1 visites. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Kep Fam26 Leg27 Vol27 Fut27 Outil27 Rebond27 Pas27 Chaine27 Approche28 Visite28 Pas28. Import ListNotations. Open Scope R_scope.
Theorem chaineV n eta : forall m1 m2 m3 Y1 Y2 Q1 Q2 T, 0<m1 -> 0<m2 -> 0<m3 -> 0<eta -> cr Y1 Y2 Q1 Q2<>0 -> Bout n m1 m2 m3 Y1 Y2 Q1 Q2 T -> exists lc, FutV n eta m1 m2 m3 Y1 Y2 Q1 Q2 lc T (PH n m1 m2 m3 Y1 Y2 Q1 Q2 T).
Proof. induction n as [|n IH]; intros m1 m2 m3 Y1 Y2 Q1 Q2 T M1 M2 M3 He Hc H.
 - destruct (fin_base m1 m2 m3 Y1 Y2 Q1 Q2 T M1 M2 M3 Hc H) as [lc F]. exists lc. exact (fut_0 _ _ _ _ _ _ _ _ _ _ eta M1 M2 M3 Hc He F).
 - destruct H as [Hg [Hr H]]. destruct (IH m3 m2 m1 _ _ _ _ (swT T) M3 M2 M1 He (cr_suite _ _ _ _ _ _ Hr Hc) H) as [lcp F]. exists (lcc m2 m3 Y1 Y2 Q1 Q2). exact (pasV m1 m2 m3 Y1 Y2 Q1 Q2 M1 M2 M3 n eta He Hg Hc Hr lcp T _ F). Qed.
