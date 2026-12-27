(* Toutes les masses de 0 a 1, tout le chemin : la reunion des douze calculs. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen3 ModRing Pol3 Pol3P Pol3Q Pas25 Pas25P Vis Fin25 Depart25 Cellule Route CertZ0 CertZ1 CertZ2 CertZ3 CertZ4 CertZ5 CertZ6 CertZ7 CertW. Open Scope R_scope.
Lemma q20_ (n:Z) x : iz x = IZR n -> q20 x = IZR n/1048576. Proof. unfold q20. now intros ->. Qed.
Section M.
Variables m eps s W : R. Hypotheses (Hm : 0<m<=1) (He : 0<eps<=1/256) (Hs : 0<=s<=1) (W0 : 0<=W) (EW : W^2/2 = eps*(2+m)).
Lemma tz a b t : verif 5 11 8 true 0 1048576 a b t = true -> q20 a<=m<=q20 b -> om (dep m eps true s) < -W.
Proof. intros V H. apply (rectangle 5 11 8 true t _ _ _ _ V s m eps W); auto. rewrite (q20_ 0) by reflexivity. rewrite (q20_ 1048576) by reflexivity. lra. Qed.
Lemma tw a b t : verif 5 11 8 false 0 1048576 a b t = true -> q20 a<=m<=q20 b -> om (dep m eps false s) < -W.
Proof. intros V H. apply (rectangle 5 11 8 false t _ _ _ _ V s m eps W); auto. rewrite (q20_ 0) by reflexivity. rewrite (q20_ 1048576) by reflexivity. lra. Qed.
Theorem tous pr : om (dep m eps pr s) < -W.
Proof. destruct pr.
 - destruct (Rle_dec m (1/8)). apply (tz _ _ _ cz0). rewrite (q20_ 0),(q20_ 131072) by reflexivity. lra.
   destruct (Rle_dec m (2/8)). apply (tz _ _ _ cz1). rewrite (q20_ 131072),(q20_ 262144) by reflexivity. lra.
   destruct (Rle_dec m (3/8)). apply (tz _ _ _ cz2). rewrite (q20_ 262144),(q20_ 393216) by reflexivity. lra.
   destruct (Rle_dec m (4/8)). apply (tz _ _ _ cz3). rewrite (q20_ 393216),(q20_ 524288) by reflexivity. lra.
   destruct (Rle_dec m (5/8)). apply (tz _ _ _ cz4). rewrite (q20_ 524288),(q20_ 655360) by reflexivity. lra.
   destruct (Rle_dec m (6/8)). apply (tz _ _ _ cz5). rewrite (q20_ 655360),(q20_ 786432) by reflexivity. lra.
   destruct (Rle_dec m (7/8)). apply (tz _ _ _ cz6). rewrite (q20_ 786432),(q20_ 917504) by reflexivity. lra.
   apply (tz _ _ _ cz7). rewrite (q20_ 917504),(q20_ 1048576) by reflexivity. lra.
 - destruct (Rle_dec m (1/4)). apply (tw _ _ _ cw0). rewrite (q20_ 0),(q20_ 262144) by reflexivity. lra.
   destruct (Rle_dec m (2/4)). apply (tw _ _ _ cw1). rewrite (q20_ 262144),(q20_ 524288) by reflexivity. lra.
   destruct (Rle_dec m (3/4)). apply (tw _ _ _ cw2). rewrite (q20_ 524288),(q20_ 786432) by reflexivity. lra.
   apply (tw _ _ _ cw3). rewrite (q20_ 786432),(q20_ 1048576) by reflexivity. lra. Qed.
End M.
