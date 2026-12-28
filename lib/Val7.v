(* Ce que valent taille, vitesse, aire dans les variables regularisees. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc1 Bloc4 Bloc7 Lien1 Lien2 Lien3 Lien4 Lien5 Lien6 Trois Aire Nouv Pres. Require Ham. Import ListNotations. Open Scope R_scope.
(* a l'instant regularise u, l'etat f u represente l'etat de m a l'instant t *)
Definition Lie (m:mouvement) (f:R->vec) (ep ps0 u t:R) := ep*ep = 1 /\ Pk (f u) /\ (forall i, (i<11)%nat -> Zh f ep ps0 u i = Yn m t i).
Section V.
Variables (m:mouvement)(f:R->vec)(ep ps0 u t:R). Hypothesis H : Lie m f ep ps0 u t.
Notation x := (f u). Notation y := (Yn m t).
Lemma Sf_2 : Sf f ep u*Sf f ep u = Ss x.
Proof. destruct H as [E [[P1 _] _]]. pose proof (Ss_pos x P1) as S0. unfold Sf. replace (ep*sqrt (Ss x)*(ep*sqrt (Ss x))) with (ep*ep*(sqrt (Ss x)*sqrt (Ss x))) by ring. rewrite E,sqrt_sqrt by lra. ring. Qed.
Lemma cn1 : Cc f ep ps0 u*Cc f ep ps0 u+Nn f ep ps0 u*Nn f ep ps0 u = 1.
Proof. unfold Cc,Nn. pose proof (sin2_cos2 (Psi f ep ps0 u)) as Q. unfold Rsqr in Q. lra. Qed.
Lemma cotes_R : R1 x = ecart m 2 3 t /\ R2 x = ecart m 1 3 t /\ R3 x = ecart m 1 2 t.
Proof. destruct H as [E [[P1 [P2 P3]] Z]]. pose proof (Z 8%nat ltac:(lia)) as Z8. pose proof (Z 9%nat ltac:(lia)) as Z9. pose proof (Z 10%nat ltac:(lia)) as Z10. cbn [Zh Yn] in Z8,Z9,Z10. repeat split; [rewrite <- (Rinv_inv (R1 x)),Z8|rewrite <- (Rinv_inv (R2 x)),Z9|rewrite <- (Rinv_inv (R3 x)),Z10]; apply Rinv_inv. Qed.
Lemma val_W : Wy y = Wx x.
Proof. destruct cotes_R as [E1 [E2 E3]]. rewrite W_ecart. unfold Wx. rewrite E1,E2,E3. ring. Qed.
Lemma val_U : Uy y = /R1 x+/R2 x+/R3 x.
Proof. destruct cotes_R as [E1 [E2 E3]]. unfold Uy. cbn [Yn]. rewrite E1,E2,E3. ring. Qed.
Lemma ps2 X Y X' Y' : px_ f ep ps0 X Y u*px_ f ep ps0 X' Y' u+py_ f ep ps0 X Y u*py_ f ep ps0 X' Y' u = X x*X' x+Ss x*(Y x*Y' x).
Proof. pose proof cn1 as C. pose proof Sf_2 as S. unfold px_,py_. set (c := Cc f ep ps0 u) in *. set (n := Nn f ep ps0 u) in *. set (s := Sf f ep u) in *. replace ((c*X x-n*(s*Y x))*(c*X' x-n*(s*Y' x))+(n*X x+c*(s*Y x))*(n*X' x+c*(s*Y' x))) with ((c*c+n*n)*(X x*X' x+s*s*(Y x*Y' x))) by ring. rewrite C,S. ring. Qed.
Lemma val_D : Dy y = -2*Sf f ep u*(x 0%nat*x 2%nat*x 4%nat).
Proof. destruct H as [E [[P1 _] Z]]. unfold Dy. rewrite <- !Z by lia. cbn [Zh]. unfold px_,py_. pose proof cn1 as C. set (c := Cc f ep ps0 u) in *. set (n := Nn f ep ps0 u) in *. set (s := Sf f ep u) in *.
 replace ((c*R1 x-n*(s*0))*(n*Xq2 x+c*(s*Yq2 x))-(n*R1 x+c*(s*0))*(c*Xq2 x-n*(s*Yq2 x))) with ((c*c+n*n)*(s*(R1 x*Yq2 x))) by ring. rewrite C,(yq2 x P1). ring. Qed.
Lemma val_W1 : W1y y = 3*Ax_ x.
Proof. pose proof H as H'. destruct H' as [E [[P1 [P2 P3]] Z]]. replace (W1y y) with (-6*((y 0%nat*y 4%nat+y 1%nat*y 5%nat)+(y 2%nat*y 4%nat+y 3%nat*y 5%nat)+(y 2%nat*y 6%nat+y 3%nat*y 7%nat))) by (unfold W1y,vp,vq,vr,vs; ring). rewrite <- !Z by lia. cbn [Zh]. rewrite !ps2.
 unfold Xq2,Yq2,Xv2,Yv2,Xv3,Yv3,Ax_. unfold Pk in *. assert (N1: x 2%nat*x 2%nat+x 4%nat*x 4%nat<>0) by exact P1. assert (N2: x 0%nat*x 0%nat+x 4%nat*x 4%nat<>0) by exact P2. assert (N3: x 0%nat*x 0%nat+x 2%nat*x 2%nat<>0) by exact P3. unfold M2,M3,Ss,R1,R2,R3. field. repeat split; assumption. Qed.
Lemma aligne_z : aligne m t <-> x 0%nat*x 2%nat*x 4%nat = 0.
Proof. rewrite aligne_D,val_D. destruct H as [E [[P1 _] _]]. pose proof (Ss_pos x P1) as S0. assert (Sn: Sf f ep u<>0) by (intro Z; pose proof Sf_2 as Q; rewrite Z in Q; lra). split; intro K. apply Rmult_integral in K as [K|K]; auto. exfalso. nra. rewrite K. ring. Qed.
End V.
