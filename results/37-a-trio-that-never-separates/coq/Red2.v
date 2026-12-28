(* Reduction : on retire les directions evidentes (tourner, decaler dans le temps) et les constantes (energie, moment cinetique) ; il reste un systeme 2x2 en blocs. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Geo2 Alg2 Nomb2. Import ListNotations. Open Scope R_scope.
Definition eE (x xT:vec)(D:mat)(n:nat) : R := if Nat.ltb n 11 then x n else if Nat.ltb n 22 then xT (n-11)%nat else D ((n-22)/8)%nat ((n-22) mod 8)%nat.
Section Red.
Variables (x xT:vec)(D:mat).
Notation e := (eE x xT D).
Notation "'V0'" := (vv0 R Rplus Rmult fcR e). Notation "'V1'" := (vv1 R Rplus Rmult fcR e). Notation "'V2'" := (vv2 R Rplus Rmult fcR e). Notation "'V3'" := (vv3 R Rplus Rmult fcR e).
Notation "'M0'" := (l0 R Rplus fcR e 0). Notation "'M1'" := (l1 R Rplus fcR e 0). Notation "'M2'" := (l2 R Rplus fcR e 0). Notation "'M3'" := (l3 R Rplus fcR e 0).
Notation "'c0' i c" := (col0 R Rplus Rminus Rmult fcR e i c) (at level 9, i at level 8, c at level 8). Notation "'c1' i c" := (col1 R Rplus Rminus Rmult fcR e i c) (at level 9, i at level 8, c at level 8).
Lemma De_ i j : (i<8)%nat -> (j<8)%nat -> De R e i j = D i j.
Proof. intros Hi Hj. unfold De,eE. replace (Nat.ltb (22+8*i+j) 11) with false by (symmetry; apply Nat.ltb_ge; lia). replace (Nat.ltb (22+8*i+j) 22) with false by (symmetry; apply Nat.ltb_ge; lia). replace (22+8*i+j-22)%nat with (j+i*8)%nat by lia. rewrite Nat.div_add,Nat.mod_add,Nat.div_small,Nat.mod_small by lia. reflexivity. Qed.
Hypotheses (Rx:forall i, (4<=i<8)%nat -> x i = 0)(RxT:forall i, (4<=i<8)%nat -> xT i = 0).
Hypothesis H1 : forall i, (i<8)%nat -> ap D (tourne x) i = tourne xT i.
Hypothesis H2 : forall i, (i<8)%nat -> ap D (F x) i = F xT i.
Lemma e_x k : (k<11)%nat -> e k = x k. Proof. intro H. unfold eE. now replace (Nat.ltb k 11) with true by (symmetry; now apply Nat.ltb_lt). Qed.
Lemma e_T k : (k<11)%nat -> e (11+k)%nat = xT k. Proof. intro H. unfold eE. replace (Nat.ltb (11+k) 11) with false by (symmetry; apply Nat.ltb_ge; lia). replace (Nat.ltb (11+k) 22) with true by (symmetry; apply Nat.ltb_lt; lia). f_equal. lia. Qed.
Lemma Fac : F x 4%nat = ac0 R Rplus Rminus Rmult fcR e 0 /\ F x 5%nat = ac1 R Rplus Rminus Rmult fcR e 0 /\ F x 6%nat = ac2 R Rplus Rminus Rmult fcR e 0 /\ F x 7%nat = ac3 R Rplus Rminus Rmult fcR e 0.
Proof. repeat split; reflexivity. Qed.
Lemma FacT : F xT 4%nat = ac0 R Rplus Rminus Rmult fcR e 11 /\ F xT 5%nat = ac1 R Rplus Rminus Rmult fcR e 11 /\ F xT 6%nat = ac2 R Rplus Rminus Rmult fcR e 11 /\ F xT 7%nat = ac3 R Rplus Rminus Rmult fcR e 11.
Proof. repeat split; reflexivity. Qed.
Definition Pp (d:vec) i := D i 0%nat*d 0%nat+D i 1%nat*d 1%nat+D i 2%nat*d 2%nat+D i 3%nat*d 3%nat.
Definition Rr (d:vec) i := D i 4%nat*d 4%nat+D i 5%nat*d 5%nat+D i 6%nat*d 6%nat+D i 7%nat*d 7%nat.
Lemma VJ : -V0*x 1%nat+V1*x 0%nat-V2*x 3%nat+V3*x 2%nat = 0.
Proof. unfold vv0,vv1,vv2,vv3,fX,fY,cu,fcR. cbn [eE Nat.add Nat.ltb Nat.leb]. ring. Qed.
Lemma LA : M0*F x 4%nat+M1*F x 5%nat+M2*F x 6%nat+M3*F x 7%nat = 0.
Proof. destruct Fac as [-> [-> [-> ->]]]. unfold l0,l1,l2,l3,ac0,ac1,ac2,ac3,fA,fB,ga3,ga2,fX,fY,cu,fcR. cbn [eE Nat.add Nat.ltb Nat.leb]. ring. Qed.
Hypotheses (nx2:x 2%nat<>0)(nV2:V2<>0)(na1:F x 5%nat<>0)(nl0:M0<>0).
Lemma red (d:vec) : V0*d 0%nat+V1*d 1%nat+V2*d 2%nat+V3*d 3%nat = 0 -> M0*d 4%nat+M1*d 5%nat+M2*d 6%nat+M3*d 7%nat = 0 ->
 exists al be a1 a2 b1 b2, (forall i, (i<8)%nat -> Pp d i = al*tourne xT i+a1*(c0 i 0%nat)+a2*(c0 i 1%nat) /\ Rr d i = be*F xT i+b1*(c1 i 0%nat)+b2*(c1 i 1%nat)) /\
 (al = 0 -> be = 0 -> a1 = 0 -> a2 = 0 -> b1 = 0 -> b2 = 0 -> forall i, (i<8)%nat -> d i = 0).
Proof. intros E1 E2. set (al := d 3%nat/x 2%nat). set (be := d 5%nat/F x 5%nat). exists al,be,((d 0%nat+al*x 1%nat)/V2),((d 1%nat-al*x 0%nat)/V2),((d 6%nat-be*F x 6%nat)/M0),((d 7%nat-be*F x 7%nat)/M0).
 set (a1 := (d 0%nat+al*x 1%nat)/V2). set (a2 := (d 1%nat-al*x 0%nat)/V2). set (b1 := (d 6%nat-be*F x 6%nat)/M0). set (b2 := (d 7%nat-be*F x 7%nat)/M0).
 assert (D3: d 3%nat = al*x 2%nat) by (unfold al; field; auto). assert (D5: d 5%nat = be*F x 5%nat) by (unfold be; field; auto).
 assert (D0: d 0%nat = -al*x 1%nat+a1*V2) by (unfold a1; field; auto). assert (D1: d 1%nat = al*x 0%nat+a2*V2) by (unfold a2; field; auto).
 assert (D6: d 6%nat = be*F x 6%nat+b1*M0) by (unfold b1; field; auto). assert (D7: d 7%nat = be*F x 7%nat+b2*M0) by (unfold b2; field; auto).
 assert (D2: d 2%nat = -al*x 3%nat-a1*V0-a2*V1). { apply Rmult_eq_reg_l with V2; auto. rewrite D0,D1,D3 in E1. pose proof VJ as J. apply Rminus_diag_uniq. transitivity ((V0*(-al*x 1%nat+a1*V2)+V1*(al*x 0%nat+a2*V2)+V2*d 2%nat+V3*(al*x 2%nat))-al*(-V0*x 1%nat+V1*x 0%nat-V2*x 3%nat+V3*x 2%nat)). ring. rewrite E1,J. ring. }
 assert (D4: d 4%nat = be*F x 4%nat-b1*M2-b2*M3). { apply Rmult_eq_reg_l with M0; auto. rewrite D5,D6,D7 in E2. pose proof LA as J. apply Rminus_diag_uniq. transitivity ((M0*d 4%nat+M1*(be*F x 5%nat)+M2*(be*F x 6%nat+b1*M0)+M3*(be*F x 7%nat+b2*M0))-be*(M0*F x 4%nat+M1*F x 5%nat+M2*F x 6%nat+M3*F x 7%nat)). ring. rewrite E2,J. ring. }
 clearbody al be a1 a2 b1 b2. split.
 - intros i Hi. split.
   + pose proof (H1 i Hi) as h. unfold ap in h. cbn [som tourne] in h. rewrite (Rx 4%nat ltac:(lia)),(Rx 5%nat ltac:(lia)),(Rx 6%nat ltac:(lia)),(Rx 7%nat ltac:(lia)) in h. rewrite <- h. unfold Pp,col0. rewrite !De_ by lia. rewrite D0,D1,D2,D3. ring.
   + pose proof (H2 i Hi) as h. unfold ap in h. cbn [som] in h. assert (Z: F x 0%nat = 0 /\ F x 1%nat = 0 /\ F x 2%nat = 0 /\ F x 3%nat = 0) by (cbn [F]; rewrite !Rx by lia; auto). destruct Z as [z0 [z1 [z2 z3]]]. rewrite z0,z1,z2,z3 in h. rewrite <- h. unfold Rr,col1. rewrite !De_ by lia. rewrite D4,D5,D6,D7. ring.
 - intros -> -> -> -> -> -> i Hi. cas i 8%nat; try lia; rewrite ?D0,?D1,?D2,?D3,?D4,?D5,?D6,?D7; ring. Qed.
(* conditions numeriques *)
Hypotheses (nT2:xT 2%nat<>0)(naT:F xT 4%nat<>0).
Definition cxA r c := nA R Rplus Rminus Rmult fcR e r c. Definition cxB r c := nB R Rplus Rminus Rmult fcR e r c. Definition cxC r c := nC R Rplus Rminus Rmult fcR e r c. Definition cxD r c := nD R Rplus Rminus Rmult fcR e r c.
Lemma pjP r (h:nat->R) al a1 a2 : (forall i, (i<8)%nat -> h i = al*tourne xT i+a1*(c0 i 0%nat)+a2*(c0 i 1%nat)) -> pj R Rminus Rmult fcR e r h = a1*cxA r 0%nat+a2*cxA r 1%nat /\ pa R Rplus Rminus Rmult fcR e r h = a1*cxC r 0%nat+a2*cxC r 1%nat.
Proof. intro H. unfold cxA,cxC,nA,nC. destruct r as [|r]; unfold pj,pa,jt0; change (fcR (-1)%Z (e 12%nat)) with (-1*xT 1%nat); rewrite !H by lia; cbn [tourne]; rewrite ?(RxT 4%nat ltac:(lia)),?(RxT 5%nat ltac:(lia)),?(RxT 6%nat ltac:(lia)),?(RxT 7%nat ltac:(lia)); change (e 11%nat) with (xT 0%nat); change (e 13%nat) with (xT 2%nat); split; ring. Qed.
Lemma pjR r (h:nat->R) be b1 b2 : (forall i, (i<8)%nat -> h i = be*F xT i+b1*(c1 i 0%nat)+b2*(c1 i 1%nat)) -> pj R Rminus Rmult fcR e r h = b1*cxB r 0%nat+b2*cxB r 1%nat /\ pa R Rplus Rminus Rmult fcR e r h = b1*cxD r 0%nat+b2*cxD r 1%nat.
Proof. intro H. destruct FacT as [f4 [f5 [f6 f7]]]. assert (Z: F xT 0%nat = 0 /\ F xT 1%nat = 0 /\ F xT 2%nat = 0 /\ F xT 3%nat = 0) by (cbn [F]; rewrite !RxT by lia; auto). destruct Z as [z0 [z1 [z2 z3]]]. unfold cxB,cxD,nB,nD. destruct r as [|r]; unfold pj,pa,jt0; change (fcR (-1)%Z (e 12%nat)) with (-1*xT 1%nat); rewrite !H by lia; rewrite ?z0,?z1,?z2,?z3,?f4,?f5,?f6,?f7; split; ring. Qed.
End Red.
