(* Les cases dyadiques du carre des departs : 1 - V dans [i, i+1]/2^a, T dans [j, j+1]/2^b. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Poly Pas Compte Depart Case. Import ListNotations. Open Scope R_scope.
Definition p55 (a:Z) : BigZ.t := BigZ.shiftl 1 (BigZ.of_Z (55-a)).
Definition cv (i a j b:Z) (ar:arbre 2) : bool := cellv (Un-BigZ.of_Z (2*i+1)*p55 a)%bigZ (p55 a) (BigZ.of_Z (2*j+1)*p55 b)%bigZ (p55 b) ar.
Lemma cv_eq i a j b ar : cv i a j b ar = cellv (Un-BigZ.of_Z (2*i+1)*p55 a)%bigZ (p55 a) (BigZ.of_Z (2*j+1)*p55 b)%bigZ (p55 b) ar.
Proof. unfold cv. exact eq_refl. Qed.
Definition d2 (i a:Z) := IZR i/IZR (2^a).
Definition Ce (i a j b:Z) : Prop := TUBE -> forall V T, 0<V -> 0<T -> d2 i a<=1-V<=d2 (i+1) a -> d2 j b<=T<=d2 (j+1) b -> Conc V T.
Lemma p2p a : (0<=a)%Z -> 0<IZR (2^a). Proof. intro H. apply IZR_lt. apply Z.pow_pos_nonneg; lia. Qed.
Lemma pow_dec a : (0<=a<=55)%Z -> (2^(55-a)*(2*2^a) = 2^zz P)%Z.
Proof. intro H. rewrite <- Z.pow_succ_r by lia. rewrite <- Z.pow_add_r by lia. rewrite P56. f_equal. lia. Qed.
Lemma u1_dec a : (0<=a<=55)%Z -> IZR (2^(55-a))*(2*IZR (2^a)) = u1.
Proof. intro H. unfold Num.un. rewrite <- (pow_dec a H),!mult_IZR. reflexivity. Qed.
Lemma p55_z a : (0<=a<=55)%Z -> zz (p55 a) = (2^(55-a))%Z.
Proof. intro H. unfold p55. rewrite shl by (rewrite BigZ.spec_of_Z; lia). rewrite BigZ.spec_of_Z. change (zz 1%bigZ) with 1%Z. now rewrite Z.mul_1_l. Qed.
Lemma p55_ok a : (0<=a<=55)%Z -> iz (p55 a) = u1/(2*IZR (2^a)).
Proof. intro H. rewrite <- (u1_dec a H). change (iz (p55 a)) with (IZR (zz (p55 a))). rewrite (p55_z a H). field. pose proof (p2p a ltac:(lia)). lra. Qed.
Lemma ce_ok i a j b ar : (Z.leb 0 a && Z.leb a 55 && Z.leb 0 b && Z.leb b 55) = true -> cv i a j b ar = true -> Ce i a j b.
Proof. intros H E HT V T V0 T0 [H1 H2] [H3 H4]. rewrite !andb_true_iff,!Z.leb_le in H. destruct H as [[[a0 a1] b0] b1]. pose proof (p2p a a0) as Pa. pose proof (p2p b b0) as Pb. pose proof u1p as U. unfold d2 in *.
 set (A := IZR (2^a)) in *. set (B := IZR (2^b)) in *. set (x0 := 2*A*(V-1)+(2*IZR i+1)). set (x1 := 2*B*T-(2*IZR j+1)). set (X := fun n:nat => match n with O => x0 | S O => x1 | _ => 0 end).
 assert (Ka: forall c, IZR c/A*A = IZR c) by (intro c; field; lra). assert (Kb: forall c, IZR c/B*B = IZR c) by (intro c; field; lra).
 assert (Q1: IZR i<=(1-V)*A) by (rewrite <- (Ka i); apply Rmult_le_compat_r; lra). assert (Q2: (1-V)*A<=IZR i+1) by (rewrite <- plus_IZR,<- (Ka (i+1)%Z); apply Rmult_le_compat_r; lra). assert (Q3: IZR j<=T*B) by (rewrite <- (Kb j); apply Rmult_le_compat_r; lra). assert (Q4: T*B<=IZR j+1) by (rewrite <- plus_IZR,<- (Kb (j+1)%Z); apply Rmult_le_compat_r; lra).
 assert (HX: forall n, Rabs (X n)<=1). { intros [|[|n]]; cbn [X]; [unfold x0|unfold x1|rewrite Rabs_R0; lra]; apply Rabs_le; lra. }
 rewrite cv_eq in E. pose proof (cell_ok (Un-BigZ.of_Z (2*i+1)*p55 a)%bigZ (p55 a) (BigZ.of_Z (2*j+1)*p55 b)%bigZ (p55 b) ar X HT HX E) as K. cbv zeta in K. replace ((iz (Un-BigZ.of_Z (2*i+1)*p55 a)%bigZ+iz (p55 a)*X 0%nat)/u1) with V in K. replace ((iz (BigZ.of_Z (2*j+1)*p55 b)%bigZ+iz (p55 b)*X 1%nat)/u1) with T in K. now apply K.
 - rewrite zmul,p55_ok,BigZ.spec_of_Z,plus_IZR,mult_IZR by lia. cbn [X]. unfold x1. fold B. field. lra.
 - rewrite zsub,zmul,p55_ok,Un_ok,BigZ.spec_of_Z,plus_IZR,mult_IZR by lia. cbn [X]. unfold x0. fold A. field. lra. Qed.
Lemma d2_d i a : (0<=a)%Z -> d2 (2*i) (a+1) = d2 i a. Proof. intro H. unfold d2. replace (a+1)%Z with (Z.succ a) by lia. rewrite Z.pow_succ_r,!mult_IZR by lia. pose proof (p2p a H). field. lra. Qed.
Lemma ce_a i a j b : (Z.leb 0 a = true) -> Ce (2*i) (a+1) j b -> Ce (2*i+1) (a+1) j b -> Ce i a j b.
Proof. intros Ha H K HT V T V0 T0 [H1 H2] H3. apply Z.leb_le in Ha. destruct (Rle_dec (1-V) (d2 (2*i+1) (a+1))) as [L|L]; [apply H|apply K]; auto. rewrite d2_d by auto. split; auto. replace (2*i+1+1)%Z with (2*(i+1))%Z by ring. rewrite d2_d by auto. split; lra. Qed.
Lemma ce_b i a j b : (Z.leb 0 b = true) -> Ce i a (2*j) (b+1) -> Ce i a (2*j+1) (b+1) -> Ce i a j b.
Proof. intros Hb H K HT V T V0 T0 H3 [H1 H2]. apply Z.leb_le in Hb. destruct (Rle_dec T (d2 (2*j+1) (b+1))) as [L|L]; [apply H|apply K]; auto. rewrite d2_d by auto. split; auto. replace (2*j+1+1)%Z with (2*(j+1))%Z by ring. rewrite d2_d by auto. split; lra. Qed.
Theorem carre : TUBE -> Ce 0 0 0 0 -> forall V T, 0<V<=1 -> 0<T<=1 -> Conc V T.
Proof. intros HT H V T HV HTt. apply H; auto; try lra; unfold d2; change (2^0)%Z with 1%Z; change (0+1)%Z with 1%Z; lra. Qed.
