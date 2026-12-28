(* Justesse, premiere partie : les encadrements des developpements au debut d'un pas, et ce que donnent les deux calculs. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Orb2 Geo2 Nomb2 Exist2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3. Import ListNotations. Open Scope R_scope.
Lemma half_ok c x b : inb x b -> inb (IZR c*x/2) (half c b).
Proof. intro H. pose proof (lin_ok P Sc HS HP 1%bigZ 0%bigZ (BigZ.of_Z c) x b 2%bigZ ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate) ltac:(vm_compute; reflexivity) H) as Q. rewrite BigZ.spec_of_Z in Q. eapply inb_eq; [|exact Q]. change (zz 1%bigZ) with 1%Z. change (zz 0%bigZ) with 0%Z. change (zz 2%bigZ) with 2%Z. change (2^0)%Z with 1%Z. field. Qed.
Lemma b_fab c x b : inb x b -> inb (IZR c*x) (fab Sc c b). Proof. apply i_fa; [exact HS|exact HP]. Qed.
Ltac f2 := repeat (apply Forall2_cons; [assumption|]); apply Forall2_nil.
Lemma b_dot2 x y u v a b c d : inb x a -> inb y b -> inb u c -> inb v d -> inb (x*u+y*v) (dot P Sc [a;b] [c;d]).
Proof. intros. eapply inb_eq; [|apply (b_dot [x;y] [u;v]); f2]. cbn. ring. Qed.
Lemma b_dot4 x1 x2 x3 x4 y1 y2 y3 y4 a1 a2 a3 a4 c1 c2 c3 c4 : inb x1 a1 -> inb x2 a2 -> inb x3 a3 -> inb x4 a4 -> inb y1 c1 -> inb y2 c2 -> inb y3 c3 -> inb y4 c4 -> inb (x1*y1+x2*y2+x3*y3+x4*y4) (dot P Sc [a1;a2;a3;a4] [c1;c2;c3;c4]).
Proof. intros. eapply inb_eq; [|apply (b_dot [x1;x2;x3;x4] [y1;y2;y3;y4]); f2]. cbn. ring. Qed.
(* le developpement de q.q pour une position q = (a,b) *)
Definition nj (a b:jt) : jt := jad (jmu a a) (jmu b b).
Definition inJ (a:jt) (b1 b2 b3:bo) := inb (j1 a) b1 /\ inb (j2 a) b2 /\ inb (j3 a) b3.
Lemma gj_ok g a b G A0 B0_ A1 B1 A2 B2 A3 B3 : inb g G -> inb (j0 a) A0 -> inJ a A1 A2 A3 -> inb (j0 b) B0_ -> inJ b B1 B2 B3 -> let '(u1,u2,u3) := gj G A0 B0_ A1 B1 A2 B2 A3 B3 in inJ (isj g (nj a b)) u1 u2 u3.
Proof. intros Hg Ha0 [Ha1 [Ha2 Ha3]] Hb0 [Hb1 [Hb2 Hb3]]. unfold gj. cbv zeta. pose proof (b_mul _ _ _ _ Hg Hg) as g2. pose proof (b_mul _ _ _ _ g2 (b_dot2 _ _ _ _ _ _ _ _ Ha0 Hb0 Ha1 Hb1)) as Aa.
 pose proof (b_mul _ _ _ _ g2 (b_plus _ _ _ _ (b_fab 2 _ _ (b_dot2 _ _ _ _ _ _ _ _ Ha0 Hb0 Ha2 Hb2)) (b_dot2 _ _ _ _ _ _ _ _ Ha1 Hb1 Ha1 Hb1))) as Bb. pose proof (b_mul _ _ _ _ g2 (b_dot4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha0 Hb0 Ha1 Hb1 Ha3 Hb3 Ha2 Hb2)) as Cc. pose proof (b_mul _ _ _ _ Aa Aa) as AA.
 split; [|split].
 - eapply inb_eq; [|exact (b_opp _ _ (b_mul _ _ _ _ Hg Aa))]. unfold isj,nj,jad,jmu. cbn [j0 j1 j2 j3]. field.
 - eapply inb_eq; [|exact (b_mul _ _ _ _ Hg (half_ok 1 _ _ (b_moins _ _ _ _ (b_fab 3 _ _ AA) Bb)))]. unfold isj,nj,jad,jmu. cbn [j0 j1 j2 j3]. field.
 - eapply inb_eq; [|exact (b_mul _ _ _ _ Hg (half_ok 1 _ _ (b_moins _ _ _ _ (b_fab 3 _ _ (b_mul _ _ _ _ Aa Bb)) (b_plus _ _ _ _ (b_fab 2 _ _ Cc) (b_fab 5 _ _ (b_mul _ _ _ _ Aa AA))))))]. unfold isj,nj,jad,jmu. cbn [j0 j1 j2 j3]. field. Qed.
(* les onze developpements *)
Section CJ.
Variables x a b c : vec.
Definition e8J (i:nat) : jt := Jt (x i) (a i) (b i) (c i).
Definition cj (i:nat) : jt := match i with
 | 8 => isj (/sqrt (r3 x)) (nj (e8J 0) (e8J 1)) | 9 => isj (/sqrt (r2 x)) (nj (e8J 2) (e8J 3))
 | 10 => isj (/sqrt (r1 x)) (nj (jad (e8J 0) (e8J 2)) (jad (e8J 1) (e8J 3))) | _ => e8J i end%nat.
Lemma cj_lt i : (i<8)%nat -> cj i = e8J i. Proof. intro H. cas i 8%nat; try lia; reflexivity. Qed.
Lemma cj0 i : (i<11)%nat -> j0 (cj i) = full x i. Proof. intro H. cas i 11%nat; try lia; reflexivity. Qed.
Theorem cj_J3 (z:R->vec) : net x -> (forall i, (i<8)%nat -> J3 (fun s => z s i) (e8J i)) -> forall i, (i<11)%nat -> J3 (fun s => full (z s) i) (cj i).
Proof. intros [N3 [N2 N1]] H i Hi. destruct (Nat.lt_ge_cases i 8) as [h|h]. { rewrite cj_lt by auto. apply (J3_ext' (fun s => z s i)). intro s. now rewrite full_lt. now apply H. }
 assert (Q: forall u v, J3 (fun s => z s u) (e8J u) -> J3 (fun s => z s v) (e8J v) -> J3 (fun s => z s u*z s u+z s v*z s v) (nj (e8J u) (e8J v))) by (intros u v Hu Hv; apply J3_plus; now apply J3_mult).
 pose proof (H 0%nat ltac:(lia)) as H0. pose proof (H 1%nat ltac:(lia)) as H1. pose proof (H 2%nat ltac:(lia)) as H2. pose proof (H 3%nat ltac:(lia)) as H3.
 cas i 11%nat; try lia; cbn [cj full].
 - pose proof (J3_isq _ _ (Q 0%nat 1%nat H0 H1)) as Z. replace (j0 (nj (e8J 0) (e8J 1))) with (r3 x) in Z by reflexivity. exact (Z N3).
 - pose proof (J3_isq _ _ (Q 2%nat 3%nat H2 H3)) as Z. replace (j0 (nj (e8J 2) (e8J 3))) with (r2 x) in Z by reflexivity. exact (Z N2).
 - pose proof (J3_plus _ _ _ _ H0 H2) as K1. pose proof (J3_plus _ _ _ _ H1 H3) as K2. pose proof (J3_isq _ _ (J3_plus _ _ _ _ (J3_mult _ _ _ _ K1 K1) (J3_mult _ _ _ _ K2 K2))) as Z. exact (Z N1). Qed.
End CJ.
Lemma cj1_ext x a b c i : net x -> (i<11)%nat -> j1 (cj x a b c i) = ext x x a i.
Proof. intros [N3 [N2 N1]] H. destruct (Nat.lt_ge_cases i 8) as [h|h]. rewrite cj_lt,ext_lt by auto. reflexivity. pose proof (Rinv_0_lt_compat _ (sqrt_lt_R0 _ N3)) as g3. pose proof (Rinv_0_lt_compat _ (sqrt_lt_R0 _ N2)) as g2. pose proof (Rinv_0_lt_compat _ (sqrt_lt_R0 _ N1)) as g1.
 cas i 11%nat; try lia; cbn [cj ext full]; unfold isj,nj,jad,jmu,e8J,pen,X1,Y1; cbn [j0 j1 j2 j3]; revert g1 g2 g3; generalize (/sqrt (r3 x)) as u3; generalize (/sqrt (r2 x)) as u2; generalize (/sqrt (r1 x)) as u1; intros u1 u2 u3 g1 g2 g3; field; lra. Qed.
Lemma cj2_lin x a b c i : net x -> (i<11)%nat -> j2 (cj x a b c i) = ext x x b i+j2 (cj x a o_ o_ i).
Proof. intros [N3 [N2 N1]] H. destruct (Nat.lt_ge_cases i 8) as [h|h]. rewrite !cj_lt,ext_lt by auto. unfold e8J,o_; cbn [j2]. ring. pose proof (Rinv_0_lt_compat _ (sqrt_lt_R0 _ N3)) as g3. pose proof (Rinv_0_lt_compat _ (sqrt_lt_R0 _ N2)) as g2. pose proof (Rinv_0_lt_compat _ (sqrt_lt_R0 _ N1)) as g1.
 cas i 11%nat; try lia; cbn [cj ext full]; unfold isj,nj,jad,jmu,e8J,pen,X1,Y1,o_; cbn [j0 j1 j2 j3]; revert g1 g2 g3; generalize (/sqrt (r3 x)) as u3; generalize (/sqrt (r2 x)) as u2; generalize (/sqrt (r1 x)) as u1; intros u1 u2 u3 g1 g2 g3; field; lra. Qed.
Lemma cj3_lin x a b c i : net x -> (i<11)%nat -> j3 (cj x a b c i) = ext x x c i+j3 (cj x a b o_ i).
Proof. intros [N3 [N2 N1]] H. destruct (Nat.lt_ge_cases i 8) as [h|h]. rewrite !cj_lt,ext_lt by auto. unfold e8J,o_; cbn [j3]. ring. pose proof (Rinv_0_lt_compat _ (sqrt_lt_R0 _ N3)) as g3. pose proof (Rinv_0_lt_compat _ (sqrt_lt_R0 _ N2)) as g2. pose proof (Rinv_0_lt_compat _ (sqrt_lt_R0 _ N1)) as g1.
 cas i 11%nat; try lia; cbn [cj ext full]; unfold isj,nj,jad,jmu,e8J,pen,X1,Y1,o_; cbn [j0 j1 j2 j3]; revert g1 g2 g3; generalize (/sqrt (r3 x)) as u3; generalize (/sqrt (r2 x)) as u2; generalize (/sqrt (r1 x)) as u1; intros u1 u2 u3 g1 g2 g3; field; lra. Qed.
Lemma cj_indep x a b b' c c' i : (i<11)%nat -> j1 (cj x a b c i) = j1 (cj x a b' c' i) /\ j2 (cj x a b c i) = j2 (cj x a b c' i). Proof. intro H. split; cas i 11%nat; try lia; reflexivity. Qed.
