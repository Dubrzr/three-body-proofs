(* Developpements d'ordre 3 encadres, et regles de calcul. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Orb2 Geo2 Nomb2 Exist2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Fin3. Import ListNotations. Open Scope R_scope.
Definition rj (a:jt) (b:bj) := inb (j0 a) (c0_ b) /\ inb (j1 a) (c1_ b) /\ inb (j2 a) (c2_ b) /\ inb (j3 a) (c3_ b).
Lemma b_dot3 x1 x2 x3 y1 y2 y3 a1 a2 a3 c1 c2 c3 : inb x1 a1 -> inb x2 a2 -> inb x3 a3 -> inb y1 c1 -> inb y2 c2 -> inb y3 c3 -> inb (x1*y1+x2*y2+x3*y3) (dot P Sc [a1;a2;a3] [c1;c2;c3]).
Proof. intros. eapply inb_eq; [|apply (b_dot [x1;x2;x3] [y1;y2;y3]); f2]. cbn. ring. Qed.
Lemma rj_ad a b x y : rj a x -> rj b y -> rj (jad a b) (adb x y). Proof. intros [? [? [? ?]]] [? [? [? ?]]]. (split; [|split; [|split]]); cbn [jad adb j0 j1 j2 j3 c0_ c1_ c2_ c3_]; now apply b_plus. Qed.
Lemma rj_su a b x y : rj a x -> rj b y -> rj (jsu a b) (sub x y). Proof. intros [? [? [? ?]]] [? [? [? ?]]]. (split; [|split; [|split]]); cbn [jsu sub j0 j1 j2 j3 c0_ c1_ c2_ c3_]; now apply b_moins. Qed.
Lemma rj_mu a b x y : rj a x -> rj b y -> rj (jmu a b) (mub x y).
Proof. intros [a0 [a1 [a2 a3]]] [b0 [b1 [b2 b3]]]. (split; [|split; [|split]]); cbn [jmu mub j0 j1 j2 j3 c0_ c1_ c2_ c3_]. now apply b_mul. now apply b_dot2. now apply b_dot3. now apply b_dot4. Qed.
Lemma rj_fa c a x : rj a x -> rj (jfa c a) (fb3 c x). Proof. intros [? [? [? ?]]]. (split; [|split; [|split]]); cbn [jfa fb3 j0 j1 j2 j3 c0_ c1_ c2_ c3_]; now apply b_fab. Qed.
Lemma fr_ok c d x b : (0<d)%Z -> inb x b -> inb (IZR c*x/IZR d) (fr c d b).
Proof. intros Hd H. pose proof (lin_ok P Sc HS HP 1%bigZ 0%bigZ (BigZ.of_Z c) x b (BigZ.of_Z d)) as Q. rewrite !BigZ.spec_of_Z in Q. eapply inb_eq; [|apply Q; auto; vm_compute; discriminate]. change (zz 1%bigZ) with 1%Z. change (zz 0%bigZ) with 0%Z. change (2^0)%Z with 1%Z. field. apply not_0_IZR. lia. Qed.
Definition jfr (c d:Z) (a:jt) := Jt (IZR c*j0 a/IZR d) (IZR c*j1 a/IZR d) (IZR c*j2 a/IZR d) (IZR c*j3 a/IZR d).
Lemma rj_fr c d a x : (0<d)%Z -> rj a x -> rj (jfr c d a) (frb c d x). Proof. intros Hd [? [? [? ?]]]. (split; [|split; [|split]]); cbn [jfr frb j0 j1 j2 j3 c0_ c1_ c2_ c3_]; now apply fr_ok. Qed.
Lemma rj_isb g a G x : inb g G -> rj a x -> rj (isj g a) (isb G x).
Proof. intros Hg [a0 [a1 [a2 a3]]]. unfold isb. cbv zeta. pose proof (b_mul _ _ _ _ Hg Hg) as g2. pose proof (fr_ok 1 2 _ _ eq_refl (b_mul _ _ _ _ g2 a1)) as A. pose proof (fr_ok 1 2 _ _ eq_refl (b_mul _ _ _ _ g2 a2)) as B. pose proof (fr_ok 1 2 _ _ eq_refl (b_mul _ _ _ _ g2 a3)) as C. pose proof (b_mul _ _ _ _ A A) as AA.
 (split; [|split; [|split]]); cbn [isj j0 j1 j2 j3 c0_ c1_ c2_ c3_].
 - exact Hg. - eapply inb_eq; [|exact (b_opp _ _ (b_mul _ _ _ _ Hg A))]. field.
 - eapply inb_eq; [|exact (b_mul _ _ _ _ Hg (b_moins _ _ _ _ (fr_ok 3 2 _ _ eq_refl AA) B))]. field.
 - eapply inb_eq; [|exact (b_mul _ _ _ _ Hg (b_moins _ _ _ _ (b_moins _ _ _ _ (b_fab 3 _ _ (b_mul _ _ _ _ A B)) C) (fr_ok 5 2 _ _ eq_refl (b_mul _ _ _ _ A AA))))]. field. Qed.
Lemma pos_ok_ x b : inb x b -> BigZ.ltb 0 (bm b-be b) = true -> 0<x.
Proof. intros H T. apply q_lt0 in T as [T _]. pose proof (inb_r _ _ H) as Q. unfold q in *. rewrite BigZ.spec_sub,minus_IZR in T. unfold Rdiv in *. rewrite Rmult_minus_distr_r in T. apply Rabs_le_between in Q. lra. Qed.
Lemma isq_ok a x y : rj a x -> isq x = Some y -> 0<j0 a /\ rj (isj (/sqrt (j0 a)) a) y.
Proof. intros H E. unfold isq in E. destruct (BigZ.ltb 0 (bm (c0_ x)-be (c0_ x))) eqn:E0; [|discriminate]. pose proof (pos_ok_ _ _ (proj1 H) E0) as P0. split; auto. destruct (racb (c0_ x)) as [h|] eqn:E1; [|discriminate]. destruct (divb uno h) as [g|] eqn:E2; [|discriminate]. injection E as <-. pose proof (b_rac _ _ _ (Rlt_le _ _ P0) (proj1 H) E1) as R1. destruct (b_div _ _ _ _ _ b_uno R1 E2) as [D _]. apply rj_isb; auto. eapply inb_eq; [|exact D]. unfold Rdiv. ring. Qed.
(* un programme, evalue sur des developpements *)
Lemma J3_opJ o : forall (e:R->env R) E, (forall i b, J3 (fun s => e s i b) (E i b)) -> forall b, J3 (fun s => opR o (e s) b) (opJ o E b).
Proof. intros e E H b. destruct o as [i j|i j|i j|i j|i j|c i]; cbn [opR opA opJ]; unfold opR,opJ; cbn [opA]; [apply J3_plus|apply J3_moins|apply J3_mult|apply J3_mult|apply J3_mult|]; try apply H. unfold facR. eapply J3_eq; [|apply J3_scal,H]. reflexivity. Qed.
Lemma J3_ev p : forall (e:R->env R) E, (forall i b, J3 (fun s => e s i b) (E i b)) -> forall i b, J3 (fun s => evR p (e s) i b) (evJ p E i b).
Proof. induction p as [|o p IH]; intros e E H i b. apply H. unfold evR,evJ. cbn [ev]. apply (IH (fun s => cs (opR o (e s)) (e s)) (cs (opJ o E) E)). intros [|j] b'; cbn [cs]. now apply (J3_opJ o). apply H. Qed.
Lemma rj_op o E B : (forall i b, rj (E i b) (B i b)) -> forall b, rj (opJ o E b) (opA bj adb sub mub fb3 o B b).
Proof. intros H b. unfold opJ. destruct o; cbn [opA]; [apply rj_ad|apply rj_su|apply rj_mu|apply rj_mu|apply rj_mu|apply rj_fa]; apply H. Qed.
Lemma rj_ev p : forall E B, (forall i b, rj (E i b) (B i b)) -> forall i b, rj (evJ p E i b) (evB p B i b).
Proof. induction p as [|o p IH]; intros E B H i b. apply H. unfold evJ,evB. cbn [ev]. apply (IH (cs (opJ o E) E) (cs (opA bj adb sub mub fb3 o B) B)). intros [|j] b'; cbn [cs]. now apply rj_op. apply H. Qed.
