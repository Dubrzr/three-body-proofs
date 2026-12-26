(* Justesse des calculs de Loc.v, premiere partie : constantes, produits, inverse. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Compte Repere Pasok Depart Loc. Import ListNotations. Open Scope R_scope.
Definition rq (q:Z*Z) := IZR (fst q)/IZR (snd q).
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X). Notation val := (Poly.val X n).
Let d_ad := Poly2.d_ad X (n:=n). Let d_su := Poly2.d_su X (n:=n). Let d_sc := Poly2.d_sc X (n:=n). Let d_dot := Poly2.d_dot X HX (n:=n). Let d_tro := Poly2.d_tro X HX (n:=n). Let d_elar := Poly2.d_elar X (n:=n). Let d_cst := Poly2.d_cst X (n:=n). Let d_00 := Poly2.d_00 X (n:=n). Let d_fin := Poly2.d_fin X (n:=n). Let d_eq := Poly2.d_eq X (n:=n).
Let d_un := Depart.d_un X (n:=n). Let ma_ok := Pasok.ma_ok X HX (n:=n). Let d_exact := Depart.d_exact X (n:=n).
Lemma d_crat q : (0<snd q)%Z -> dans (rq q) (crat q).
Proof. intro Hb. destruct q as [a b]. cbn [fst snd] in *. unfold crat,rq. cbn [fst snd]. set (c := (BigZ.shiftl (BigZ.of_Z a) P/BigZ.of_Z b)%bigZ). apply (d_elar (iz c/u1)). apply d_cst. pose proof u1p as U.
 assert (E: (zz c = a*2^zz P/b)%Z). { unfold c. rewrite BigZ.spec_div,!BigZ.spec_of_Z. rewrite shl by (rewrite P56; lia). now rewrite BigZ.spec_of_Z. }
 replace (Rabs (IZR a/IZR b-iz c/u1)*u1) with (Rabs (IZR a*u1/IZR b-iz c)). 2:{ rewrite <- (Rabs_right u1) at 3 by lra. rewrite <- Rabs_mult. f_equal. field. split. lra. apply not_0_IZR. lia. }
 change (iz 1%bigZ) with 1. rewrite E. pose proof (Z.div_mod (a*2^zz P) b ltac:(lia)) as D. pose proof (Z.mod_pos_bound (a*2^zz P) b Hb) as M. set (q := (a*2^zz P/b)%Z) in *. set (r := ((a*2^zz P) mod b)%Z) in *.
 assert (Hb': 0<IZR b) by (apply IZR_lt; auto). assert (E2: IZR a*u1 = IZR b*IZR q+IZR r). { unfold Num.un. rewrite <- !mult_IZR,<- plus_IZR. f_equal. exact D. }
 rewrite E2. replace ((IZR b*IZR q+IZR r)/IZR b-IZR q) with (IZR r/IZR b) by (field; lra). destruct M as [M1 M2]. apply IZR_le in M1. apply IZR_lt in M2. rewrite Rabs_right. apply Rmult_le_reg_r with (IZR b); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. apply Rle_ge. unfold Rdiv. apply Rmult_le_pos; auto. now apply Rlt_le,Rinv_0_lt_compat. Qed.
Lemma d_mu D x y a b : dans x a -> dans y b -> dans (x*y) (mu D a b).
Proof. intros. unfold mu. replace (x*y) with (Gen3.sp [x] [y]) by (cbn; ring). apply d_dot; auto. Qed.
Lemma d_cm D q x a : (0<snd q)%Z -> dans x a -> dans (rq q*x) (cm D q a).
Proof. intros. unfold cm. replace (rq q*x) with (Gen3.sp [x] [rq q]) by (cbn; ring). apply d_dot; auto. constructor; auto. now apply d_crat. Qed.
Lemma d_sc' c x y a : dans x a -> y = iz c*x -> dans y (tsc c a). Proof. intros H ->. now apply d_sc. Qed.
Lemma d_dot2 D x1 x2 y1 y2 a1 a2 b1 b2 : dans x1 a1 -> dans x2 a2 -> dans y1 b1 -> dans y2 b2 -> dans (x1*y1+x2*y2) (tdot D [a1;a2] [b1;b2]).
Proof. intros. replace (x1*y1+x2*y2) with (Gen3.sp [x1;x2] [y1;y2]) by (cbn; ring). apply d_dot; auto. Qed.
Lemma d_dot3 D x1 x2 x3 y1 y2 y3 a1 a2 a3 b1 b2 b3 : dans x1 a1 -> dans x2 a2 -> dans x3 a3 -> dans y1 b1 -> dans y2 b2 -> dans y3 b3 -> dans (x1*y1+x2*y2+x3*y3) (tdot D [a1;a2;a3] [b1;b2;b3]).
Proof. intros. replace (x1*y1+x2*y2+x3*y3) with (Gen3.sp [x1;x2;x3] [y1;y2;y3]) by (cbn; ring). apply d_dot; auto. Qed.
Lemma newtD_ok D (a:tm n) : forall k (b:tm n), coh b -> er b = 0%bigZ -> coh (newtD D k a b) /\ er (newtD D k a b) = 0%bigZ.
Proof. induction k as [|k IH]; intros b C E; cbn [newtD]; auto. apply IH; [apply fin_coh|reflexivity]. Qed.
Lemma invD_ok D x a Y : dans x a -> invD D a = Some Y -> x<>0 /\ dans (/x) Y.
Proof. intros Ha E. unfold invD in E. cbv zeta in E. set (Y0 := newtD D 3 a (cst (BigZ.shiftl Un P/c0 a))) in *. destruct (newtD_ok D a 3 (cst (BigZ.shiftl Un P/c0 a)) (fin_coh _ _) eq_refl) as [C0 E0]. fold Y0 in C0,E0. clearbody Y0.
 pose proof (d_exact Y0 C0 E0) as HY. set (y := val (co Y0)/u1) in *. set (r := ma (tsu (cst Un) (tdot D [a] [Y0]))) in *. destruct (BigZ.leb (2*r) Un) eqn:R1; [|discriminate]. apply some_inj in E. subst Y. apply zle in R1. rewrite zmul,Un_ok in R1. change (iz 2%bigZ) with 2 in R1. pose proof u1p as U.
 pose proof (ma_ok _ _ (d_su _ _ _ _ d_un (d_mu D _ _ _ _ Ha HY))) as K. unfold mu in K. fold r in K. assert (K2: Rabs (1-x*y)<=1/2). { apply Rmult_le_reg_r with u1; auto. lra. } apply Rabs_le_between in K2. assert (P0: 1/2<=x*y) by lra.
 assert (nx: x<>0) by (intro Z; rewrite Z,Rmult_0_l in P0; lra). split; auto. apply (d_elar y); auto. assert (ny: y<>0) by (intro Z; rewrite Z,Rmult_0_r in P0; lra). replace (/x-y) with (y*(1-x*y)*/(x*y)) by (field; auto). rewrite !Rabs_mult. pose proof (ma_ok _ _ HY) as K3. pose proof (mulu_ok (ma Y0) r) as K4. rewrite zadd,zmul. change (iz 2%bigZ) with 2. change (iz 1%bigZ) with 1.
 assert (K5: Rabs (/(x*y))<=2). { rewrite Rabs_right by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). apply Rmult_le_reg_r with (x*y). lra. rewrite Rinv_l by lra. lra. }
 pose proof (Rabs_pos y) as p1. pose proof (Rabs_pos (1-x*y)) as p2. set (a1 := Rabs y) in *. set (b := Rabs (1-x*y)) in *. set (d := Rabs (/(x*y))) in *. set (A := iz (ma Y0)) in *. set (B := iz r) in *. set (M := iz (mulu (ma Y0) r)) in *.
 assert (K6: (a1*u1)*(b*u1)<=A*B) by (apply Rmult_le_compat; auto; nra). assert (K7: a1*b*u1<=M). { apply Rmult_le_reg_r with u1; auto. nra. } assert (0<=a1*b*u1) by (apply Rmult_le_pos; [now apply Rmult_le_pos|lra]). replace (a1*b*d*u1) with (a1*b*u1*d) by ring. apply Rle_trans with (a1*b*u1*2). apply Rmult_le_compat_l; auto. lra. Qed.
(* triplets *)
Definition d3 (x1 x2 x3:R) (t:Loc.t3 (n:=n)) := let '(a,b,c) := t in dans x1 a /\ dans x2 b /\ dans x3 c.
Lemma d_moy D x1 x2 x3 t : d3 x1 x2 x3 t -> dans ((x1+x2+x3)/3) (moy D t).
Proof. destruct t as [[a b] c]. intros [H1 [H2 H3]]. unfold moy,so. eapply d_eq. apply d_cm. reflexivity. apply d_ad. apply d_ad; eassumption. eassumption. unfold rq. cbn [fst snd]. field. Qed.
Lemma d_u16 z : dans (IZR z/65536) (cst (u16 z)).
Proof. eapply d_eq; [apply d_cst|]. unfold u16. rewrite shl by (rewrite BigZ.spec_sub,P56; cbv; discriminate). rewrite BigZ.spec_of_Z,BigZ.spec_sub. unfold Num.un. rewrite !P56. change (2^(56-zz 16%bigZ))%Z with (2^40)%Z. change (2^56)%Z with (65536*2^40)%Z. rewrite !mult_IZR. assert (N: IZR (2^40)<>0) by (apply not_0_IZR; discriminate). field. auto. Qed.
Lemma iz_u16 z : iz (u16 z) = IZR z/65536*u1.
Proof. unfold u16. rewrite shl by (rewrite BigZ.spec_sub,P56; cbv; discriminate). rewrite BigZ.spec_of_Z,BigZ.spec_sub. unfold Num.un. rewrite !P56. change (2^(56-zz 16%bigZ))%Z with (2^40)%Z. change (2^56)%Z with (65536*2^40)%Z. rewrite !mult_IZR. field. Qed.
Lemma sup_ok x T : dans x T -> x*u1<=iz (sup T).
Proof. intros [C H]. pose proof (Poly2.c0_ok X HX T C) as K. unfold sup. rewrite !zadd,zsub,zabs. apply Rabs_le_between in H,K. lra. Qed.
End Uv.
