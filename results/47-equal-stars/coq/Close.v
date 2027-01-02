(* Eight equal masses : if the first trace is not negative, all distances are at least 0.95. *)
From Coq Require Import Reals ZArith Lra Lia Arith Bool List.
Import ListNotations.
Require Import Taylor Tri Sums Plane Waves Pairs Small Ten.
Open Scope R_scope.
Open Scope Z_scope.
Definition cp_lin : list (Z*Z*uf) := [(1,600,Po [36;60;25]); (373309,6000000,Po [1]); (-335779,15000000,Po [(-2375);1860;(-1302);1952;(-2835);1369;17])].
Definition cp_quad : list term := [(-335779,300000000000,Po [(-2375);1860;(-1302);1952;(-2835);1369;17],Po [(-2375);1860;(-1302);1952;(-2835);1369;17]);
  (-32071,1200000000000,Po [468;418;(-4685);3742;5955;(-10000);4000],Po [468;418;(-4685);3742;5955;(-10000);4000]);
  (-52843,3000000000000,Po [2034;7133;(-6357);8560;(-10000);4911;104],Po [2034;7133;(-6357);8560;(-10000);4911;104]);
  (-95171,15000000000000,Po [41;2426;(-1432);(-9124);10000;3384;(-5061)],Po [41;2426;(-1432);(-9124);10000;3384;(-5061)]);
  (-51431,7500000000000,Po [(-1344);(-261);708;(-1904);10000;(-8887);1552],Po [(-1344);(-261);708;(-1904);10000;(-8887);1552]);
  (-761,300000000000,Po [224;(-1539);(-3893);6835;4417;(-10000);3523],Po [224;(-1539);(-3893);6835;4417;(-10000);3523]);
  (-242041,6000000000000,Po [358;(-212);150;(-3946);315;10000;(-6691)],Po [358;(-212);150;(-3946);315;10000;(-6691)]);
  (-171319,15000000000000,Po [(-733);(-456);3323;1235;(-10000);7737;(-919)],Po [(-733);(-456);3323;1235;(-10000);7737;(-919)]);
  (-72819,2000000000000,Po [102;(-102);(-1349);4991;(-231);(-10000);6599],Po [102;(-102);(-1349);4991;(-231);(-10000);6599]);
  (-69193,200000000000000,Po [(-3706);3578;7164;1701;(-10000);(-6480);8835],Po [(-3706);3578;7164;1701;(-10000);(-6480);8835]);
  (-21021,10000000000000,Po [(-130);609;234;(-7791);5592;10000;(-8318)],Po [(-130);609;234;(-7791);5592;10000;(-8318)]);
  (-19517,7500000000000,Po [705;(-1366);(-1472);(-1928);974;10000;(-7456)],Po [705;(-1366);(-1472);(-1928);974;10000;(-7456)]);
  (-215189,300000000000000,Po [(-321);1367;767;(-8054);5346;10000;(-9073)],Po [(-321);1367;767;(-8054);5346;10000;(-9073)]);
  (-103491,20000000000000,Po [(-2);368;(-317);(-8992);10000;7270;(-8390)],Po [(-2);368;(-317);(-8992);10000;7270;(-8390)]);
  (-141233,60000000000000,Po [63;(-348);(-900);10000;(-9049);(-7845);8163],Po [63;(-348);(-900);10000;(-9049);(-7845);8163]);
  (-1,6000000,EE,Po [(-1100663);(-5339497);6228197;(-10506610);10722050;(-2881120);(-1546569)])].
Definition cp_kt : list (list term) := [
  [(335779,50000000000,Po [(-2375);1860;(-1302);1952;(-2835);1369;17],Po [(-2375);1860;(-1302);1952;(-2835);1369;17])];
  [(32071,200000000000,Po [468;418;(-4685);3742;5955;(-10000);4000],Po [468;418;(-4685);3742;5955;(-10000);4000]); (52843,500000000000,Po [2034;7133;(-6357);8560;(-10000);4911;104],Po [2034;7133;(-6357);8560;(-10000);4911;104]); (1,2000000,EE,Po [(-1100663);(-5339497);6228197;(-10506610);10722050;(-2881120);(-1546569)]); (1,2000000,Po [(-1100663);(-5339497);6228197;(-10506610);10722050;(-2881120);(-1546569)],EE)];
  [(95171,2500000000000,Po [41;2426;(-1432);(-9124);10000;3384;(-5061)],Po [41;2426;(-1432);(-9124);10000;3384;(-5061)]); (51431,1250000000000,Po [(-1344);(-261);708;(-1904);10000;(-8887);1552],Po [(-1344);(-261);708;(-1904);10000;(-8887);1552])];
  [(761,50000000000,Po [224;(-1539);(-3893);6835;4417;(-10000);3523],Po [224;(-1539);(-3893);6835;4417;(-10000);3523]); (242041,1000000000000,Po [358;(-212);150;(-3946);315;10000;(-6691)],Po [358;(-212);150;(-3946);315;10000;(-6691)]); (171319,2500000000000,Po [(-733);(-456);3323;1235;(-10000);7737;(-919)],Po [(-733);(-456);3323;1235;(-10000);7737;(-919)])];
  [(218457,1000000000000,Po [102;(-102);(-1349);4991;(-231);(-10000);6599],Po [102;(-102);(-1349);4991;(-231);(-10000);6599]); (207579,100000000000000,Po [(-3706);3578;7164;1701;(-10000);(-6480);8835],Po [(-3706);3578;7164;1701;(-10000);(-6480);8835])];
  [(63063,5000000000000,Po [(-130);609;234;(-7791);5592;10000;(-8318)],Po [(-130);609;234;(-7791);5592;10000;(-8318)]); (19517,1250000000000,Po [705;(-1366);(-1472);(-1928);974;10000;(-7456)],Po [705;(-1366);(-1472);(-1928);974;10000;(-7456)])];
  [(215189,50000000000000,Po [(-321);1367;767;(-8054);5346;10000;(-9073)],Po [(-321);1367;767;(-8054);5346;10000;(-9073)]); (310473,10000000000000,Po [(-2);368;(-317);(-8992);10000;7270;(-8390)],Po [(-2);368;(-317);(-8992);10000;7270;(-8390)])];
  [(141233,10000000000000,Po [63;(-348);(-900);10000;(-9049);(-7845);8163],Po [63;(-348);(-900);10000;(-9049);(-7845);8163])]].
Definition cp_ps : Z := (-373309)%Z. Definition cp_qs : Z := 48000000%Z.
Definition cp_tau := (961525429,20000000)%Z.
Definition cp_tas := (963069039,20000000)%Z.
Definition cp_big := build 8 409600 cp_lin cp_quad cp_ps cp_qs cp_kt 12 389120 2416640.
Definition cp_sml := build 8 409600 cp_lin cp_quad cp_ps cp_qs cp_kt 7 356352 389120.
Open Scope R_scope.
Definition tg1 := fr (fst cp_tau) (snd cp_tau). Definition tg2 := fr (fst cp_tas) (snd cp_tas).
Definition all4 := let b := cp_big in let s := cp_sml in
  if run 80 tg2 s s s then if run 80 tg2 s s b then if run 80 tg2 s b b then run 80 tg1 b b b else false else false else false.
Lemma all4_ok : all4 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Ltac dens := repeat constructor; unfold okden; lia.
Lemma big_ok : okt 8 409600 cp_lin cp_quad cp_ps cp_qs cp_kt 389120 2416640 cp_big. Proof. apply build_ok; try reflexivity; dens. Qed.
Lemma sml_ok : okt 8 409600 cp_lin cp_quad cp_ps cp_qs cp_kt 356352 389120 cp_sml. Proof. apply build_ok; try reflexivity; dens. Qed.
Opaque run cp_big cp_sml.
Lemma four : run 80 tg2 cp_sml cp_sml cp_sml = true /\ run 80 tg2 cp_sml cp_sml cp_big = true /\ run 80 tg2 cp_sml cp_big cp_big = true /\ run 80 tg1 cp_big cp_big cp_big = true.
Proof.
assert (E := all4_ok). unfold all4 in E. cbv zeta in E. revert E.
case_eq (run 80 tg2 cp_sml cp_sml cp_sml); intros E1; [|intros K; discriminate K]. case_eq (run 80 tg2 cp_sml cp_sml cp_big); intros E2; [|intros K; discriminate K].
case_eq (run 80 tg2 cp_sml cp_big cp_big); intros E3; [|intros K; discriminate K]. intros E4. exact (conj eq_refl (conj eq_refl (conj eq_refl E4))).
Qed.
Lemma cp_sym : Forall (fun t => forall s s', sumK 8 t s s' = sumK 8 t s' s) cp_kt.
Proof. unfold cp_kt. repeat constructor; intros s s'; unfold sumK; cbn [fold_right tmR]; ring. Qed.
Notation EP := (EX 8 cp_lin cp_quad cp_ps cp_qs cp_kt).
Notation ta := (IZR (fst cp_tau)/IZR (snd cp_tau)). Notation ts := (IZR (fst cp_tas)/IZR (snd cp_tas)).
Lemma tg1_ok : has tg1 ta. Proof. apply has_fr. simpl. lra. Qed.
Lemma tg2_ok : has tg2 ts. Proof. apply has_fr. simpl. lra. Qed.
Lemma ta_ts : ta < ts. Proof. simpl. lra. Qed.
Definition rng s := 87/100 <= s < 590/100.
Lemma triP x y z : rng x -> rng y -> rng z -> z <= x+y -> x <= y+z -> y <= x+z -> ta < EP x y z /\ (x < 95/100 \/ y < 95/100 \/ z < 95/100 -> ts < EP x y z).
Proof.
revert x y z. apply (sorted (fun x y z => rng x -> rng y -> rng z -> z <= x+y -> x <= y+z -> y <= x+z -> ta < EP x y z /\ (x < 95/100 \/ y < 95/100 \/ z < 95/100 -> ts < EP x y z))).
- intros x y z H Hx Hy Hz T1 T2 T3. rewrite (EX_12 8 _ _ _ _ _ cp_sym). pose proof (H ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(lra) ltac:(lra) ltac:(lra)) as [A B]. split; [exact A|intros K; apply B; tauto].
- intros x y z H Hx Hy Hz T1 T2 T3. rewrite (EX_23 8 _ _ _ _ _ cp_sym). pose proof (H ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(lra) ltac:(lra) ltac:(lra)) as [A B]. split; [exact A|intros K; apply B; tauto].
- intros x y z Hxy Hyz Hx Hy Hz T1 T2 T3. unfold rng in *. destruct four as (R1&R2&R3&R4). assert (TT := ta_ts).
  destruct (Rlt_dec x (95/100)) as [Lx|Lx].
  + assert (K : ts < EP x y z); [|split; [lra|intros _; exact K]].
    destruct (Rlt_dec y (95/100)) as [Ly|Ly]; [destruct (Rlt_dec z (95/100)) as [Lz|Lz]|].
    * refine (run_ok 8 409600 eq_refl cp_lin cp_quad cp_ps cp_qs cp_kt _ _ 80 _ _ _ _ _ _ _ _ _ tg2_ok sml_ok sml_ok sml_ok R1 x y z _ _ _ Hxy Hyz T1); unfold inN; lra.
    * refine (run_ok 8 409600 eq_refl cp_lin cp_quad cp_ps cp_qs cp_kt _ _ 80 _ _ _ _ _ _ _ _ _ tg2_ok sml_ok sml_ok big_ok R2 x y z _ _ _ Hxy Hyz T1); unfold inN; lra.
    * refine (run_ok 8 409600 eq_refl cp_lin cp_quad cp_ps cp_qs cp_kt _ _ 80 _ _ _ _ _ _ _ _ _ tg2_ok sml_ok big_ok big_ok R3 x y z _ _ _ Hxy Hyz T1); unfold inN; lra.
  + split; [|intros K; exfalso; lra].
    refine (run_ok 8 409600 eq_refl cp_lin cp_quad cp_ps cp_qs cp_kt _ _ 80 _ _ _ _ _ _ _ _ _ tg1_ok big_ok big_ok big_ok R4 x y z _ _ _ Hxy Hyz T1); unfold inN; lra.
Qed.

Section Close.
Variables X Y : nat -> R.
Hypothesis distinct : forall i j, (i < 8)%nat -> (j < 8)%nat -> i <> j -> 0 < r2 X Y i j.
Hypothesis centralX : forall i, (i < 8)%nat -> sm 8 (fun j => od i j ((X j - X i)*w X Y i j)) = - X i.
Hypothesis centralY : forall i, (i < 8)%nat -> sm 8 (fun j => od i j ((Y j - Y i)*w X Y i j)) = - Y i.
Lemma I8 : INR 8 = 8. Proof. simpl; lra. Qed.
Lemma range8 : 0 <= p1 8 X Y -> forall a b, (a < 8)%nat -> (b < 8)%nat -> a <> b -> rng (r X Y a b).
Proof.
intros P1 a b Ha Hb N. split.
- destruct (Rle_dec (87/100) (r X Y a b)) as [C|C]; [exact C|exfalso].
  assert (Q := near 8 X Y distinct centralX centralY ltac:(lia) w8 pos8 (3459/10000) (317/1000) (919/1000) (87/100)
    ltac:(intros x y s Ps Es; replace (3459/10000/INR 8) with (3459/80000) by (rewrite I8; field); now apply ineq8)
    ltac:(intros x y s Ps Qs Es; replace (3459/10000/INR 8) with (3459/80000) by (rewrite I8; field); now apply ineq8s) a b Ha Hb N ltac:(lra)).
  rewrite amp8, I8 in Q. lra.
- assert (Q := far 8 X Y distinct 8 centralX centralY ltac:(lia) (615/1000) a b ltac:(lra) Ha Hb N P1). rewrite I8 in Q. assert (Ps := r_pos 8 X Y distinct a b Ha Hb N). nra.
Qed.
Theorem close : 0 <= p1 8 X Y -> forall a b, (a < 8)%nat -> (b < 8)%nat -> a <> b -> 95/100 <= r X Y a b.
Proof.
intros P1 a b Ha Hb N. destruct (Rle_dec (95/100) (r X Y a b)) as [C|C]; [exact C|exfalso]. assert (G := range8 P1). assert (TT := ta_ts).
assert (T : s3 8 (fun i j l => ta + (ts-ta)*(one a b i j + one a b j l + one a b i l)) <= s3 8 (fun i j l => EP (r X Y i j) (r X Y j l) (r X Y i l))).
{ apply s3_le; intros i j l Hi Hj Hl N1 N2 N3. left.
  destruct (triP (r X Y i j) (r X Y j l) (r X Y i l)) as [A B]; try (apply G; auto).
  - apply tri_ineq. - rewrite (r_sym X Y j l), Rplus_comm. apply tri_ineq. - rewrite (r_sym X Y i j). apply tri_ineq.
  - assert (O : forall i j, one a b i j = 0 \/ one a b i j = 1 /\ r X Y i j < 95/100).
    { clear - C N. intros i j. unfold one. destruct (Nat.eqb_spec i a), (Nat.eqb_spec j b), (Nat.eqb_spec i b), (Nat.eqb_spec j a); subst; try (left; ring); try (exfalso; now apply N); right; (split; [ring|]); try lra; rewrite r_sym; lra. }
    assert (S1 : one a b i j + one a b j l + one a b i l <= 1).
    { clear - N N1 N2 N3. unfold one. destruct (Nat.eqb_spec i a), (Nat.eqb_spec j b), (Nat.eqb_spec i b), (Nat.eqb_spec j a), (Nat.eqb_spec l a), (Nat.eqb_spec l b); subst; try lra; exfalso; auto. }
    destruct (O i j) as [E1|[E1 L1]]; [destruct (O j l) as [E2|[E2 L2]]; [destruct (O i l) as [E3|[E3 L3]]|]|].
    + rewrite E1, E2, E3. lra.
    + assert (B' := B ltac:(tauto)). nra. + assert (B' := B ltac:(tauto)). nra. + assert (B' := B ltac:(tauto)). nra. }
rewrite (s3_add 8 (fun _ _ _ => ta) (fun i j l => (ts-ta)*(one a b i j + one a b j l + one a b i l))), s3_scl, s3_cst, s3_one, (s3_EX 8 X Y distinct 8) in T by assumption. rewrite I8 in T.
destruct (traces 8 X Y distinct 8) as [T1 T2]. rewrite T1 in P1. rewrite I8 in *.
assert (V := virial 8 X Y distinct 8 centralX centralY ltac:(lia)). rewrite I8 in V.
unfold wL, wQ, cp_lin, cp_quad, cp_ps, cp_qs, cp_kt, cp_tau, cp_tas in T. cbn [WS wK fold_right fst snd] in T. unfold WW in *.
repeat match goal with H : context [Phi 8 X Y 8 ?m (Po ?l) (Po ?l)] |- _ => lazymatch goal with K : 0 <= Phi 8 X Y 8 m (Po l) (Po l) |- _ => fail | _ => assert (0 <= Phi 8 X Y 8 m (Po l) (Po l)) by apply Phi_ge0 end end.
repeat match goal with H : context [Phi 8 X Y 8 1 EE ?g] |- _ => rewrite (proj1 (Phi1_EE 8 X Y distinct 8 centralX centralY (eq_sym I8) ltac:(lia) g)) in H end.
repeat match goal with H : context [Phi 8 X Y 8 1 ?g EE] |- _ => rewrite (proj2 (Phi1_EE 8 X Y distinct 8 centralX centralY (eq_sym I8) ltac:(lia) g)) in H end.
assert (S0 := Phi0_ge0 8 X Y 8 (Po [(-2375); 1860; (-1302); 1952; (-2835); 1369; 17]%Z) 10000). rewrite I8 in S0.
assert (DS : Dd 8 X Y 8 (Po [(-1100663); (-5339497); 6228197; (-10506610); 10722050; (-2881120); (-1546569)]%Z) EE = Dd 8 X Y 8 EE (Po [(-1100663); (-5339497); 6228197; (-10506610); 10722050; (-2881120); (-1546569)]%Z)) by (unfold Dd; apply s2_ext; intros; ring). rewrite DS in T.
lra.
Qed.
End Close.
