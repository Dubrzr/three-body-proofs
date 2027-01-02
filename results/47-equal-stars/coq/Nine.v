(* Nine equal masses. *)
From Coq Require Import Reals ZArith Lra Lia Arith Bool List.
Import ListNotations.
Require Import Taylor Tri Sums Plane Waves Pairs Small Ten.
Open Scope R_scope.
Open Scope Z_scope.
Definition c9_lin : list (Z*Z*uf) := [(24501,350000,Po [36;60;25]); (-16483,7000,Po [1]); (-13079,17500,Po [(-214);200;(-134);39])].
Definition c9_quad : list term := [(-13079,35000000,Po [(-214);200;(-134);39],Po [(-214);200;(-134);39]);
  (-3161,500000000,Po [179;151;(-1000);508],Po [179;151;(-1000);508]);
  (-21387,7000000000,Po [(-236);(-1000);754;(-128)],Po [(-236);(-1000);754;(-128)]);
  (-17453,7000000000,Po [(-257);421;920;(-1000)],Po [(-257);421;920;(-1000)]);
  (-2571,3500000000,Po [(-664);(-685);1000;92],Po [(-664);(-685);1000;92]);
  (-199,875000000,Po [(-695);898;1000;(-603)],Po [(-695);898;1000;(-603)]);
  (-2813,14000000000,Po [(-1000);(-558);(-313);936],Po [(-1000);(-558);(-313);936]);
  (-11743,100000000000,Po [(-834);385;(-459);1000],Po [(-834);385;(-459);1000]);
  (-1,7000,Po [36;60;25],Po [36;60;25])].
Definition c9_kt : list (list term) := [
  [(13079,5000000,Po [(-214);200;(-134);39],Po [(-214);200;(-134);39]); (1,20000,Po [36;60;25],Po [36;60;25])];
  [(22127,500000000,Po [179;151;(-1000);508],Po [179;151;(-1000);508]); (21387,1000000000,Po [(-236);(-1000);754;(-128)],Po [(-236);(-1000);754;(-128)])];
  [(17453,1000000000,Po [(-257);421;920;(-1000)],Po [(-257);421;920;(-1000)]); (2571,500000000,Po [(-664);(-685);1000;92],Po [(-664);(-685);1000;92]); (9,20000,Po [36;60;25],Po [36;60;25])];
  [(199,125000000,Po [(-695);898;1000;(-603)],Po [(-695);898;1000;(-603)]); (2813,2000000000,Po [(-1000);(-558);(-313);936],Po [(-1000);(-558);(-313);936])];
  [(82201,100000000000,Po [(-834);385;(-459);1000],Po [(-834);385;(-459);1000])]].
Definition c9_ps : Z := (16483)%Z. Definition c9_qs : Z := 63000%Z.
Definition c9_tau := (720362329,5000000)%Z.
Definition c9_tree := build 9 102400 c9_lin c9_quad c9_ps c9_qs c9_kt 9 90112 669696.
Definition c9_run := let t := c9_tree in run 60 (fr (fst c9_tau) (snd c9_tau)) t t t.

Open Scope R_scope.
Lemma c9_ok : run 60 (fr (fst c9_tau) (snd c9_tau)) c9_tree c9_tree c9_tree = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Ltac dens := repeat constructor; unfold okden; lia.
Lemma c9_sym : Forall (fun t => forall s s', sumK 9 t s s' = sumK 9 t s' s) c9_kt.
Proof. unfold c9_kt. repeat constructor; intros s s'; unfold sumK; cbn [fold_right tmR]; ring. Qed.
Notation E9 := (EX 9 c9_lin c9_quad c9_ps c9_qs c9_kt).
Lemma tri9 x y z : 88/100 <= x < 654/100 -> 88/100 <= y < 654/100 -> 88/100 <= z < 654/100 -> z <= x+y -> x <= y+z -> y <= x+z -> IZR (fst c9_tau)/IZR (snd c9_tau) < E9 x y z.
Proof.
revert x y z. apply (sorted (fun x y z => 88/100 <= x < 654/100 -> 88/100 <= y < 654/100 -> 88/100 <= z < 654/100 -> z <= x+y -> x <= y+z -> y <= x+z -> IZR (fst c9_tau)/IZR (snd c9_tau) < E9 x y z)).
- intros x y z H Hx Hy Hz T1 T2 T3. rewrite (EX_12 9 _ _ _ _ _ c9_sym). apply H; lra.
- intros x y z H Hx Hy Hz T1 T2 T3. rewrite (EX_23 9 _ _ _ _ _ c9_sym). apply H; lra.
- intros x y z Hxy Hyz Hx Hy Hz T1 T2 T3.
  assert (B : okt 9 102400 c9_lin c9_quad c9_ps c9_qs c9_kt 90112 669696 c9_tree) by (apply build_ok; try reflexivity; dens).
  refine (run_ok 9 102400 eq_refl c9_lin c9_quad c9_ps c9_qs c9_kt _ _ 60 _ _ _ _ _ _ _ _ _ _ B B B c9_ok x y z _ _ _ Hxy Hyz T1); try (unfold inN; lra).
  apply has_fr. simpl. lra.
Qed.
Section Nine.
Variables X Y : nat -> R.
Hypothesis distinct : forall i j, (i < 9)%nat -> (j < 9)%nat -> i <> j -> 0 < r2 X Y i j.
Hypothesis centralX : forall i, (i < 9)%nat -> sm 9 (fun j => od i j ((X j - X i)*w X Y i j)) = - X i.
Hypothesis centralY : forall i, (i < 9)%nat -> sm 9 (fun j => od i j ((Y j - Y i)*w X Y i j)) = - Y i.
Lemma I9 : INR 9 = 9. Proof. simpl; lra. Qed.
Theorem nine : 0 <= p1 9 X Y -> p2 9 X Y < 0.
Proof.
intros P1.
assert (Lower : forall a b, (a < 9)%nat -> (b < 9)%nat -> a <> b -> 88/100 <= r X Y a b).
{ intros a b Ha Hb N. destruct (Rle_dec (88/100) (r X Y a b)) as [C|C]; [exact C|exfalso].
  assert (Q := near 9 X Y distinct centralX centralY ltac:(lia) w9 pos9 (371/1000) (295/1000) (75/100) (88/100)
    ltac:(intros x y s Ps Es; replace (371/1000/INR 9) with (371/9000) by (rewrite I9; field); now apply ineq9)
    ltac:(intros x y s Ps Qs Es; replace (371/1000/INR 9) with (371/9000) by (rewrite I9; field); now apply ineq9s) a b Ha Hb N ltac:(lra)).
  rewrite amp9, I9 in Q. lra. }
assert (Upper : forall a b, (a < 9)%nat -> (b < 9)%nat -> a <> b -> r X Y a b < 654/100).
{ intros a b Ha Hb N. assert (Q := far 9 X Y distinct 9 centralX centralY ltac:(lia) (593/1000) a b ltac:(lra) Ha Hb N P1). rewrite I9 in Q. assert (Ps := r_pos 9 X Y distinct a b Ha Hb N). nra. }
assert (T : s3 9 (fun _ _ _ => IZR (fst c9_tau)/IZR (snd c9_tau)) <= s3 9 (fun i j l => E9 (r X Y i j) (r X Y j l) (r X Y i l))).
{ apply s3_le; intros i j l Hi Hj Hl N1 N2 N3. left. apply tri9; try (split; [apply Lower; auto|apply Upper; auto]).
  - apply tri_ineq. - rewrite (r_sym X Y j l), Rplus_comm. apply tri_ineq. - rewrite (r_sym X Y i j). apply tri_ineq. }
rewrite s3_cst, (s3_EX 9 X Y distinct 9) in T. rewrite I9 in T.
destruct (traces 9 X Y distinct 9) as [T1 T2]. rewrite T1 in P1. rewrite T2. rewrite I9 in *.
assert (V := virial 9 X Y distinct 9 centralX centralY ltac:(lia)). rewrite I9 in V.
unfold wL, wQ, c9_lin, c9_quad, c9_ps, c9_qs, c9_kt, c9_tau in T. cbn [WS wK fold_right fst snd] in T. unfold WW in *.
repeat match goal with H : context [Phi 9 X Y 9 ?m (Po ?l) (Po ?l)] |- _ => lazymatch goal with K : 0 <= Phi 9 X Y 9 m (Po l) (Po l) |- _ => fail | _ => assert (0 <= Phi 9 X Y 9 m (Po l) (Po l)) by apply Phi_ge0 end end.
assert (S0 := Phi0_ge0 9 X Y 9 (Po [(-214); 200; (-134); 39]%Z) 1000). rewrite I9 in S0.
lra.
Qed.
End Nine.
