(* THE FIGURE EIGHT HAS INFINITELY MANY SISTERS (THREE EQUAL MASSES, ANGULAR MOMENTUM ZERO).

   In a choreography, the three bodies follow one another on one closed curve, a third of the period apart. The figure eight (Moore 1993,
   Chenciner and Montgomery 2000) is a choreography with angular momentum zero, and its curve is symmetric with respect to an axis: a sixth
   of the period later, the triangle is the image of the triangle in the axis, with the bodies renamed. Here are infinitely many others, with
   the same energy. The definitions of AllFamilies.v, AllBraids.v and EveryBraid.v are used (motion, newton, solution_J, returns, syzygies, segment,
   perm, reduces_perm...); the new ones are below. *)
From Coq Require Import Reals ZArith List Arith Lia Lra Bool. From Coquelicot Require Import Coquelicot.
Require Import AllFamilies AllBraids EveryBraid.
Require Perm2 Reseau10 Boucle10 Tour11 Figures11 Atlas9 ReseauJ Glisse Miroirs22.
Import ListNotations. Open Scope R_scope.

(* after the time P, body p(i) is at the mirror image, in the horizontal axis, of the place where body i was *)
Definition mirrored (q : motion) (P : R) (p : perm) := forall t i, body i -> X q (app_perm p i) (t + P) = X q i t /\ Y q (app_perm p i) (t + P) = - Y q i t.
(* no T between 0 and N is a period of q *)
Definition no_period_before (q : motion) (N : R) := forall T, 0 < T < N -> ~ (forall t i, body i -> X q i (t + T) = X q i t /\ Y q i (t + T) = Y q i t).

(* Every word u and every permutation p whose parity is NOT that of the length of u. The angular momentum is 0, the energy is -1. Two steps P bring
   back exactly the places of the three bodies, whence a true periodic motion. No period is smaller than N: for each u and p, there are infinitely
   many such motions. (When the parities agree, AllBraids.v gives a motion which repeats up to a rotation.) *)
Definition every_mirror_word_is_danced := forall (u : list nat) (p : perm) (N : R), is_perm p -> Nat.even (length u) = negb (even_perm p) -> (forall a, In a u -> body a) ->
  exists (q : motion) (P : R) (n : nat) (tau : Z -> R) (e : Z -> nat),
    solution_J q 0 /\ 0 < P /\ mirrored q P p /\ syzygies q tau e /\
    (forall l, tau (l + Z.of_nat n)%Z = tau l + P) /\ (forall l, e (l + Z.of_nat n)%Z = app_perm p (e l)) /\
    reduces_perm p (segment e 0 n) u /\ no_period_before q N.

(* the three bodies follow one closed curve: a third of the period later, body 2 is where body 1 was, body 3 where body 2 was, body 1 where body 3 was *)
Definition choreography (q : motion) (T : R) := 0 < T /\ returns q (T / 3) (2, 3, 1)%nat.
(* a sister of the figure eight, of type u. The angular momentum is 0, the energy is -1 ; the three bodies follow one closed curve, which is symmetric ;
   the syzygies met during a sixth of the period, once equal neighbours are erased, make the word u. For the figure eight itself, u = [1]. *)
Definition back : perm := (3, 1, 2)%nat.
Definition sister (q : motion) (T : R) (u : list nat) := solution_J q 0 /\ choreography q T /\ mirrored q (T / 6) back /\
  exists (n : nat) (tau : Z -> R) (e : Z -> nat), syzygies q tau e /\ (forall l, tau (l + Z.of_nat n)%Z = tau l + T / 6) /\ (forall l, e (l + Z.of_nat n)%Z = app_perm back (e l)) /\
    reduces_perm back (segment e 0 n) u.

(* 1. every word of odd length is the type of infinitely many sisters: the least period is as large as one likes *)
Definition every_odd_word_has_sisters := forall (u : list nat) (N : R), Nat.odd (length u) = true -> (forall a, In a u -> body a) -> exists q T, sister q T u /\ no_period_before q N.
(* 2. the type of the figure eight itself *)
Definition infinitely_many_twins := forall N : R, exists q T, sister q T [1%nat] /\ no_period_before q N.
(* 3. infinitely many different types: the words 1, 121, 12121, ... No word can be reached from two of them *)
Definition word (k : nat) : list nat := (concat (repeat [1; 2] k) ++ [1])%nat.
Definition infinitely_many_types := (forall k N, exists q T, sister q T (word k) /\ no_period_before q N) /\
  (forall j k v, reduces_perm back (word j) v -> reduces_perm back (word k) v -> j = k).

(* ------------------------------------- proof : translation from Miroirs22.v ------------------------------------------- *)
Lemma tr_mirrored q P p : is_perm p -> Glisse.glisse q P (Tour11.sg3 p) -> mirrored (tr q) P p.
Proof. intros I H t i Hi. pose proof (perm_body p i I Hi) as B. rewrite !(tr_px q _ _ B), !(tr_py q _ _ B), !(tr_px q _ _ Hi), !(tr_py q _ _ Hi). exact (H t i Hi). Qed.
(* a period of the motion is a period of its syzygies *)
Lemma period_word q tau e gap T : 0 < gap -> 0 < T -> (forall l, tau l + gap <= tau (l + 1)%Z) -> syzygies q tau e ->
  (forall t i, body i -> X q i (t + T) = X q i t /\ Y q i (t + T) = Y q i t) -> exists g, (1 <= g)%nat /\ (forall l, e (l + Z.of_nat g)%Z = e l) /\ INR g * gap <= T.
Proof.
 intros G0 T0 G [_ [S1 [S2 _]]] H.
 assert (M : forall j t, middle q j (t + T) <-> middle q j t).
 { intros j t. unfold middle. split; intros [B [s [Hs [a b]]]]; (split; [exact B|]); exists s; (split; [exact Hs|]);
   assert (B1 : body (nx j)) by (destruct B as [->|[->| ->]]; unfold body; cbn; auto); assert (B2 : body (nx (nx j))) by (destruct B as [->|[->| ->]]; unfold body; cbn; auto);
   destruct (H t j B) as [x1 y1]; destruct (H t _ B1) as [x2 y2]; destruct (H t _ B2) as [x3 y3]; rewrite x1, y1, x2, y2, x3, y3 in *; now split. }
 assert (I : forall m l, tau l + INR m * gap <= tau (l + Z.of_nat m)%Z).
 { induction m as [|m IH]; intro l. simpl INR. replace (l + Z.of_nat 0)%Z with l by lia. lra. rewrite S_INR. replace (l + Z.of_nat (S m))%Z with (l + Z.of_nat m + 1)%Z by lia. pose proof (IH l). pose proof (G (l + Z.of_nat m)%Z). lra. }
 assert (J : forall a b, (a < b)%Z -> tau a + gap <= tau b).
 { intros a b h. pose proof (I (Z.to_nat (b - a)) a) as i. replace (a + Z.of_nat (Z.to_nat (b - a)))%Z with b in i by lia. assert (r : 1 <= INR (Z.to_nat (b - a))) by (apply (le_INR 1); lia).
   pose proof (Rmult_le_compat_r gap _ _ (Rlt_le _ _ G0) r). lra. }
 assert (L : forall a b, tau a < tau b -> (a < b)%Z). { intros a b h. destruct (Z.lt_trichotomy a b) as [k|[k|k]]; auto; exfalso. subst b. lra. apply J in k. lra. }
 assert (U : forall a b, tau a = tau b -> a = b). { intros a b h. destruct (Z.lt_trichotomy a b) as [k|[k|k]]; auto; exfalso; apply J in k; lra. }
 assert (F : forall l, exists k, tau k = tau l + T /\ e k = e l). { intro l. apply S2, M, S1. }
 destruct (F 0%Z) as [k [k1 k2]]. assert (k0 : (0 < k)%Z) by (apply L; lra). exists (Z.to_nat k). split; [lia|].
 assert (St : forall l, tau (l + k)%Z = tau l + T <-> tau (l + 1 + k)%Z = tau (l + 1)%Z + T).
 { intro l. destruct (F l) as [a [a1 _]]. destruct (F (l + 1)%Z) as [b [b1 _]]. pose proof (G l) as gl.
   assert (ab : (a < b)%Z) by (apply L; lra). assert (N : b = (a + 1)%Z).
   { destruct (Z.eq_dec b (a + 1)) as [|n]; auto. exfalso. pose proof (J (a + 1)%Z b ltac:(lia)) as h. pose proof (S1 (a + 1)%Z) as m. replace (tau (a + 1)%Z) with (tau (a + 1)%Z - T + T) in m by ring. apply (proj1 (M _ _)) in m. destruct (S2 _ _ m) as [c [c1 _]].
     pose proof (G a). assert (l < c)%Z by (apply L; lra). assert (c < l + 1)%Z by (apply L; lra). lia. }
   subst b. split; intro E. rewrite <- a1 in E. apply U in E. rewrite <- b1. f_equal. lia. rewrite <- b1 in E. apply U in E. rewrite <- a1. f_equal. lia. }
 assert (P0 : forall n : nat, tau (Z.of_nat n + k)%Z = tau (Z.of_nat n) + T /\ tau (- Z.of_nat n + k)%Z = tau (- Z.of_nat n)%Z + T).
 { induction n as [|n [p1 p2]]. split; exact k1. split. replace (Z.of_nat (S n)) with (Z.of_nat n + 1)%Z by lia. exact (proj1 (St _) p1). apply (proj2 (St _)). replace (- Z.of_nat (S n) + 1)%Z with (- Z.of_nat n)%Z by lia. exact p2. }
 assert (A : forall l, tau (l + k)%Z = tau l + T).
 { intro l. destruct (Z_le_dec 0 l). replace l with (Z.of_nat (Z.to_nat l)) by lia. apply P0. replace l with (- Z.of_nat (Z.to_nat (- l)))%Z by lia. apply P0. }
 split. intro l. rewrite Z2Nat.id by lia. destruct (F l) as [a [a1 a2]]. rewrite <- a2. f_equal. rewrite <- A in a1. symmetry. now apply U.
 pose proof (I (Z.to_nat k) 0%Z) as i. replace (0 + Z.of_nat (Z.to_nat k))%Z with k in i by lia. lra.
Qed.
Lemma gap_pos : 0 < Atlas9.tm9. Proof. exact Atlas9.tm9_0. Qed.
Theorem mirror_words : every_mirror_word_is_danced.
Proof.
 intros u p N I E H. assert (S6 : Boucle10.six p) by (unfold is_perm, Boucle10.six in *; simpl in *; intuition).
 assert (E' : Nat.even (length u) = negb (Figures11.paire p)). { rewrite E. unfold is_perm in I. simpl in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I. }
 destruct (INR_unbounded (N / Atlas9.tm9)) as [m Hm].
 destruct (Miroirs22.miroirs_longs u p m S6 E' H) as [q [P [v [tau [e [S [P0 [T [G [T2 [T3 [T4 [T5 [T6 [T7 [R L]]]]]]]]]]]]]]]].
 assert (C1 : solution_J (tr q) 0) by (replace 0 with (0 / 3) by field; now apply tr_solution_J).
 assert (C3 : syzygies (tr q) tau e). { apply tr_syzygies; auto. intro l. pose proof (G l). pose proof gap_pos. lra. }
 exists (tr q), P, (length v), tau, e. split; [exact C1|]. split; [exact P0|]. split; [now apply tr_mirrored|]. split; [exact C3|]. split; [exact T2|]. split; [exact T6|].
 split. rewrite (segment_lu e v T7). now apply tr_reduces_perm.
 intros T' [h1 h2] K. destruct (period_word (tr q) tau e Atlas9.tm9 T' gap_pos h1 G C3 K) as [g [g1 [g2 g3]]]. pose proof (le_INR _ _ (L g g1 g2)) as g4. pose proof gap_pos as t0.
 assert (N < INR m * Atlas9.tm9). { apply (Rmult_lt_reg_r (/ Atlas9.tm9)). now apply Rinv_0_lt_compat. rewrite Rmult_assoc, Rinv_r by lra. unfold Rdiv in Hm. lra. } nra.
Qed.
Lemma back_ok : is_perm back. Proof. unfold is_perm; simpl; auto. Qed.
Theorem sisters : every_odd_word_has_sisters.
Proof.
 intros u N O H. assert (E : Nat.even (length u) = negb (even_perm back)). { cbn. rewrite <- Nat.negb_odd, O. reflexivity. }
 destruct (mirror_words u back N back_ok E H) as [q [P [n [tau [e [S [P0 [T [C [T2 [T6 [R L]]]]]]]]]]]].
 exists q, (6 * P). split; [|exact L]. split; [exact S|]. replace (6 * P / 6) with P by field. split; [|split; [exact T|]].
 - split. lra. replace (6 * P / 3) with (P + P) by field. intros t i Hi. rewrite <- Rplus_assoc.
   assert (Hb : body (app_perm back i)) by (destruct Hi as [->|[->| ->]]; unfold body; cbn; auto). destruct (T t i Hi) as [a1 a2]. destruct (T (t + P) _ Hb) as [b1 b2]. rewrite a1 in b1. rewrite a2, Ropp_involutive in b2.
   replace (app_perm (2, 3, 1)%nat i) with (app_perm back (app_perm back i)) by (destruct Hi as [->|[->| ->]]; reflexivity). now split.
 - exists n, tau, e. split; [exact C|]. split; [exact T2|]. split; [exact T6|exact R].
Qed.
Theorem twins : infinitely_many_twins.
Proof. intro N. apply sisters. reflexivity. intros a [<-|[]]. unfold body; auto. Qed.

(* ------------------------------ an integer which does not change when a word is reduced ------------------------------------- *)
Open Scope Z_scope.
Record mat := Mat { m1:Z; m2:Z; m3:Z; m4:Z; m5:Z; m6:Z; m7:Z; m8:Z; m9:Z }.
Definition mul (a b : mat) := Mat (m1 a*m1 b+m2 a*m4 b+m3 a*m7 b) (m1 a*m2 b+m2 a*m5 b+m3 a*m8 b) (m1 a*m3 b+m2 a*m6 b+m3 a*m9 b)
 (m4 a*m1 b+m5 a*m4 b+m6 a*m7 b) (m4 a*m2 b+m5 a*m5 b+m6 a*m8 b) (m4 a*m3 b+m5 a*m6 b+m6 a*m9 b)
 (m7 a*m1 b+m8 a*m4 b+m9 a*m7 b) (m7 a*m2 b+m8 a*m5 b+m9 a*m8 b) (m7 a*m3 b+m8 a*m6 b+m9 a*m9 b).
Definition one := Mat 1 0 0 0 1 0 0 0 1. Definition trace (a : mat) := m1 a+m5 a+m9 a.
Lemma mat_eq a b : m1 a=m1 b -> m2 a=m2 b -> m3 a=m3 b -> m4 a=m4 b -> m5 a=m5 b -> m6 a=m6 b -> m7 a=m7 b -> m8 a=m8 b -> m9 a=m9 b -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.
Ltac dev := cbn [mul one m1 m2 m3 m4 m5 m6 m7 m8 m9].
Lemma mul_a a b c : mul a (mul b c) = mul (mul a b) c. Proof. apply mat_eq; dev; ring. Qed.
Lemma mul_1 a : mul one a = a. Proof. apply mat_eq; dev; ring. Qed.
Lemma trace_c a b : trace (mul a b) = trace (mul b a). Proof. unfold trace; dev; ring. Qed.
(* one involution for each letter, and the permutation which renames the letters *)
Definition L (a : nat) := match a with 1%nat => Mat (-1) 2 2 0 1 0 0 0 1 | 2%nat => Mat 1 0 0 2 (-1) 2 0 0 1 | _ => Mat 1 0 0 0 1 0 2 2 (-1) end.
Definition S0 := Mat 0 1 0 0 0 1 1 0 0.
Fixpoint W (v : list nat) := match v with [] => one | a :: v => mul (L a) (W v) end.
Lemma W_app u v : W (u ++ v) = mul (W u) (W v). Proof. induction u as [|a u IH]; simpl. now rewrite mul_1. now rewrite IH, mul_a. Qed.
Lemma L2 a : mul (L a) (L a) = one. Proof. destruct a as [|[|[|a]]]; reflexivity. Qed.
Lemma LS a : mul S0 (L a) = mul (L (app_perm back a)) S0. Proof. destruct a as [|[|[|a]]]; reflexivity. Qed.
Lemma WS v : mul S0 (W v) = mul (W (map (app_perm back) v)) S0.
Proof. induction v as [|a v IH]; simpl. reflexivity. rewrite mul_a, LS, <- mul_a, IH, mul_a. reflexivity. Qed.
Definition inv (v : list nat) := trace (mul (W v) S0).
Lemma inv_step u v : step_perm back u v -> inv u = inv v.
Proof. intros [x a y|x y]; unfold inv. rewrite !W_app. simpl. now rewrite (mul_a (L a)), L2, mul_1. rewrite !W_app, <- !mul_a, trace_c, <- WS, !mul_a. reflexivity. Qed.
Lemma inv_red u v : reduces_perm back u v -> inv u = inv v. Proof. induction 1 as [|a b c H _ IH]. reflexivity. now rewrite (inv_step _ _ H). Qed.
Lemma word_S k : word (S k) = ([1; 2] ++ word k)%nat. Proof. reflexivity. Qed.
Lemma W_word k : let n := Z.of_nat k in W (word k) = Mat (-(2*n+1)) (2*n+2) (2*(n+1)*(2*n+1)) (-(2*n)) (2*n+1) (2*n*(2*n+1)) 0 0 1.
Proof. induction k as [|k IH]. reflexivity. cbv zeta in *. rewrite word_S, W_app, IH, Nat2Z.inj_succ. unfold Z.succ. set (n := Z.of_nat k). apply mat_eq; cbn [W L mul one m1 m2 m3 m4 m5 m6 m7 m8 m9 app]; ring. Qed.
Lemma inv_word k : inv (word k) = (2*Z.of_nat k+1)^2+1.
Proof. unfold inv. rewrite W_word. cbv zeta. unfold trace, S0. dev. ring. Qed.
Theorem types : infinitely_many_types.
Proof.
 split. intros k N. apply sisters.
 - induction k as [|k IH]. reflexivity. rewrite word_S. exact IH.
 - induction k as [|k IH]. intros a [<-|[]]. unfold body; auto. rewrite word_S. intros a [<-|[<-|h]]; [unfold body; auto|unfold body; auto|exact (IH a h)].
 - intros j k v A B. apply inv_red in A, B. rewrite <- B, !inv_word in A. nia.
Qed.
Print Assumptions mirror_words. Print Assumptions sisters. Print Assumptions types.
