(* Units ; and the first sentence of the theorem : in a bound motion each electron hits infinitely many times. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Run Rev Open Curve Exist Limit Uniq Alg Grow Phys Flight Atom. Open Scope R_scope.

Definition sc (k n : R) (f : R -> R) t := k*f (n*t).
Lemma dlin n t : is_derive (fun t : R => n*t) t n. Proof. auto_derive; [exact I|ring]. Qed.
Lemma dsc k n f t l : is_derive f (n*t) l -> is_derive (sc k n f) t (k*(n*l)).
Proof. intros H. assert (K := is_derive_comp f (fun t : R => n*t) t l n H (dlin n t)). assert (K2 := is_derive_scal _ t k _ K). exact K2. Qed.
Lemma csc k n f t : continuous f (n*t) -> continuous (sc k n f) t.
Proof. intros H. assert (K := continuous_comp (fun t : R => n*t) f t (der_cont _ _ _ (dlin n t)) H). exact (continuous_scal_r k (fun t => f (n*t)) t K). Qed.
Lemma Dsc k n f t : ex_derive f (n*t) -> Derive (sc k n f) t = k*(n*Derive f (n*t)).
Proof. intros H. apply is_derive_unique, dsc, Derive_correct, H. Qed.

Lemma newton_scale A B k n r1 r2 : 0 < k -> n <> 0 -> (forall t, continuous r1 t) -> (forall t, 0 < r1 t -> ex_derive r1 t /\ is_derive (Derive r1) t (- (A/r1 t^2) + B/(r1 t+r2 t)^2)) -> (forall t, 0 <= r1 t /\ 0 <= r2 t /\ 0 < r1 t + r2 t) ->
  forall t, 0 < sc k n r1 t -> ex_derive (sc k n r1) t /\ is_derive (Derive (sc k n r1)) t (- (A*(k^3*n^2)/sc k n r1 t^2) + B*(k^3*n^2)/(sc k n r1 t+sc k n r2 t)^2).
Proof.
intros kp np C N P t H. assert (H' : 0 < r1 (n*t)) by (unfold sc in H; destruct (P (n*t)) as ([a|a] & _); [exact a|rewrite <- a, Rmult_0_r in H; lra]). destruct (N (n*t) H') as (Ex & D2). split; [eexists; exact (dsc k n r1 t _ (Derive_correct _ _ Ex))|].
apply (is_derive_ext_loc (sc (k*n) n (Derive r1))).
- destruct (cont_pos (sc k n r1) t (csc k n r1 t (C (n*t))) H) as (d & dp & Hd). exists (mkposreal d dp). intros s Hs. assert (Hs' : 0 < sc k n r1 s) by (apply Hd; exact Hs). assert (Q : 0 < r1 (n*s)) by (unfold sc in Hs'; destruct (P (n*s)) as ([a|a] & _); [exact a|rewrite <- a, Rmult_0_r in Hs'; lra]).
  rewrite Dsc by apply (N (n*s) Q). unfold sc. simpl. ring.
- evar_last; [exact (dsc (k*n) n (Derive r1) t _ D2)|]. unfold sc. destruct (P (n*t)) as (p1 & p2 & p3). replace (k*r1 (n*t) + k*r2 (n*t)) with (k*(r1 (n*t) + r2 (n*t))) by ring. simpl. field. repeat split; (lra || assumption).
Qed.
Lemma motion_scale A B E k n r1 r2 : 0 < k -> n <> 0 -> motion A B E r1 r2 -> motion (A*(k^3*n^2)) (B*(k^3*n^2)) (E*(k^2*n^2)) (sc k n r1) (sc k n r2).
Proof.
intros kp np Mo. assert (Mo' := motion_swap _ _ _ _ _ Mo). destruct Mo as (C & P & N1 & N2 & En & Is). destruct Mo' as (C' & P' & N1' & _).
split; [intros t; split; apply csc, C|]. split.
{ intros t. destruct (P (n*t)) as (a & b & c). unfold sc. split; [apply Rmult_le_pos; lra|]. split; [apply Rmult_le_pos; lra|]. rewrite <- Rmult_plus_distr_l. apply Rmult_lt_0_compat; lra. }
split; [exact (newton_scale A B k n r1 r2 kp np (fun t => proj1 (C t)) N1 P)|]. split; [intros t Ht; rewrite (Rplus_comm (sc k n r1 t)); exact (newton_scale A B k n r2 r1 kp np (fun t => proj2 (C t)) N1' P' t Ht)|]. split.
- intros t H1 H2. destruct (P (n*t)) as (p1 & p2 & p3). assert (q1 : 0 < r1 (n*t)) by (unfold sc in H1; destruct p1 as [a|a]; [exact a|rewrite <- a, Rmult_0_r in H1; lra]). assert (q2 : 0 < r2 (n*t)) by (unfold sc in H2; destruct p2 as [a|a]; [exact a|rewrite <- a, Rmult_0_r in H2; lra]).
  rewrite (Dsc k n r1 t (proj1 (N1 _ q1))), (Dsc k n r2 t (proj1 (N2 _ q2))). rewrite <- (En (n*t) q1 q2). unfold sc. replace (k*r1 (n*t) + k*r2 (n*t)) with (k*(r1 (n*t) + r2 (n*t))) by ring. field. repeat split; (lra || assumption).
- intros t. destruct (Is (n*t)) as (d & dp & Hd). assert (an : 0 < Rabs n) by (now apply Rabs_pos_lt). exists (d/Rabs n). split; [apply Rdiv_lt_0_compat; lra|]. intros u (Hu0 & Hu). destruct (Hd (n*u)) as (a & b).
  { replace (n*u-n*t) with (n*(u-t)) by ring. rewrite Rabs_mult. split; [apply Rmult_lt_0_compat; lra|]. apply (Rmult_lt_compat_l (Rabs n)) in Hu; [|exact an]. replace (Rabs n*(d/Rabs n)) with d in Hu by (field; lra). exact Hu. }
  unfold sc. split; apply Rmult_lt_0_compat; lra.
Qed.
Lemma hits_scale c k n r1 r2 T : 0 < k -> 0 < n -> hits c r1 r2 T -> hits c (sc k n r1) (sc k n r2) (fun j => T j/n).
Proof.
intros kp np (H1 & H2 & H3). split; [|split].
- intros j. apply Rmult_lt_compat_r; [now apply Rinv_0_lt_compat|apply H1].
- intros t. unfold sc. assert (Q : k*r1 (n*t) = 0 \/ k*r2 (n*t) = 0 <-> r1 (n*t) = 0 \/ r2 (n*t) = 0). { split; intros [a|a]; [left|right|left|right]; try (rewrite a; ring); apply Rmult_integral in a; destruct a; (lra || assumption). } rewrite Q, H2. split; intros (j & Hj); exists j; [rewrite <- Hj; field; lra|rewrite Hj; field; lra].
- intros j. specialize (H3 j). unfold sc. replace (n*(T j/n)) with (T j) by (field; lra). destruct (c j); rewrite H3; ring.
Qed.

Section Drift.
Variables (A B : R) (f f1 g : R -> R) (a : R).
Hypothesis AB : 0 <= B < A.
Hypothesis H : forall t, a <= t -> 0 < f t /\ is_derive f t (f1 t) /\ is_derive f1 t (- (A/f t^2) + B/(f t+g t)^2) /\ 0 <= g t.
Lemma acc_neg t : a <= t -> - (A/f t^2) + B/(f t+g t)^2 <= - ((A-B)/f t^2).
Proof. intros Ht. destruct (H t Ht) as (F & _ & _ & G). assert (p : 0 < f t^2) by (now apply pow_lt). assert (q : f t^2 <= (f t+g t)^2) by (apply pow_incr; lra). assert (B/(f t+g t)^2 <= B/f t^2) by (apply Rmult_le_compat_l; [lra|now apply Rinv_le_contravar]). unfold Rdiv in *. lra. Qed.
Lemma mono (u u1 : R -> R) s t m : a <= s -> s <= t -> (forall w, a <= w -> is_derive u w (u1 w)) -> (forall w, s <= w <= t -> u1 w <= m) -> u t <= u s + m*(t-s).
Proof.
intros Hs Hst D1 M. assert (K : m*s - u s <= m*t - u t).
{ apply (incr (fun w => m*w - u w) (fun w => m - u1 w) s t Hst).
  - intros w Hw. apply (is_derive_minus (fun w : R => m*w) u); [apply dlin|apply D1; lra].
  - intros w Hw. apply (continuous_minus (fun w : R => m*w) u); [exact (der_cont _ _ _ (dlin m w))|exact (der_cont _ _ _ (D1 w ltac:(lra)))].
  - intros w Hw. assert (Q := M w ltac:(lra)). lra. }
lra.
Qed.
Lemma f1_dec s t : a <= s -> s <= t -> f1 t <= f1 s.
Proof.
intros Hs Hst. assert (K := mono f1 (fun t => - (A/f t^2) + B/(f t+g t)^2) s t 0 Hs Hst (fun w Hw => proj1 (proj2 (proj2 (H w Hw))))). rewrite Rmult_0_l, Rplus_0_r in K. apply K. intros w Hw. eapply Rle_trans; [apply acc_neg; lra|]. destruct (H w ltac:(lra)) as (F & _). assert (0 < (A-B)/f w^2) by (apply Rdiv_lt_0_compat; [lra|now apply pow_lt]). lra.
Qed.
Lemma f1_pos t : a <= t -> 0 <= f1 t.
Proof.
intros Ht. destruct (Rle_lt_dec 0 (f1 t)) as [L|L]; [exact L|exfalso]. destruct (H t Ht) as (F & _). set (s := t + f t/(- f1 t)). assert (q : 0 < f t/(- f1 t)) by (apply Rdiv_lt_0_compat; lra).
assert (K := mono f f1 t s (f1 t) Ht ltac:(unfold s; lra) (fun w Hw => proj1 (proj2 (H w Hw))) (fun w Hw => f1_dec t w Ht (proj1 Hw))). replace (f t + f1 t*(s-t)) with 0 in K by (unfold s; field; lra). destruct (H s ltac:(unfold s; lra)) as (F' & _). lra.
Qed.
Lemma f_inc s t : a <= s -> s <= t -> f s <= f t.
Proof. intros Hs Hst. apply (incr f f1 s t Hst); [intros w Hw; apply (H w); lra|intros w Hw; exact (der_cont _ _ _ (proj1 (proj2 (H w ltac:(lra)))))|intros w Hw; apply f1_pos; lra]. Qed.
Lemma drift : is_lim f p_infty p_infty.
Proof.
assert (Un : forall M, exists t, a <= t /\ M < f t).
{ intros M. destruct (classic (exists t, a <= t /\ M < f t)) as [Q|Q]; [exact Q|exfalso]. assert (Bd : forall t, a <= t -> f t <= M) by (intros t Ht; destruct (Rle_dec (f t) M) as [L|L]; [exact L|exfalso; apply Q; exists t; lra]).
  destruct (H a (Rle_refl a)) as (Fa & _). assert (Mp : 0 < M) by (specialize (Bd a (Rle_refl a)); lra). set (m := (A-B)/M^2). assert (mp : 0 < m) by (apply Rdiv_lt_0_compat; [lra|now apply pow_lt]).
  assert (P0 := f1_pos a (Rle_refl a)). set (s := a + (f1 a + 1)/m). assert (q : 0 < (f1 a+1)/m) by (apply Rdiv_lt_0_compat; lra).
  assert (K := mono f1 (fun t => - (A/f t^2) + B/(f t+g t)^2) a s (-m) (Rle_refl a) ltac:(unfold s; lra) (fun w Hw => proj1 (proj2 (proj2 (H w Hw))))). assert (K' : f1 s <= f1 a + - m*(s-a)).
  { apply K. intros w Hw. eapply Rle_trans; [apply acc_neg; lra|]. apply Ropp_le_contravar. destruct (H w ltac:(lra)) as (F & _). apply Rmult_le_compat_l; [lra|]. apply Rinv_le_contravar; [now apply pow_lt|]. apply pow_incr. split; [lra|apply Bd; lra]. }
  replace (f1 a + - m*(s-a)) with (-1) in K' by (unfold s; field; lra). assert (P1 := f1_pos s ltac:(unfold s; lra)). lra. }
apply is_lim_spec. intros M. destruct (Un M) as (t & Ht & Lt). exists t. intros s Hs. assert (Q := f_inc t s Ht ltac:(lra)). lra.
Qed.
End Drift.
