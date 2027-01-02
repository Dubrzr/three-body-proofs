(* Planar systems z' = rho(u) w, w' = -f(u,z) with bounded Lipschitz coefficients: existence for all times, dependence on the start. *)
From Coq Require Import Reals Lra Lia Psatz Classical ClassicalChoice. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.

(* ---- monotony ---- *)
Lemma der_cont (g : R -> R) x l : is_derive g x l -> continuous g x.
Proof. intro H. apply (ex_derive_continuous g). now exists l. Qed.
Lemma up (g dg : R -> R) a b : a <= b -> (forall x, a <= x <= b -> is_derive g x (dg x)) -> (forall x, a < x < b -> 0 <= dg x) -> g a <= g b.
Proof.
intros L D P. destruct (Req_dec a b) as [->|N]; [lra|].
destruct (MVT_cor2 g dg a b) as (c & E & C); [lra|intros c Hc; apply is_derive_Reals, D; lra|]. specialize (P c C). nra.
Qed.
Lemma ups (g dg : R -> R) a b : a < b -> (forall x, a <= x <= b -> is_derive g x (dg x)) -> (forall x, a < x < b -> 0 < dg x) -> g a < g b.
Proof. intros L D P. destruct (MVT_cor2 g dg a b) as (c & E & C); [lra|intros c Hc; apply is_derive_Reals, D; lra|]. specialize (P c C). nra. Qed.
Lemma down (g dg : R -> R) a b : a <= b -> (forall x, a <= x <= b -> is_derive g x (dg x)) -> (forall x, a < x < b -> dg x <= 0) -> g b <= g a.
Proof.
intros L D P. assert (H := up (fun x => - g x) (fun x => - dg x) a b L). cbv beta in H. enough (- g a <= - g b) by lra. apply H.
intros x Hx. apply (is_derive_opp g x (dg x)). now apply D. intros x Hx. specialize (P x Hx). lra.
Qed.
Lemma downs (g dg : R -> R) a b : a < b -> (forall x, a <= x <= b -> is_derive g x (dg x)) -> (forall x, a < x < b -> dg x < 0) -> g b < g a.
Proof.
intros L D P. assert (H := ups (fun x => - g x) (fun x => - dg x) a b L). cbv beta in H. enough (- g a < - g b) by lra. apply H.
intros x Hx. apply (is_derive_opp g x (dg x)). now apply D. intros x Hx. specialize (P x Hx). lra.
Qed.
Lemma dpos a b : 0 <= a -> 0 < b -> 0 <= a/b. Proof. intros A B. apply Rmult_le_pos; [exact A|]. left. now apply Rinv_0_lt_compat. Qed.
Lemma exp_ge1 x : 0 <= x -> 1 <= exp x. Proof. intro H. destruct (Req_dec x 0) as [->|N]; [rewrite exp_0; lra|]. assert (T := exp_ineq1 x N). lra. Qed.

Lemma grow_r (G g : R -> R) D l u0 u : 0 < l -> 0 <= D -> G u0 = 0 -> (forall s, is_derive G s (g s)) -> (forall s, Rabs (g s) <= D*exp (l*Rabs (s-u0))) -> u0 <= u -> Rabs (G u) <= D/l*exp (l*Rabs (u-u0)).
Proof.
intros L DP G0 DG B U. assert (Dl : 0 <= D/l) by (apply Rle_div_r; lra). rewrite (Rabs_pos_eq (u-u0)) by lra.
assert (E : forall s, is_derive (fun s => D/l*exp (l*(s-u0))) s (D*exp (l*(s-u0)))) by (intro s; auto_derive; auto; unfold Rminus; field; lra).
assert (A : forall x, u0 < x < u -> Rabs (g x) <= D*exp (l*(x-u0))) by (intros x Hx; specialize (B x); rewrite (Rabs_pos_eq (x-u0)) in B by lra; exact B).
assert (E0 : D/l*exp (l*(u0-u0)) = D/l) by (rewrite Rminus_diag_eq, Rmult_0_r, exp_0 by reflexivity; ring).
apply Rabs_le. split.
- assert (H := up (fun s => D/l*exp (l*(s-u0)) + G s) (fun s => D*exp (l*(s-u0)) + g s) u0 u U). cbv beta in H. rewrite E0, G0 in H. enough (D/l+0 <= D/l*exp (l*(u-u0)) + G u) by lra. apply H.
  intros x _. apply @is_derive_plus; [apply E|apply DG]. intros x Hx. specialize (A x Hx). apply Rabs_le_between in A. lra.
- assert (H := up (fun s => D/l*exp (l*(s-u0)) - G s) (fun s => D*exp (l*(s-u0)) - g s) u0 u U). cbv beta in H. rewrite E0, G0 in H. enough (D/l-0 <= D/l*exp (l*(u-u0)) - G u) by lra. apply H.
  intros x _. apply @is_derive_minus; [apply E|apply DG]. intros x Hx. specialize (A x Hx). apply Rabs_le_between in A. lra.
Qed.
Lemma der_rev (G : R -> R) s l c : is_derive G (c-s) l -> is_derive (fun s => G (c-s)) s (-l).
Proof. intro H. replace (-l) with (-(1)*l) by ring. apply (is_derive_comp G (fun s => c-s) s l (-(1))); [exact H|]. auto_derive; auto; ring. Qed.
Lemma grow (G g : R -> R) D l u0 u : 0 < l -> 0 <= D -> G u0 = 0 -> (forall s, is_derive G s (g s)) -> (forall s, Rabs (g s) <= D*exp (l*Rabs (s-u0))) -> Rabs (G u) <= D/l*exp (l*Rabs (u-u0)).
Proof.
intros L DP G0 DG B. destruct (Rle_dec u0 u) as [U|U]; [now apply (grow_r G g)|].
assert (H := grow_r (fun s => G (2*u0-s)) (fun s => - g (2*u0-s)) D l u0 (2*u0-u) L DP). cbv beta in H. replace (2*u0-(2*u0-u)) with u in H by ring. replace (2*u0-u-u0) with (-(u-u0)) in H by ring. rewrite Rabs_Ropp in H. apply H.
- replace (2*u0-u0) with u0 by ring. exact G0.
- intro s. apply (der_rev G s (g (2*u0-s)) (2*u0)). apply DG.
- intro s. rewrite Rabs_Ropp. specialize (B (2*u0-s)). replace (2*u0-s-u0) with (-(s-u0)) in B by ring. now rewrite Rabs_Ropp in B.
- lra.
Qed.
(* Gronwall *)
Lemma gron_r (D dD : R -> R) k u0 u : (forall s, is_derive D s (dD s)) -> (forall s, Rabs (dD s) <= k*D s) -> u0 <= u -> D u <= D u0*exp (k*(u-u0)).
Proof.
intros DD B U. assert (H := down (fun s => D s*exp (-k*(s-u0))) (fun s => (dD s-k*D s)*exp (-k*(s-u0))) u0 u U). cbv beta in H.
rewrite (Rminus_diag_eq u0 u0), Rmult_0_r, exp_0 in H by reflexivity. rewrite Rmult_1_r in H.
apply Rmult_le_reg_r with (exp (-k*(u-u0))); [apply exp_pos|]. rewrite Rmult_assoc, <- exp_plus. replace (k*(u-u0)+-k*(u-u0)) with 0 by ring. rewrite exp_0, Rmult_1_r. apply H.
- intros x _. replace ((dD x-k*D x)*exp (-k*(x-u0))) with (dD x*exp (-k*(x-u0))+D x*(-k*exp (-k*(x-u0)))) by ring. apply (is_derive_mult D (fun s => exp (-k*(s-u0)))); [apply DD| |intros; apply Rmult_comm]. auto_derive; auto; unfold Rminus; ring.
- intros x _. specialize (B x). apply Rabs_le_between in B. assert (P := exp_pos (-k*(x-u0))). nra.
Qed.
Lemma gron (D dD : R -> R) k u0 u : (forall s, is_derive D s (dD s)) -> (forall s, Rabs (dD s) <= k*D s) -> D u <= D u0*exp (k*Rabs (u-u0)).
Proof.
intros DD B. destruct (Rle_dec u0 u) as [U|U]. rewrite Rabs_pos_eq by lra. now apply (gron_r D dD).
assert (H := gron_r (fun s => D (2*u0-s)) (fun s => - dD (2*u0-s)) k u0 (2*u0-u)). cbv beta in H. replace (2*u0-(2*u0-u)) with u in H by ring. replace (2*u0-u0) with u0 in H by ring. replace (2*u0-u-u0) with (-(u-u0)) in H by ring. rewrite Rabs_left by lra. apply H.
- intro s. apply (der_rev D s (dD (2*u0-s)) (2*u0)). apply DD.
- intro s. rewrite Rabs_Ropp. apply B.
- lra.
Qed.

Section Flow.
Variables (rho : R -> R) (f : R -> R -> R) (M : R).
Hypothesis M1 : 1 <= M.
Hypothesis rb : forall u, Rabs (rho u) <= M.
Hypothesis rl : forall u u', Rabs (rho u - rho u') <= M*Rabs (u-u').
Hypothesis fb : forall u z, Rabs (f u z) <= M.
Hypothesis fl : forall u u' z z', Rabs (f u z - f u' z') <= M*(Rabs (u-u')+Rabs (z-z')).

Definition motion (z w : R -> R) := forall u, is_derive z u (rho u*w u) /\ is_derive w u (-f u (z u)).

Lemma cont_eps (g : R -> R) s : (forall eps, 0 < eps -> exists d, 0 < d /\ forall s', Rabs (s'-s) < d -> Rabs (g s'-g s) < eps) -> continuous g s.
Proof. intro H. apply continuity_pt_filterlim. intros eps He. destruct (H eps He) as (d & D & K). exists d. split; [exact D|]. intros x [_ Hx]. apply K. exact Hx. Qed.
Lemma eps_cont (g : R -> R) s eps : continuous g s -> 0 < eps -> exists d, 0 < d /\ forall s', Rabs (s'-s) < d -> Rabs (g s'-g s) < eps.
Proof.
intros H He. apply continuity_pt_filterlim in H. destruct (H eps He) as (d & D & K). exists d. split; [exact D|]. intros x Hx.
destruct (Req_dec s x) as [->|N]. unfold Rminus. rewrite Rplus_opp_r, Rabs_R0. lra. apply K. split; [split; [exact I|exact N]|exact Hx].
Qed.
Lemma rho_c u : continuous rho u.
Proof. apply cont_eps. intros eps He. exists (eps/M). split; [apply Rdiv_lt_0_compat; lra|]. intros s H. eapply Rle_lt_trans; [apply rl|]. apply Rmult_lt_reg_r with (/M); [apply Rinv_0_lt_compat; lra|]. replace (M*Rabs (s-u)*/M) with (Rabs (s-u)) by (field; lra). exact H. Qed.
Lemma f_c z u : continuous z u -> continuous (fun s => f s (z s)) u.
Proof.
intro C. apply cont_eps. intros eps He. assert (P : 0 < eps/(2*M)) by (apply Rdiv_lt_0_compat; lra). destruct (eps_cont z u _ C P) as (d & D & K).
exists (Rmin d (eps/(2*M))). split; [now apply Rmin_glb_lt|]. intros s H. eapply Rle_lt_trans; [apply fl|].
specialize (K s (Rlt_le_trans _ _ _ H (Rmin_l _ _))). assert (H2 := Rlt_le_trans _ _ _ H (Rmin_r _ _)).
apply Rlt_le_trans with (M*(eps/(2*M)+eps/(2*M))); [apply Rmult_lt_compat_l; lra|]. right. field. lra.
Qed.
Lemma prim (g : R -> R) a : (forall s, continuous g s) -> forall u, is_derive (fun u => RInt g a u) u (g u).
Proof.
intros C u. apply (is_derive_RInt g (fun u => RInt g a u) a u). 2: apply C.
exists (mkposreal 1 Rlt_0_1). intros y _. apply (RInt_correct g). apply ex_RInt_continuous. intros; apply C.
Qed.

Section Exist.
Variables u0 z0 w0 : R.
Definition Wo (z : R -> R) u := w0 - RInt (fun s => f s (z s)) u0 u.
Definition Zo (w : R -> R) u := z0 + RInt (fun s => rho s*w s) u0 u.
Lemma Wo_d z u : (forall s, continuous z s) -> is_derive (Wo z) u (- f u (z u)).
Proof. intro C. replace (- f u (z u)) with (0 - f u (z u)) by ring. apply @is_derive_minus. apply @is_derive_const. apply (prim (fun s => f s (z s))). intro s. now apply f_c. Qed.
Lemma Zo_d w u : (forall s, continuous w s) -> is_derive (Zo w) u (rho u*w u).
Proof. intro C. replace (rho u*w u) with (0 + rho u*w u) by ring. apply @is_derive_plus. apply @is_derive_const. apply (prim (fun s => rho s*w s)). intro s. apply (continuous_mult rho w); [apply rho_c|apply C]. Qed.
Lemma Wo_0 z : Wo z u0 = w0. Proof. unfold Wo. rewrite RInt_point. unfold zero; simpl. ring. Qed.
Lemma Zo_0 w : Zo w u0 = z0. Proof. unfold Zo. rewrite RInt_point. unfold zero; simpl. ring. Qed.
Fixpoint zn n : R -> R := match n with O => fun _ => z0 | S n => Zo (Wo (zn n)) end.
Lemma zn_c n : forall s, continuous (zn n) s.
Proof. induction n as [|n IH]; intro s; simpl; [apply continuous_const|]. eapply der_cont. apply Zo_d. intro r. eapply der_cont. now apply Wo_d. Qed.
Definition l := 2*M.
Lemma contr z z' D : (forall s, continuous z s) -> (forall s, continuous z' s) -> 0 <= D -> (forall s, Rabs (z s-z' s) <= D*exp (l*Rabs (s-u0))) -> forall s, Rabs (Zo (Wo z) s-Zo (Wo z') s) <= D/4*exp (l*Rabs (s-u0)).
Proof.
intros C C' DP B s. assert (Lp : 0 < l) by (unfold l; lra).
assert (CW : forall s, continuous (Wo z) s) by (intro r; eapply der_cont; now apply Wo_d).
assert (CW' : forall s, continuous (Wo z') s) by (intro r; eapply der_cont; now apply Wo_d).
assert (S1 : forall s, Rabs (Wo z s-Wo z' s) <= (M*D)/l*exp (l*Rabs (s-u0))).
{ intro r. apply (grow (fun s => Wo z s-Wo z' s) (fun s => - f s (z s)-(- f s (z' s)))); auto.
  - nra.
  - rewrite !Wo_0. ring.
  - intro t. apply @is_derive_minus; now apply Wo_d.
  - intro t. replace (- f t (z t)-- f t (z' t)) with (-(f t (z t)-f t (z' t))) by ring. rewrite Rabs_Ropp. eapply Rle_trans; [apply fl|]. rewrite Rminus_diag_eq, Rabs_R0, Rplus_0_l, Rmult_assoc by reflexivity. apply Rmult_le_compat_l; [lra|apply B]. }
replace (D/4) with (M*((M*D)/l)/l) by (unfold l; field; lra).
apply (grow (fun s => Zo (Wo z) s-Zo (Wo z') s) (fun s => rho s*Wo z s-rho s*Wo z' s)); auto.
- apply Rmult_le_pos; [lra|]. apply Rle_div_r; nra.
- rewrite !Zo_0. ring.
- intro t. apply @is_derive_minus; now apply Zo_d.
- intro t. rewrite <- Rmult_minus_distr_l, Rabs_mult, Rmult_assoc. apply Rmult_le_compat; try apply Rabs_pos; [apply rb|apply S1].
Qed.
Lemma wn_b z s : (forall s, continuous z s) -> Rabs (Wo z s) <= Rabs w0+M*Rabs (s-u0).
Proof.
intro C. destruct (MVT_gen (Wo z) u0 s (fun u => - f u (z u))) as (c & _ & E).
- intros x _. now apply Wo_d.
- intros x _. apply continuity_pt_filterlim. eapply der_cont. now apply Wo_d.
- rewrite Wo_0 in E. replace (Wo z s) with (w0+(- f c (z c)*(s-u0))) by lra. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat_l. rewrite Rabs_mult, Rabs_Ropp. apply Rmult_le_compat_r; [apply Rabs_pos|apply fb].
Qed.
Lemma zn_lip n T s t : Rabs (s-u0) <= T -> Rabs (t-u0) <= T -> Rabs (zn n s-zn n t) <= M*(Rabs w0+M*T)*Rabs (s-t).
Proof.
intros Hs Ht. assert (TP : 0 <= T) by (eapply Rle_trans; [apply Rabs_pos|exact Hs]). assert (KP : 0 <= M*(Rabs w0+M*T)) by (apply Rmult_le_pos; [lra|]; assert (Q := Rabs_pos w0); nra).
destruct n as [|n]. { simpl. rewrite Rminus_diag_eq, Rabs_R0 by reflexivity. apply Rmult_le_pos; [exact KP|apply Rabs_pos]. }
simpl. assert (C : forall r, continuous (Wo (zn n)) r) by (intro r; eapply der_cont; apply Wo_d, zn_c).
destruct (MVT_gen (Zo (Wo (zn n))) t s (fun u => rho u*Wo (zn n) u)) as (c & Hc & E).
- intros x _. now apply Zo_d.
- intros x _. apply continuity_pt_filterlim. eapply der_cont. now apply Zo_d.
- rewrite E, Rabs_mult. apply Rmult_le_compat_r; [apply Rabs_pos|]. rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; [apply rb|]. eapply Rle_trans; [apply wn_b, zn_c|]. apply Rplus_le_compat_l. apply Rmult_le_compat_l; [lra|].
  apply Rabs_le_between in Hs. apply Rabs_le_between in Ht. apply Rabs_le. revert Hc. unfold Rmin, Rmax. destruct (Rle_dec t s); lra.
Qed.
Definition K0 := M*(Rabs w0/l+M/l/l).
Lemma first_step s : Rabs (zn 1 s-zn 0 s) <= K0*exp (l*Rabs (s-u0)).
Proof.
assert (Lp : 0 < l) by (unfold l; lra). assert (Aw := Rabs_pos w0). simpl. unfold K0. assert (K1 : 0 <= Rabs w0+M/l) by (assert (0 <= M/l) by (apply Rle_div_r; lra); lra).
replace (M*(Rabs w0/l+M/l/l)) with (M*(Rabs w0+M/l)/l) by (field; lra).
apply (grow (fun s => Zo (Wo (fun _ => z0)) s-z0) (fun s => rho s*Wo (fun _ => z0) s-0)); auto.
- nra.
- rewrite Zo_0. ring.
- intro t. apply @is_derive_minus; [|apply @is_derive_const]. apply Zo_d. intro r. eapply der_cont. apply Wo_d. intro. apply continuous_const.
- intro t. rewrite Rminus_0_r, Rabs_mult, Rmult_assoc. apply Rmult_le_compat; try apply Rabs_pos; [apply rb|]. eapply Rle_trans; [apply wn_b; intro; apply continuous_const|].
  assert (X : 0 <= l*Rabs (t-u0)) by (apply Rmult_le_pos; [lra|apply Rabs_pos]). assert (E1 := exp_ge1 _ X). assert (E2 : 1+l*Rabs (t-u0) <= exp (l*Rabs (t-u0))). { destruct (Req_dec (l*Rabs (t-u0)) 0) as [->|N]; [rewrite exp_0; lra|]. left. now apply exp_ineq1. }
  rewrite Rmult_plus_distr_r. apply Rplus_le_compat; [nra|]. replace (M*Rabs (t-u0)) with (M/l*(l*Rabs (t-u0))) by (field; lra). apply Rmult_le_compat_l; [apply Rle_div_r; lra|lra].
Qed.
Lemma K0p : 0 <= K0. Proof. unfold K0, l. apply Rmult_le_pos; [lra|]. apply Rplus_le_le_0_compat; [apply dpos; [apply Rabs_pos|lra]|]. apply dpos; [apply dpos|]; lra. Qed.
Lemma steps n s : Rabs (zn (S n) s-zn n s) <= K0/4^n*exp (l*Rabs (s-u0)).
Proof.
revert s. induction n as [|n IH]; intro s. { replace (K0/4^0) with K0 by (simpl; field). apply first_step. }
replace (K0/4^(S n)) with (K0/4^n/4) by (simpl; field; apply pow_nonzero; lra). apply (contr (zn (S n)) (zn n)); try apply zn_c; [|exact IH]. apply Rle_div_r; [apply pow_lt; lra|]. rewrite Rmult_0_l. apply K0p.
Qed.
Lemma tails n k s : Rabs (zn (n+k) s-zn n s) <= 2*K0/4^n*exp (l*Rabs (s-u0)).
Proof.
set (X := exp (l*Rabs (s-u0))). assert (Xp : 0 < X) by apply exp_pos. assert (Q := K0p).
assert (H : Rabs (zn (n+k) s-zn n s) <= 2*K0/4^n*(1-/4^k)*X).
{ induction k as [|k IH]. { rewrite Nat.add_0_r, Rminus_diag_eq, Rabs_R0 by reflexivity. simpl. right. field. apply pow_nonzero; lra. }
  replace (n+S k)%nat with (S (n+k)) by lia. replace (zn (S (n+k)) s-zn n s) with ((zn (S (n+k)) s-zn (n+k) s)+(zn (n+k) s-zn n s)) by ring. eapply Rle_trans; [apply Rabs_triang|]. assert (T := steps (n+k) s). fold X in T. rewrite pow_add in T.
  assert (P4 : 0 < 4^n) by (apply pow_lt; lra). assert (Pk : 0 < 4^k) by (apply pow_lt; lra).
  apply Rle_trans with (K0/(4^n*4^k)*X+2*K0/4^n*(1-/4^k)*X); [lra|]. apply Rle_minus_r. replace (2*K0/4^n*(1-/4^(S k))*X-2*K0/4^n*(1-/4^k)*X) with (3/2*(K0/(4^n*4^k)*X)) by (simpl; field; lra).
  assert (0 <= K0/(4^n*4^k)*X). { apply Rmult_le_pos; [|lra]. apply Rle_div_r; [now apply Rmult_lt_0_compat|lra]. } lra. }
eapply Rle_trans; [exact H|]. apply Rmult_le_compat_r; [lra|]. assert (P4 : 0 < 4^n) by (apply pow_lt; lra). assert (Pk : 0 < /4^k) by (apply Rinv_0_lt_compat, pow_lt; lra).
assert (0 <= 2*K0/4^n) by (apply Rle_div_r; lra). nra.
Qed.
Lemma small C eps : 0 <= C -> 0 < eps -> exists n, C/4^n < eps.
Proof.
intros CP He. destruct (archimed_cor1 (eps/(C+1))) as (n & N & NP); [apply Rdiv_lt_0_compat; lra|]. exists n.
assert (P4 : INR n <= 4^n). { clear. induction n as [|n IH]; [simpl; lra|]. rewrite S_INR. simpl. assert (1 <= 4^n) by (apply pow_R1_Rle; lra). lra. }
assert (NR : 0 < INR n) by (apply lt_0_INR; lia). apply Rle_lt_trans with (C*/INR n). { unfold Rdiv. apply Rmult_le_compat_l; [exact CP|]. apply Rinv_le_contravar; lra. }
apply Rle_lt_trans with ((C+1)*/INR n); [apply Rmult_le_compat_r; [left; now apply Rinv_0_lt_compat|lra]|]. apply Rmult_lt_reg_r with (/(C+1)); [apply Rinv_0_lt_compat; lra|]. replace ((C+1)*/INR n*/(C+1)) with (/INR n) by (field; lra). exact N.
Qed.
Lemma limz s : exists y, forall n, Rabs (zn n s-y) <= 2*K0/4^n*exp (l*Rabs (s-u0)).
Proof.
set (X := exp (l*Rabs (s-u0))). assert (Xp : 0 < X) by apply exp_pos. assert (Q := K0p).
assert (CV : ex_finite_lim_seq (fun n => zn n s)).
{ apply ex_lim_seq_cauchy_corr. intros eps. destruct (small (2*(2*K0*X)) eps) as (n0 & N0); [nra|apply cond_pos|]. exists n0. intros n m Hn Hm.
  assert (A := tails n0 (n-n0) s). assert (B := tails n0 (m-n0) s). fold X in A, B. replace (n0+(n-n0))%nat with n in A by lia. replace (n0+(m-n0))%nat with m in B by lia.
  replace (zn n s-zn m s) with ((zn n s-zn n0 s)-(zn m s-zn n0 s)) by ring. eapply Rle_lt_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. eapply Rle_lt_trans; [|exact N0]. replace (2*(2*K0*X)/4^n0) with (2*K0/4^n0*X+2*K0/4^n0*X) by (field; apply pow_nonzero; lra). lra. }
destruct CV as (y & Hy). exists y. intro n. apply is_lim_seq_spec in Hy. apply Rnot_lt_le. intro C.
destruct (Hy (mkposreal _ (Rlt_Rminus _ _ C))) as (N & HN). cbn in HN. specialize (HN (n+N)%nat ltac:(lia)). assert (T := tails n N s). fold X in T.
assert (Rabs (zn n s-y) <= Rabs (zn (n+N) s-zn n s)+Rabs (zn (n+N) s-y)). { replace (zn n s-y) with (-(zn (n+N) s-zn n s)+(zn (n+N) s-y)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. } lra.
Qed.
End Exist.

Theorem exist u0 z0 w0 : exists z w, motion z w /\ z u0 = z0 /\ w u0 = w0.
Proof.
destruct (choice (fun s y => forall n, Rabs (zn u0 z0 w0 n s-y) <= 2*K0 w0/4^n*exp (l*Rabs (s-u0))) (limz u0 z0 w0)) as (z & Hz).
assert (Q := K0p w0). set (KK := K0 w0) in *.
assert (app : forall s eps, 0 < eps -> exists n, Rabs (zn u0 z0 w0 n s-z s) < eps).
{ intros s eps He. destruct (small (2*KK*exp (l*Rabs (s-u0))) eps) as (n & Hn); [apply Rmult_le_pos; [lra|left; apply exp_pos]|exact He|]. exists n. eapply Rle_lt_trans; [apply Hz|]. replace (2*KK/4^n*exp (l*Rabs (s-u0))) with (2*KK*exp (l*Rabs (s-u0))/4^n) by (field; apply pow_nonzero; lra). exact Hn. }
assert (lip : forall T s t, Rabs (s-u0) <= T -> Rabs (t-u0) <= T -> Rabs (z s-z t) <= M*(Rabs w0+M*T)*Rabs (s-t)).
{ intros T s t Hs Ht. apply Rnot_lt_le. intro C. set (g := (Rabs (z s-z t)-M*(Rabs w0+M*T)*Rabs (s-t))/3). assert (gp : 0 < g) by (unfold g; lra).
  (* one index good for both points *)
  destruct (small (2*KK*(exp (l*Rabs (s-u0))+exp (l*Rabs (t-u0)))) g) as (n & Hn); [assert (A := exp_pos (l*Rabs (s-u0))); assert (B := exp_pos (l*Rabs (t-u0))); nra|exact gp|].
  assert (P4 : 0 < 4^n) by (apply pow_lt; lra). assert (A := Hz s n). assert (B := Hz t n). assert (L := zn_lip u0 z0 w0 n T s t Hs Ht).
  assert (EA := exp_pos (l*Rabs (s-u0))). assert (EB := exp_pos (l*Rabs (t-u0))). fold KK in A, B.
  assert (A' : 2*KK/4^n*exp (l*Rabs (s-u0))+2*KK/4^n*exp (l*Rabs (t-u0)) < g). { eapply Rle_lt_trans; [|exact Hn]. right. field. lra. }
  assert (Rabs (z s-z t) <= Rabs (zn u0 z0 w0 n s-z s)+Rabs (zn u0 z0 w0 n s-zn u0 z0 w0 n t)+Rabs (zn u0 z0 w0 n t-z t)).
  { replace (z s-z t) with (-(zn u0 z0 w0 n s-z s)+(zn u0 z0 w0 n s-zn u0 z0 w0 n t)+(zn u0 z0 w0 n t-z t)) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat_r. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. }
  unfold g in *. lra. }
assert (cz : forall s, continuous z s).
{ intro s. apply cont_eps. intros eps He. set (T := Rabs (s-u0)+1). assert (TP : 0 < T) by (unfold T; assert (X := Rabs_pos (s-u0)); lra). set (L := M*(Rabs w0+M*T)). assert (LP : 0 < L) by (unfold L; apply Rmult_lt_0_compat; [lra|]; assert (X := Rabs_pos w0); nra).
  exists (Rmin 1 (eps/L)). split; [apply Rmin_glb_lt; [lra|now apply Rdiv_lt_0_compat]|]. intros s' Hs. assert (H1 := Rlt_le_trans _ _ _ Hs (Rmin_l _ _)). assert (H2 := Rlt_le_trans _ _ _ Hs (Rmin_r _ _)).
  eapply Rle_lt_trans; [apply (lip T)|].
  - replace (s'-u0) with ((s'-s)+(s-u0)) by ring. eapply Rle_trans; [apply Rabs_triang|]. unfold T. lra.
  - unfold T. lra.
  - fold L. apply Rmult_lt_reg_r with (/L); [now apply Rinv_0_lt_compat|]. replace (L*Rabs (s'-s)*/L) with (Rabs (s'-s)) by (field; lra). exact H2. }
assert (fix_ : forall s, Zo u0 z0 (Wo u0 w0 z) s = z s).
{ intro s. apply Rminus_diag_uniq. apply Rabs_eq_0. apply Rle_antisym; [|apply Rabs_pos]. apply Rnot_lt_le. intro C.
  set (X := exp (l*Rabs (s-u0))) in *. assert (XP : 0 < X) by apply exp_pos.
  destruct (small (2*(2*KK*X)) _ ltac:(nra) C) as (n & Hn). assert (P4 : 0 < 4^n) by (apply pow_lt; lra).
  assert (A : Rabs (Zo u0 z0 (Wo u0 w0 z) s-zn u0 z0 w0 (S n) s) <= 2*KK/4^n/4*X).
  { simpl. apply (contr u0 z0 w0 z (zn u0 z0 w0 n)); [exact cz|apply zn_c|apply Rle_div_r; lra|]. intro r. rewrite Rabs_minus_sym. apply Hz. }
  assert (B := Hz s (S n)). fold X KK in B. replace (2*KK/4^(S n)*X) with (2*KK/4^n/4*X) in B by (simpl; field; lra).
  assert (Rabs (Zo u0 z0 (Wo u0 w0 z) s-z s) <= 2*KK/4^n/4*X+2*KK/4^n/4*X). { replace (Zo u0 z0 (Wo u0 w0 z) s-z s) with ((Zo u0 z0 (Wo u0 w0 z) s-zn u0 z0 w0 (S n) s)+(zn u0 z0 w0 (S n) s-z s)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
  replace (2*(2*KK*X)/4^n) with (4*(2*KK/4^n/4*X)*2) in Hn by (field; lra). assert (0 <= 2*KK/4^n/4*X). { apply Rmult_le_pos; [|lra]. apply Rle_div_r; [lra|]. rewrite Rmult_0_l. apply Rle_div_r; lra. } lra. }
exists z, (Wo u0 w0 z). assert (cW : forall s, continuous (Wo u0 w0 z) s) by (intro s; eapply der_cont; now apply Wo_d).
split; [|split; [rewrite <- fix_; apply Zo_0|apply Wo_0]]. intro u. split; [|now apply Wo_d].
apply is_derive_ext with (Zo u0 z0 (Wo u0 w0 z)); [exact fix_|]. now apply Zo_d.
Qed.

(* two motions which are close at the time u0 stay close *)
Theorem close z w z' w' u0 u d : motion z w -> motion z' w' -> Rabs (z u0-z' u0) <= d -> Rabs (w u0-w' u0) <= d -> Rabs (z u-z' u) <= 2*d*exp (M*Rabs (u-u0)) /\ Rabs (w u-w' u) <= 2*d*exp (M*Rabs (u-u0)).
Proof.
intros H H' A B. assert (dp : 0 <= d) by (eapply Rle_trans; [apply Rabs_pos|exact A]).
set (D := fun s => (z s-z' s)^2+(w s-w' s)^2).
assert (G : D u <= D u0*exp (2*M*Rabs (u-u0))).
{ apply (gron D (fun s => 2*(z s-z' s)*(rho s*w s-rho s*w' s)+2*(w s-w' s)*(-f s (z s)--f s (z' s)))).
  - intro s. destruct (H s) as [H1 H2]. destruct (H' s) as [H3 H4]. unfold D. apply @is_derive_plus.
    + replace (2*(z s-z' s)*(rho s*w s-rho s*w' s)) with (INR 2*(rho s*w s-rho s*w' s)*(z s-z' s)^pred 2) by (simpl; ring). apply (is_derive_pow (fun s => z s-z' s) 2). now apply @is_derive_minus.
    + replace (2*(w s-w' s)*(-f s (z s)--f s (z' s))) with (INR 2*(-f s (z s)--f s (z' s))*(w s-w' s)^pred 2) by (simpl; ring). apply (is_derive_pow (fun s => w s-w' s) 2). now apply @is_derive_minus.
  - intro s. unfold D. set (a := z s-z' s). set (b := w s-w' s). assert (F := fl s s (z s) (z' s)). rewrite (Rminus_diag_eq s s), Rabs_R0, Rplus_0_l in F by reflexivity. fold a in F.
    replace (2*a*(rho s*w s-rho s*w' s)+2*b*(-f s (z s)--f s (z' s))) with (2*a*(rho s*b)-2*b*(f s (z s)-f s (z' s))) by (unfold a, b; ring).
    eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp, !Rabs_mult, (Rabs_pos_eq 2) by lra. assert (R1 := rb s).
    assert (Ea := Rabs_pos a). assert (Eb := Rabs_pos b). rewrite <- (pow2_abs a), <- (pow2_abs b).
    assert (T1 : 2*Rabs a*(Rabs (rho s)*Rabs b) <= 2*Rabs a*(M*Rabs b)) by (apply Rmult_le_compat_l; [lra|apply Rmult_le_compat_r; lra]).
    assert (T2 : 2*Rabs b*Rabs (f s (z s)-f s (z' s)) <= 2*Rabs b*(M*Rabs a)) by (apply Rmult_le_compat_l; lra).
    assert (T3 : 0 <= M*(Rabs a-Rabs b)^2) by (apply Rmult_le_pos; [lra|apply pow2_ge_0]). nra. }
assert (D0 : D u0 <= 2*d^2). { unfold D. rewrite <- (pow2_abs (z u0-z' u0)), <- (pow2_abs (w u0-w' u0)). assert (X := Rabs_pos (z u0-z' u0)). assert (Y := Rabs_pos (w u0-w' u0)). nra. }
set (X := exp (M*Rabs (u-u0))). assert (XP : 0 < X) by apply exp_pos. replace (exp (2*M*Rabs (u-u0))) with (X^2) in G by (unfold X; simpl; rewrite Rmult_1_r, <- exp_plus; f_equal; ring).
assert (X2 : 0 < X^2) by now apply pow_lt. assert (G2 : D u <= (2*d*X)^2). { assert (T := Rmult_le_compat_r _ _ _ (Rlt_le _ _ X2) D0). assert (0 <= d^2*X^2) by (apply Rmult_le_pos; [apply pow2_ge_0|lra]). replace ((2*d*X)^2) with (4*(d^2*X^2)) by ring. lra. } unfold D in G2. assert (P : 0 <= 2*d*X) by nra.
assert (Ha := pow2_ge_0 (z u-z' u)). assert (Hb := pow2_ge_0 (w u-w' u)).
split; apply Rabs_le; split; nra.
Qed.
Corollary unique z w z' w' u0 : motion z w -> motion z' w' -> z u0 = z' u0 -> w u0 = w' u0 -> forall u, z u = z' u /\ w u = w' u.
Proof.
intros H H' A B u. destruct (close z w z' w' u0 u 0 H H') as [C D]; try (rewrite Rminus_diag_eq, Rabs_R0 by assumption; lra). rewrite Rmult_0_r, Rmult_0_l in C, D.
split; apply Rminus_diag_uniq, Rabs_eq_0, Rle_antisym; auto; apply Rabs_pos.
Qed.
End Flow.
