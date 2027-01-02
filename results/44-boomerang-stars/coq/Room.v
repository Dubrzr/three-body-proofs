(* Motions do not shrink the area of a set of starts: a motion is a limit of shears. *)
From Coq Require Import Reals Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot. Require Import Lips Area.
Open Scope R_scope.

Lemma mvt_bound (g dg : R -> R) a b B : a <= b -> (forall x, a <= x <= b -> is_derive g x (dg x)) -> (forall x, a < x < b -> Rabs (dg x) <= B) -> Rabs (g b-g a) <= B*(b-a).
Proof.
intros L D P. destruct (Req_dec a b) as [->|N]. { rewrite !Rminus_diag_eq, Rabs_R0 by reflexivity. lra. }
destruct (MVT_cor2 g dg a b) as (c & E & C); [lra|intros c Hc; apply is_derive_Reals, D; lra|]. rewrite E, Rabs_mult, (Rabs_pos_eq (b-a)) by lra. apply Rmult_le_compat_r; [lra|now apply P].
Qed.

Section Room.
Variables (rho : R -> R) (f : R -> R -> R) (M : R).
Hypothesis M1 : 1 <= M.
Hypothesis rb : forall u, Rabs (rho u) <= M.
Hypothesis rl : forall u u', Rabs (rho u - rho u') <= M*Rabs (u-u').
Hypothesis fb : forall u z, Rabs (f u z) <= M.
Hypothesis fl : forall u u' z z', Rabs (f u z - f u' z') <= M*(Rabs (u-u')+Rabs (z-z')).
Notation motion := (motion rho f).

(* one step backward of the scheme *)
Definition bk u h (p : R*R) : R*R := let z := fst p-h*rho u*snd p in (z, snd p+h*f u z).
Fixpoint bkn u1 h n (p : R*R) : R*R := match n with O => p | S n => bk (u1-INR (S n)*h) h (bkn u1 h n p) end.

Definition Cont (O : pset) s := forall s', s' < s -> cont O s'.
Lemma bk_cont u h (O : pset) s : Cont O s -> Cont (fun z w => O (fst (bk u h (z,w))) (snd (bk u h (z,w)))) s.
Proof.
intros H s' Hs. set (s1 := (2*s'+s)/3). set (s2 := (s'+2*s)/3). assert (A : cont O s2) by (apply H; unfold s2; lra).
(* vertical shear *)
assert (B : cont (shear (fun x => -h*f u x) O) s1).
{ apply (shear_cont _ (Rabs h*M)) with (s := s2); [apply Rmult_le_pos; [apply Rabs_pos|lra]| |exact A|unfold s1, s2; lra].
  intros x x'. replace (-h*f u x--h*f u x') with (-h*(f u x-f u x')) by ring. rewrite Rabs_mult, Rabs_Ropp, Rmult_assoc. apply Rmult_le_compat_l; [apply Rabs_pos|]. eapply Rle_trans; [apply fl|]. rewrite Rminus_diag_eq, Rabs_R0 by reflexivity. lra. }
(* horizontal shear *)
assert (C : cont (shear (fun y => h*rho u*y) (swap (shear (fun x => -h*f u x) O))) s').
{ apply (shear_cont _ (Rabs (h*rho u))) with (s := s1); [apply Rabs_pos| |now apply cont_swap|unfold s1; lra]. intros x x'. rewrite <- Rmult_minus_distr_l, Rabs_mult. lra. }
apply cont_swap in C. refine (cont_mono _ _ s' s' _ (Rle_refl s') C). intros x y. unfold swap, shear, bk. simpl. intro K. replace (y+h*f u (x-h*rho u*y)) with (y--h*f u (x-h*rho u*y)) by ring. exact K.
Qed.
Lemma bkn_cont u1 h n : forall (O : pset) s, Cont O s -> Cont (fun z w => O (fst (bkn u1 h n (z,w))) (snd (bkn u1 h n (z,w)))) s.
Proof.
induction n as [|n IH]; intros O s H; [exact H|]. assert (T := IH _ _ (bk_cont (u1-INR (S n)*h) h O s H)). intros s' Hs. destruct (T s' Hs) as (l & P & Q). exists l. split; [|exact Q].
refine (pack_mono l _ _ _ P). intros x y. cbv beta. cbn [bkn]. rewrite <- surjective_pairing. exact (fun K => K).
Qed.

(* error of one step *)
Lemma local z w u h W : motion z w -> 0 <= h <= 1 -> 0 <= W -> (forall s, u <= s <= u+h -> Rabs (w s) <= W) ->
  Rabs (z (u+h)-z u-h*rho u*w (u+h)) <= M*(W+M)*h*h /\ Rabs (w (u+h)-w u+h*f u (z u)) <= M*(1+M*W)*h*h.
Proof.
intros H Hh WP B.
assert (Dw : forall s t, u <= s <= t -> t <= u+h -> Rabs (w t-w s) <= M*(t-s)). { intros s t Hs Ht. apply (mvt_bound w (fun s => - f s (z s))); [lra|intros x _; apply H|]. intros x _. rewrite Rabs_Ropp. apply fb. }
assert (Dz : forall s, u <= s <= u+h -> Rabs (z s-z u) <= M*W*(s-u)). { intros s Hs. apply (mvt_bound z (fun s => rho s*w s)); [lra|intros x _; apply H|]. intros x Hx. rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; [apply rb|apply B; lra]. }
split.
- assert (T := mvt_bound (fun s => z s-(s-u)*rho u*w (u+h)) (fun s => rho s*w s-rho u*w (u+h)) u (u+h) (M*(W+M)*h)). cbv beta in T.
  replace (z (u+h)-z u-h*rho u*w (u+h)) with (z (u+h)-(u+h-u)*rho u*w (u+h)-(z u-(u-u)*rho u*w (u+h))) by ring. eapply Rle_trans; [apply T; [lra| |]|right; ring].
  + intros x _. apply @is_derive_minus; [apply H|]. auto_derive; [exact I|ring].
  + intros x Hx. replace (rho x*w x-rho u*w (u+h)) with ((rho x-rho u)*w x-rho u*(w (u+h)-w x)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp, !Rabs_mult.
    assert (A1 := rl x u). rewrite (Rabs_pos_eq (x-u)) in A1 by lra. assert (A2 := Dw x (u+h) ltac:(lra) ltac:(lra)). assert (A3 := B x ltac:(lra)). assert (A4 := rb u).
    assert (Rabs (rho x-rho u)*Rabs (w x) <= (M*h)*W) by (apply Rmult_le_compat; try apply Rabs_pos; nra).
    assert (Rabs (rho u)*Rabs (w (u+h)-w x) <= M*(M*h)) by (apply Rmult_le_compat; try apply Rabs_pos; nra). lra.
- assert (T := mvt_bound (fun s => w s+(s-u)*f u (z u)) (fun s => - f s (z s)+f u (z u)) u (u+h) (M*(1+M*W)*h)). cbv beta in T.
  replace (w (u+h)-w u+h*f u (z u)) with (w (u+h)+(u+h-u)*f u (z u)-(w u+(u-u)*f u (z u))) by ring. eapply Rle_trans; [apply T; [lra| |]|right; ring].
  + intros x _. apply @is_derive_plus; [apply H|]. auto_derive; [exact I|ring].
  + intros x Hx. replace (- f x (z x)+f u (z u)) with (-(f x (z x)-f u (z u))) by ring. rewrite Rabs_Ropp. eapply Rle_trans; [apply fl|]. rewrite (Rabs_pos_eq (x-u)) by lra. assert (A := Dz x ltac:(lra)). rewrite Rmult_assoc. apply Rmult_le_compat_l; [lra|].
    assert (0 <= M*W) by nra. assert (M*W*(x-u) <= M*W*h) by (apply Rmult_le_compat_l; lra). lra.
Qed.

(* error of the scheme *)
Lemma scheme z w u1 h W C : motion z w -> 0 <= h -> h*M <= 1 -> 0 <= W -> M*(W+M) <= C -> M*(1+M*W) <= C -> forall n, (forall s, u1-INR n*h <= s <= u1 -> Rabs (w s) <= W) ->
  let q := bkn u1 h n (z u1, w u1) in let E := 3*C*h*(INR n*h)*exp (3*M*(INR n*h)) in
  Rabs (fst q-z (u1-INR n*h)) <= E /\ Rabs (snd q-w (u1-INR n*h)) <= E.
Proof.
intros H hp hM WP C1 C2 n. assert (hl : h <= 1) by nra. assert (CP : 0 <= C) by nra. induction n as [|n IH]; intros B.
{ cbv zeta. simpl bkn. simpl INR. rewrite !Rmult_0_l, !Rminus_0_r, Rmult_0_r, Rmult_0_l. simpl fst. simpl snd. rewrite !Rminus_diag_eq, Rabs_R0 by reflexivity. lra. }
cbv zeta in *. rewrite S_INR in *. set (T := INR n*h) in *. assert (TP : 0 <= T) by (apply Rmult_le_pos; [apply pos_INR|lra]).
destruct IH as [I1 I2]; [intros s Hs; apply B; unfold T in *; lra|].
cbn [bkn]. rewrite S_INR. replace ((INR n+1)*h) with (T+h) in * by (unfold T; ring). set (p := bkn u1 h n (z u1, w u1)) in *. set (v := u1-(T+h)) in *. replace (u1-T) with (v+h) in I1, I2 by (unfold v; ring).
destruct (local z w v h W H ltac:(lra) WP) as [L1 L2]; [intros s Hs; apply B; unfold v in *; lra|].
unfold bk. cbv zeta. simpl fst. simpl snd. set (e0 := 3*C*h*T*exp (3*M*T)) in *. assert (X0 := exp_pos (3*M*T)). assert (e0p : 0 <= e0) by (unfold e0; apply Rmult_le_pos; [|lra]; apply Rmult_le_pos; [|exact TP]; apply Rmult_le_pos; [lra|exact hp]).
assert (L1' : Rabs (z (v+h)-z v-h*rho v*w (v+h)) <= C*h*h) by (eapply Rle_trans; [exact L1|]; apply Rmult_le_compat_r; [lra|]; apply Rmult_le_compat_r; lra).
assert (L2' : Rabs (w (v+h)-w v+h*f v (z v)) <= C*h*h) by (eapply Rle_trans; [exact L2|]; apply Rmult_le_compat_r; [lra|]; apply Rmult_le_compat_r; lra). clear L1 L2.
assert (Ch : 0 <= C*h*h) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra).
assert (S1 : Rabs (fst p-h*rho v*snd p-z v) <= e0+h*M*e0+C*h*h).
{ replace (fst p-h*rho v*snd p-z v) with ((fst p-z (v+h))-h*rho v*(snd p-w (v+h))+(z (v+h)-z v-h*rho v*w (v+h))) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [|exact L1'].
  eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [exact I1|]. rewrite Rabs_Ropp, !Rabs_mult, (Rabs_pos_eq h) by lra. apply Rmult_le_compat; try apply Rabs_pos; [apply Rmult_le_pos; [lra|apply Rabs_pos]| |exact I2]. apply Rmult_le_compat_l; [lra|apply rb]. }
set (zz := fst p-h*rho v*snd p) in *.
assert (S2 : Rabs (snd p+h*f v zz-w v) <= e0+h*M*(e0+h*M*e0+C*h*h)+C*h*h).
{ replace (snd p+h*f v zz-w v) with ((snd p-w (v+h))+h*(f v zz-f v (z v))+(w (v+h)-w v+h*f v (z v))) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [|exact L2'].
  eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [exact I2|]. rewrite Rabs_mult, (Rabs_pos_eq h), Rmult_assoc by lra. apply Rmult_le_compat_l; [lra|]. eapply Rle_trans; [apply fl|]. rewrite (Rminus_diag_eq v v), Rabs_R0, Rplus_0_l by reflexivity. apply Rmult_le_compat_l; [lra|exact S1]. }
assert (hMp : 0 <= h*M) by nra.
assert (G : e0+h*M*(e0+h*M*e0+C*h*h)+C*h*h <= 3*C*h*(T+h)*exp (3*M*(T+h))).
{ assert (EE : exp (3*M*(T+h)) = exp (3*M*T)*exp (3*(h*M))) by (rewrite <- exp_plus; f_equal; ring). rewrite EE.
  assert (E1 : 1+3*(h*M) <= exp (3*(h*M))). { destruct (Req_dec (3*(h*M)) 0) as [->|N]; [rewrite exp_0; lra|left; now apply exp_ineq1]. }
  assert (E2 := exp_ge1 (3*M*T) ltac:(apply Rmult_le_pos; lra)). set (X := exp (3*M*T)) in *. set (Y := exp (3*(h*M))) in *. set (k := h*M) in *.
  replace (3*C*h*(T+h)*(X*Y)) with (e0*Y+3*(C*h*h)*(X*Y)) by (unfold e0; ring). set (c := C*h*h) in *.
  assert (XY : 1 <= X*Y) by (apply Rle_trans with (1*1); [lra|apply Rmult_le_compat; lra]).
  assert (e0*(1+3*k) <= e0*Y) by (apply Rmult_le_compat_l; lra). assert (3*c*1 <= 3*c*(X*Y)) by (apply Rmult_le_compat_l; lra).
  assert (k*k <= k) by nra. assert (e0*(k*k) <= e0*k) by (apply Rmult_le_compat_l; lra). assert (k*c <= 1*c) by (apply Rmult_le_compat_r; lra). nra. }
split; [|lra]. eapply Rle_trans; [exact S1|]. eapply Rle_trans; [|exact G]. assert (0 <= h*M*(h*M*e0+C*h*h)) by (apply Rmult_le_pos; [exact hMp|]; assert (0 <= h*M*e0) by (apply Rmult_le_pos; lra); lra). lra.
Qed.

(* the motions which start in a square at the time u0 fill at least its area at the time u1 *)
Theorem room u0 u1 z0 w0 a s : u0 <= u1 -> 0 < a -> s < 4*a*a ->
  cont (fun z w => exists Z W, motion Z W /\ Z u1 = z /\ W u1 = w /\ Rabs (Z u0-z0) < a /\ Rabs (W u0-w0) < a) s.
Proof.
intros U ap Hs.
assert (D : exists d, 0 < d < a /\ s < 4*(a-d)*(a-d)).
{ destruct (Rle_dec s 0) as [N|N]. { exists (a/2). split; [lra|]. assert (0 < (a-a/2)*(a-a/2)) by (apply Rmult_lt_0_compat; lra). nra. }
  exists ((4*a*a-s)/(16*a)). assert (0 < (4*a*a-s)/(16*a)) by (apply Rdiv_lt_0_compat; lra). assert (E : (4*a*a-s)/(16*a)*(16*a) = 4*a*a-s) by (field; lra). set (d := (4*a*a-s)/(16*a)) in *. split; [split; [lra|]; nra|nra]. }
destruct D as (d & dp & Hd). set (b := a-d) in *. assert (bp : 0 < b) by (unfold b; lra).
set (T := u1-u0) in *. assert (TP : 0 <= T) by (unfold T; lra). set (W := Rabs w0+a+2*M*T). assert (WP : 0 <= W) by (unfold W; assert (X := Rabs_pos w0); nra).
set (C := M*(W+M)+M*(1+M*W)). assert (CP : 0 < C). { unfold C. assert (0 <= M*W) by nra. assert (0 < M*(W+M)) by (apply Rmult_lt_0_compat; lra). assert (0 < M*(1+M*W)) by (apply Rmult_lt_0_compat; lra). lra. }
set (X := exp (3*M*T)). assert (XP : 0 < X) by apply exp_pos.
(* number of steps *)
set (q := Rmin (/(M*(T+1))) (d/(3*C*(T+1)*(T+1)*X))). assert (qp : 0 < q). { apply Rmin_glb_lt; [apply Rinv_0_lt_compat; nra|]. apply Rdiv_lt_0_compat; [lra|]. repeat apply Rmult_lt_0_compat; lra. }
destruct (archimed_cor1 q qp) as (n & N & NP). assert (nR : 0 < INR n) by (apply lt_0_INR; lia). set (h := T/INR n). assert (hp : 0 <= h) by (apply dpos; lra).
assert (nh : INR n*h = T) by (unfold h; field; lra).
assert (hM : h*M <= 1). { unfold h. assert (Q := Rlt_le_trans _ _ _ N (Rmin_l _ _)). apply Rle_trans with (/INR n*(M*(T+1))). { unfold Rdiv. assert (0 < /INR n) by now apply Rinv_0_lt_compat. nra. }
  apply Rle_trans with (/(M*(T+1))*(M*(T+1))); [apply Rmult_le_compat_r; [nra|lra]|]. rewrite Rinv_l; [lra|nra]. }
assert (er : 3*C*h*T*X < d). { unfold h. assert (Q := Rlt_le_trans _ _ _ N (Rmin_r _ _)). assert (Y : 0 < 3*C*(T+1)*(T+1)*X) by (repeat apply Rmult_lt_0_compat; lra). apply Rmult_lt_compat_r with (r := 3*C*(T+1)*(T+1)*X) in Q; [|exact Y]. replace (d/(3*C*(T+1)*(T+1)*X)*(3*C*(T+1)*(T+1)*X)) with d in Q by (field; repeat split; lra).
  eapply Rle_lt_trans; [|exact Q]. replace (3*C*(T/INR n)*T*X) with (/INR n*(3*C*X*(T*T))) by (field; lra). apply Rmult_le_compat_l; [left; now apply Rinv_0_lt_compat|]. replace (3*C*(T+1)*(T+1)*X) with (3*C*X*((T+1)*(T+1))) by ring. apply Rmult_le_compat_l; [nra|nra]. }
set (Q := inr (Rect (z0-b) (z0+b) (w0-b) (w0+b))).
assert (K0 : Cont Q (4*b*b)). { intros s' Hs'. exists (Rect (z0-b) (z0+b) (w0-b) (w0+b) :: nil)%list. split; [simpl; repeat split; try lra; apply H|]. simpl. unfold area. simpl. lra. }
assert (K := bkn_cont u1 h n Q (4*b*b) K0 s Hd). refine (cont_mono _ _ s s _ (Rle_refl s) K). clear K K0.
intros z w I. destruct (exist rho f M M1 rb rl fb fl u1 z w) as (Z & V & H & EZ & EV). exists Z, V. split; [exact H|]. split; [exact EZ|]. split; [exact EV|].
set (p := bkn u1 h n (z,w)) in *. unfold Q, inr in I. simpl in I. destruct I as [I1 I2].
(* speed bound *)
assert (PV : forall j, Rabs (snd (bkn u1 h j (z,w))-w) <= M*(INR j*h)).
{ induction j as [|j IH]. { simpl. rewrite Rminus_diag_eq, Rabs_R0 by reflexivity. nra. } rewrite S_INR. cbn [bkn]. set (pj := bkn u1 h j (z,w)) in *. unfold bk. cbv zeta. simpl snd. match goal with |- Rabs (_+h*?F-w) <= _ => replace (snd pj+h*F-w) with ((snd pj-w)+h*F) by ring end.
  eapply Rle_trans; [apply Rabs_triang|]. rewrite (Rabs_mult h), (Rabs_pos_eq h) by lra. replace (M*((INR j+1)*h)) with (M*(INR j*h)+h*M) by ring. apply Rplus_le_compat; [exact IH|]. apply Rmult_le_compat_l; [lra|apply fb]. }
assert (Pn := PV n). fold p in Pn. rewrite nh in Pn.
assert (B : forall t, u1-INR n*h <= t <= u1 -> Rabs (V t) <= W).
{ intros t Ht. rewrite nh in Ht. assert (A := mvt_bound V (fun s => - f s (Z s)) t u1 M ltac:(lra) ltac:(intros x _; apply H) ltac:(intros x _; cbv beta; rewrite Rabs_Ropp; apply fb)). rewrite EV in A.
  assert (M*(u1-t) <= M*T) by (apply Rmult_le_compat_l; lra). apply Rabs_le_between in A. apply Rabs_le_between in Pn. unfold W. assert (R0 := Rle_abs w0). assert (R1 := Rle_abs (-w0)). rewrite Rabs_Ropp in R1. apply Rabs_le. unfold b in *. lra. }
destruct (scheme Z V u1 h W C H hp hM WP ltac:(unfold C; nra) ltac:(unfold C; nra) n B) as [S1 S2]. rewrite EZ, EV in S1, S2. fold p in S1, S2. rewrite nh in S1, S2. fold X in S1, S2. replace (u1-T) with u0 in S1, S2 by (unfold T; ring).
assert (S1' := Rle_lt_trans _ _ _ S1 er). assert (S2' := Rle_lt_trans _ _ _ S2 er). apply Rabs_lt_between in S1'. apply Rabs_lt_between in S2'. unfold b in *. split; apply Rabs_lt_between; lra.
Qed.
End Room.
