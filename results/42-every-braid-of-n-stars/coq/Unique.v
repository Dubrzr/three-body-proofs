(* Deux etoiles qui ont le meme etat a un instant ont le meme mouvement. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import LienOk Etoile.
Open Scope R_scope.
Definition D4 (s s':nat->R) := (s 0%nat-s' 0%nat)^2+(s 1%nat-s' 1%nat)^2+(s 2%nat-s' 2%nat)^2+(s 3%nat-s' 3%nat)^2.
Lemma ec2 s s' : (ec s s')^2<=4*D4 s s'.
Proof. unfold ec,D4. rewrite <- (pow2_abs (s 0%nat-s' 0%nat)),<- (pow2_abs (s 1%nat-s' 1%nat)),<- (pow2_abs (s 2%nat-s' 2%nat)),<- (pow2_abs (s 3%nat-s' 3%nat)). set (a:=Rabs (s 0%nat-_)). set (b:=Rabs (s 1%nat-_)). set (c:=Rabs (s 2%nat-_)). set (d:=Rabs (s 3%nat-_)).
 pose proof (pow2_ge_0 (a-b)). pose proof (pow2_ge_0 (a-c)). pose proof (pow2_ge_0 (a-d)). pose proof (pow2_ge_0 (b-c)). pose proof (pow2_ge_0 (b-d)). pose proof (pow2_ge_0 (c-d)). nra. Qed.
Lemma cont_rr (x y:R->R) t : continuous x t -> continuous y t -> 0<(x t)^2+(y t)^2 -> continuous (fun s => rr (x s) (y s)) t.
Proof. intros X Y H. unfold rr. apply (continuous_comp (fun s => (x s)^2+(y s)^2) (fun z => /sqrt z)).
 - apply (continuous_plus (fun s => (x s)^2) (fun s => (y s)^2)); [apply (continuous_comp x (fun z => z^2))|apply (continuous_comp y (fun z => z^2))]; auto; apply (ex_derive_continuous (fun z:R => z^2)); auto_derive; auto.
 - apply (ex_derive_continuous (fun z => /sqrt z)). auto_derive. split; auto. split; auto. apply Rgt_not_eq,sqrt_lt_R0,H. Qed.
Lemma cont_aE t : continuous aE t. Proof. apply (ex_derive_continuous aE). unfold aE. auto_derive. auto. Qed.
Definition sur (A B:R) (q:R->nat->R) := forall E, A<=E<=B -> vrai q E.
Lemma borne A B q : A<=B -> sur A B q -> exists M, 1<=M /\ forall E, A<=E<=B -> (forall r, (r<4)%nat -> Rabs (q E r)<=M) /\ rr (q E 0%nat-aE E) (q E 1%nat)<=M /\ rr (q E 0%nat+aE E) (q E 1%nat)<=M.
Proof. intros L H. assert (C: forall r, (r<4)%nat -> forall t, A<=t<=B -> continuous (fun s => q s r) t) by (intros r Hr t Ht; apply (ex_derive_continuous (fun s => q s r)); exists (champ t (q t) r); now apply H).
 destruct (majf (fun s => q s 0%nat) A B L (C 0%nat ltac:(lia))) as [M0 [P0 B0]]. destruct (majf (fun s => q s 1%nat) A B L (C 1%nat ltac:(lia))) as [M1 [P1 B1]]. destruct (majf (fun s => q s 2%nat) A B L (C 2%nat ltac:(lia))) as [M2 [P2 B2]]. destruct (majf (fun s => q s 3%nat) A B L (C 3%nat ltac:(lia))) as [M3 [P3 B3]].
 destruct (majf (fun s => rr (q s 0%nat-aE s) (q s 1%nat)) A B L) as [M4 [P4 B4]].
 { intros t Ht. apply (cont_rr (fun s => q s 0%nat-aE s) (fun s => q s 1%nat)). apply (continuous_minus (fun s => q s 0%nat) aE). now apply (C 0%nat); [lia|]. apply cont_aE. now apply (C 1%nat); [lia|]. apply (proj1 (H t Ht)). }
 destruct (majf (fun s => rr (q s 0%nat+aE s) (q s 1%nat)) A B L) as [M5 [P5 B5]].
 { intros t Ht. apply (cont_rr (fun s => q s 0%nat+aE s) (fun s => q s 1%nat)). apply (continuous_plus (fun s => q s 0%nat) aE). now apply (C 0%nat); [lia|]. apply cont_aE. now apply (C 1%nat); [lia|]. apply (proj1 (H t Ht)). }
 exists (1+M0+M1+M2+M3+M4+M5). split. lra. intros E HE. specialize (B0 E HE). specialize (B1 E HE). specialize (B2 E HE). specialize (B3 E HE). specialize (B4 E HE). specialize (B5 E HE). cbv beta in *. split; [|split].
 - intros r Hr. destruct r as [|[|[|[|r]]]]; try lia; lra.
 - pose proof (Rle_abs (rr (q E 0%nat-aE E) (q E 1%nat))). lra.
 - pose proof (Rle_abs (rr (q E 0%nat+aE E) (q E 1%nat))). lra. Qed.
Theorem unic A B q q' : A<=B -> sur A B q -> sur A B q' -> (forall r, (r<4)%nat -> q A r = q' A r) -> forall E, A<=E<=B -> forall r, (r<4)%nat -> q E r = q' E r.
Proof. intros L H H' Q. destruct (borne A B q L H) as [M1 [N1 K1]]. destruct (borne A B q' L H') as [M2 [N2 K2]]. set (M:=M1+M2). assert (HM: 1<=M) by (unfold M; lra). set (C:=112*M^5).
 set (d:=fun E r => champ E (q E) r-champ E (q' E) r).
 assert (LP: forall E, A<=E<=B -> forall r, (r<4)%nat -> Rabs (d E r)<=14*M^5*ec (q E) (q' E)).
 { intros E HE r Hr. destruct (K1 E HE) as (U1&U2&U3). destruct (K2 E HE) as (V1&V2&V3). unfold d. apply champ_lip; auto; unfold M; try lra. apply (H E HE). apply (H' E HE). intros r' Hr'. specialize (V1 r' Hr'). lra. }
 set (h:=fun E => D4 (q E) (q' E)*exp (-C*E)).
 set (dh:=fun E => (2*((q E 0%nat-q' E 0%nat)*d E 0%nat+(q E 1%nat-q' E 1%nat)*d E 1%nat+(q E 2%nat-q' E 2%nat)*d E 2%nat+(q E 3%nat-q' E 3%nat)*d E 3%nat)-C*D4 (q E) (q' E))*exp (-C*E)).
 assert (DH: forall t, A<=t<=B -> is_derive h t (dh t)).
 { intros t Ht. destruct (H t Ht) as [_ Dq]. destruct (H' t Ht) as [_ Dq']. assert (S: forall r, (r<4)%nat -> is_derive (fun s => (q s r-q' s r)^2) t (2*((q t r-q' t r)*d t r))).
   { intros r Hr. pose proof (is_derive_minus _ _ _ _ _ (Dq r Hr) (Dq' r Hr)) as Dm. replace (2*((q t r-q' t r)*d t r)) with (d t r*(2*(q t r-q' t r))) by ring. apply (is_derive_comp (fun z:R => z^2) (fun s => q s r-q' s r)); [auto_derive; auto; ring|exact Dm]. }
   assert (S4: is_derive (fun s => D4 (q s) (q' s)) t (2*((q t 0%nat-q' t 0%nat)*d t 0%nat+(q t 1%nat-q' t 1%nat)*d t 1%nat+(q t 2%nat-q' t 2%nat)*d t 2%nat+(q t 3%nat-q' t 3%nat)*d t 3%nat))).
   { unfold D4. replace (2*(_+_+_+_)) with (2*((q t 0%nat-q' t 0%nat)*d t 0%nat)+2*((q t 1%nat-q' t 1%nat)*d t 1%nat)+2*((q t 2%nat-q' t 2%nat)*d t 2%nat)+2*((q t 3%nat-q' t 3%nat)*d t 3%nat)) by ring. repeat apply (is_derive_plus (V:=R_NormedModule)); apply S; lia. }
   assert (Sx: is_derive (fun s => exp (-C*s)) t (-C*exp (-C*t))) by (auto_derive; auto; ring).
   unfold h,dh. pose proof (is_derive_mult _ _ t _ _ S4 Sx Rmult_comm) as Sm. unfold plus,mult in Sm; cbn in Sm. match goal with |- is_derive _ _ ?g => match type of Sm with is_derive _ _ ?v => replace g with v by ring end end. exact Sm. }
 assert (NG: forall t, A<=t<=B -> dh t<=0).
 { intros t Ht. unfold dh. pose proof (exp_pos (-C*t)) as X. assert (T: 2*((q t 0%nat-q' t 0%nat)*d t 0%nat+(q t 1%nat-q' t 1%nat)*d t 1%nat+(q t 2%nat-q' t 2%nat)*d t 2%nat+(q t 3%nat-q' t 3%nat)*d t 3%nat)<=C*D4 (q t) (q' t)).
   { set (n:=ec (q t) (q' t)). set (K:=14*M^5*n). assert (Z: forall r, (r<4)%nat -> (q t r-q' t r)*d t r<=Rabs (q t r-q' t r)*K). { intros r Hr. eapply Rle_trans. apply Rle_abs. rewrite Rabs_mult. apply Rmult_le_compat_l. apply Rabs_pos. now apply LP. }
     pose proof (Z 0%nat ltac:(lia)). pose proof (Z 1%nat ltac:(lia)). pose proof (Z 2%nat ltac:(lia)). pose proof (Z 3%nat ltac:(lia)). assert (n*K<=56*M^5*D4 (q t) (q' t)). { unfold K. replace (n*(14*M^5*n)) with (14*M^5*n^2) by ring. replace (56*M^5*D4 (q t) (q' t)) with (14*M^5*(4*D4 (q t) (q' t))) by ring. apply Rmult_le_compat_l. pose proof (pow_R1_Rle M 5 HM). lra. apply ec2. }
     unfold C. replace (n*K) with (Rabs (q t 0%nat-q' t 0%nat)*K+Rabs (q t 1%nat-q' t 1%nat)*K+Rabs (q t 2%nat-q' t 2%nat)*K+Rabs (q t 3%nat-q' t 3%nat)*K) in H4 by (unfold n,ec; ring). lra. }
   nra. }
 intros E HE r Hr. assert (X: h E<=h A). { apply (mono_neg h dh); [lra| |]; intros t Ht; [apply DH|apply NG]; lra. }
 assert (Z: D4 (q A) (q' A) = 0) by (unfold D4; rewrite !Q by lia; ring). unfold h in X. rewrite Z,Rmult_0_l in X. pose proof (exp_pos (-C*E)) as XE. assert (Y: D4 (q E) (q' E)<=0) by nra. unfold D4 in Y.
 pose proof (pow2_ge_0 (q E 0%nat-q' E 0%nat)) as Y0. pose proof (pow2_ge_0 (q E 1%nat-q' E 1%nat)) as Y1. pose proof (pow2_ge_0 (q E 2%nat-q' E 2%nat)) as Y2. pose proof (pow2_ge_0 (q E 3%nat-q' E 3%nat)) as Y3.
 assert (W: (q E r-q' E r)^2 = 0) by (destruct r as [|[|[|[|r]]]]; try lia; lra). assert (q E r-q' E r = 0) by (apply Rsqr_0_uniq; unfold Rsqr; lra). lra. Qed.
Theorem unic_arr A B q q' : A<=B -> sur A B q -> sur A B q' -> (forall r, (r<4)%nat -> q B r = q' B r) -> forall E, A<=E<=B -> forall r, (r<4)%nat -> q E r = q' E r.
Proof. intros L H H' Q E HE r Hr. assert (C: forall t, cos (-1*t+0) = cos t) by (intro t; replace (-1*t+0) with (-t) by ring; apply cos_neg).
 assert (T: forall f, sur A B f -> sur (-B) (-A) (tourne 1 1 (-1) 0 f)) by (intros f Hf t Ht; apply sym_vrai; try (left; reflexivity); try (right; reflexivity); [apply C|apply Hf; lra]).
 pose proof (unic (-B) (-A) _ _ ltac:(lra) (T q H) (T q' H')) as U. assert (U0: tourne 1 1 (-1) 0 q (-E) r = tourne 1 1 (-1) 0 q' (-E) r). { apply U; auto; [|lra]. intros r' Hr'. unfold tourne. replace (-1*-B+0) with B by ring. now rewrite Q. }
 unfold tourne in U0. replace (-1*-E+0) with E in U0 by ring. assert (N: sgn 1 1 (-1) r<>0) by (destruct r as [|[|[|r]]]; cbn [sgn]; lra). now apply Rmult_eq_reg_l in U0. Qed.
Theorem unique q q' E0 : etoile q -> etoile q' -> (forall r, (r<4)%nat -> q E0 r = q' E0 r) -> forall E r, (r<4)%nat -> q E r = q' E r.
Proof. intros H H' Q E r Hr. destruct (Rle_or_lt E0 E) as [L|L]. apply (unic E0 E q q'); auto; try lra; intros t _; auto. apply (unic_arr E E0 q q'); auto; try lra; intros t _; auto. Qed.
