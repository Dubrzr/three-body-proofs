(* La solution d'une equation polynomiale, a un instant quelconque, est analytique en les parametres du depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot Serie Ana. Import ListNotations. Open Scope R_scope.
(* le programme majorant : toutes les soustractions deviennent des additions *)
Definition mj (o:op) := match o with Su i j => Ad i j | Fa c i => Fa (Z.abs c) i | _ => o end.
Lemma okp_mj p : forall n, okp n p -> okp n (map mj p). Proof. induction p as [|o p IH]; intros n H; simpl; auto. destruct H as [H K]. split; auto. destruct o; exact H. Qed.
Lemma evp K p : forall n (e:R->env (nat->R)) (E:env (nat->R)), okp n p -> (forall i s k, (i<n)%nat -> (k<=K)%nat -> An (fun v => e v i s k) (E i s k)) -> forall i s k, (i<length p+n)%nat -> (k<=K)%nat -> An (fun v => evS p (e v) i s k) (evS (map mj p) E i s k).
Proof. induction p as [|o p IH]; intros n e E O H i s k Hi Hk. now apply H. destruct O as [O1 O2]. simpl length in Hi. unfold evS. cbn [map ev]. apply (IH (S n) (fun v => cs (opS o (e v)) (e v)) (cs (opS (mj o) E) E)); auto; [|lia]. intros j t l Hj Hl. destruct j as [|j]; [|apply H; lia]. cbn [cs].
 assert (M: forall i j s t, (i<n)%nat -> (j<n)%nat -> An (fun v => PS_mult (e v i s) (e v j t) l) (PS_mult (E i s) (E j t) l)). { intros a b s' t' Ha Hb. unfold PS_mult. apply (an_sum (fun m v => e v a s' m*e v b t' (l-m)%nat) (fun m => E a s' m*E b t' (l-m)%nat)). intros m Hm. apply an_m; apply H; auto; lia. }
 destruct o as [a b|a b|a b|a b|a b|c a]; cbn in O1 |- *; try destruct O1 as [O3 O4]; auto.
 - apply an_p; apply H; auto. - apply an_o; apply H; auto. - unfold sfa. rewrite abs_IZR. apply an_s. apply H; auto. Qed.
Lemma demi k : (1/2)^k<=1. Proof. induction k as [|k IH]; simpl. lra. assert (0<=(1/2)^k) by (apply pow_le; lra). lra. Qed.
Section F.
Variables (d:nat)(p:list op)(out:nat->nat).
Hypothesis Op : okp d p. Hypothesis Oo : forall i, (i<d)%nat -> (out i<length p+d)%nat. Hypothesis Pu : forallb puro p = true.
Notation q := (map mj p).
Lemma an_coef h (x0:R->env R) (X:env R) : 0<=h -> (forall i s, (i<d)%nat -> An (fun v => x0 v i s) (X i s)) -> forall k i s, (i<d)%nat -> An (fun v => coef d p out h (x0 v) i s k) (coef d q out h X i s k).
Proof. intros h0 H k. induction k as [k IH] using lt_wf_ind. intros i s Hi. destruct k as [|k]. apply (an_ext (fun v => x0 v i s)); [reflexivity|]. now apply H.
 rewrite coef_S by auto. apply (an_ext (fun v => (h*/INR (S k))*evS p (coef d p out h (x0 v)) (out i) s k)). intros v _. rewrite coef_S by auto. unfold Rdiv. ring. pose proof (lt_0_INR (S k) ltac:(lia)) as P. replace (h*evS q (coef d q out h X) (out i) s k/INR (S k)) with (Rabs (h*/INR (S k))*evS q (coef d q out h X) (out i) s k).
 apply an_s. apply (evp k p d (fun v => coef d p out h (x0 v)) (coef d q out h X)); auto. intros j t l Hj Hl. apply IH; auto. lia. rewrite Rabs_right. unfold Rdiv. ring. apply Rle_ge,Rmult_le_pos; auto. now apply Rlt_le,Rinv_0_lt_compat. Qed.
Lemma coef_borne M : 0<=M -> exists h, 0<h /\ forall x0:env R, (forall i s, (i<d)%nat -> Rabs (x0 i s)<=M) -> forall N i s, (i<d)%nat -> Nf (coef d q out h x0 i s) N<=M+1.
Proof. intro M0. destruct (evS_b q d (M+1) (okp_mj p d Op) ltac:(lra)) as [M' [M1 H]]. set (h := /(M'+1)). assert (h0: 0<h) by (unfold h; apply Rinv_0_lt_compat; lra). assert (hM: h*M'<=1). { assert (h*(M'+1) = 1) by (unfold h; field; lra). lra. }
 assert (Oq: forall i, (i<d)%nat -> (out i<length q+d)%nat) by (intros i Hi; rewrite map_length; auto). exists h. split; auto. intros x0 X0. set (c := coef d q out h x0).
 induction N as [|N IH]; intros i s Hi. - unfold Nf. simpl. unfold c. rewrite coef_0. pose proof (X0 i s Hi). lra.
 - unfold Nf. rewrite decomp_sum by lia. simpl pred. unfold c at 1. rewrite coef_0.
   assert (K: sum_f_R0 (fun k => Rabs (c i s (S k))) N<=h*Nf (evS q c (out i) s) N).
   { unfold Nf. rewrite scal_sum. apply sum_Rle. intros k _. unfold c at 1. rewrite coef_S by auto. fold c. set (y := evS q c (out i) s k). pose proof (pos_INR k) as Pk. rewrite S_INR. unfold Rdiv. rewrite !Rabs_mult,(Rabs_right h) by lra. rewrite (Rabs_right (/(INR k+1))) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra).
     assert (I1: /(INR k+1)<=1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra). assert (Q: 0<=h*Rabs y) by (apply Rmult_le_pos; [lra|apply Rabs_pos]). rewrite (Rmult_comm (Rabs y) h). rewrite <- (Rmult_1_r (h*Rabs y)) at 2. now apply Rmult_le_compat_l. }
   pose proof (H c N IH (out i) s (Oq i Hi)) as L. pose proof (Rmult_le_compat_l h _ _ ltac:(lra) L). pose proof (X0 i s Hi). lra. Qed.
(* un choix commun pour les d composantes *)
Lemma petits n (F:nat->R->R) x y s0 e : x<=s0<=y -> 0<e -> (forall i, (i<n)%nat -> Ana (F i) x y s0) -> exists r0, 0<r0 /\ forall rho, 0<rho<=r0 -> exists ff:nat->R->R, forall i, (i<n)%nat -> An (ff i) (Rabs (F i s0)+e) /\ forall v, Rabs v<1 -> x<=s0+rho*v<=y -> F i (s0+rho*v) = ff i v.
Proof. intros Hs e0. induction n as [|n IH]; intro H. exists 1. split. lra. intros rho _. exists (fun _ _ => 0). intros i Hi. lia. destruct IH as [r1 [R1 H1]]. intros; apply H; lia. destruct (ana_petit _ _ _ _ (H n ltac:(lia)) Hs e e0) as [r2 [R2 H2]]. exists (Rmin r1 r2). split. now apply Rmin_pos. intros rho Hr. pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2). destruct (H1 rho ltac:(lra)) as [ff Hf]. destruct (H2 rho ltac:(lra)) as [g Hg].
 exists (fun i => if Nat.eqb i n then g else ff i). intros i Hi. destruct (Nat.eqb_spec i n) as [->|N]. exact Hg. apply Hf. lia. Qed.
Variables (z:R->R->nat->R)(x y s0:R).
Hypothesis Hs : x<=s0<=y. Hypothesis Sz : forall s, x<=s<=y -> forall A B, sv d p out (z s) A B.
Lemma flot_loc M : 0<=M -> exists h, 0<h /\ forall t1 tau, (forall i, (i<d)%nat -> Ana (fun s => z s t1 i) x y s0) -> (forall i, (i<d)%nat -> Rabs (z s0 t1 i)+1<=M) -> Ana tau x y s0 -> Rabs (tau s0-t1)<=h/4 -> forall i, (i<d)%nat -> Ana (fun s => z s (tau s) i) x y s0.
Proof. intro M0. destruct (coef_borne M M0) as [h [h0 CB]]. exists h. split; auto. intros t1 tau A1 B1 At Dt i Hi. destruct (petits d (fun i s => z s t1 i) x y s0 1 Hs ltac:(lra) A1) as [r1 [R1 H1]].
 assert (At': Ana (fun s => tau s-t1) x y s0) by (apply ana_o; auto; apply ana_c). destruct (ana_petit _ _ _ _ At' Hs (h/4) ltac:(lra)) as [r2 [R2 H2]]. set (rho := Rmin r1 r2). assert (R0: 0<rho) by (now apply Rmin_pos). destruct (H1 rho (conj R0 (Rmin_l _ _))) as [ff Hf]. destruct (H2 rho (conj R0 (Rmin_r _ _))) as [g [Ag Eg]].
 assert (Ag': An (fun v => /h*g v) (1/2)). { apply (an_le _ (Rabs (/h)*(Rabs (tau s0-t1)+h/4))); [|now apply an_s]. rewrite Rabs_right by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rmult_le_reg_l with h; auto. rewrite <- Rmult_assoc,Rinv_r by lra. lra. }
 set (x0 := fun (v:R) (i:nat) (s:bool) => ff i v). set (X := fun (i:nat) (s:bool) => Rabs (z s0 t1 i)+1). assert (AX: forall i s, (i<d)%nat -> An (fun v => x0 v i s) (X i s)) by (intros j s Hj; apply (Hf j Hj)).
 assert (CX: forall N i s, (i<d)%nat -> Nf (coef d q out h X i s) N<=M+1). { intros N j s Hj. apply CB; auto. intros l t Hl. unfold X. rewrite Rabs_right. auto. pose proof (Rabs_pos (z s0 t1 l)). lra. }
 pose proof (an_coef h x0 X ltac:(lra) AX) as AC. set (B := fun k => coef d q out h X i false k). assert (Bp: forall k, 0<=B k) by (intro k; exact (an_pos _ _ (AC k i false Hi))).
 assert (SB: forall K, sum_f_R0 B K<=M+1). { intro K. apply Rle_trans with (Nf (coef d q out h X i false) K); auto. apply sum_Rle. intros k _. apply Rle_abs. }
 exists rho,(fun v => Series (fun k => coef d p out h (x0 v) i false k*(/h*g v)^k)),(M+1). split; auto. split.
 - apply (an_ser (fun k v => coef d p out h (x0 v) i false k*(/h*g v)^k) (fun k => B k*(1/2)^k)). intro k. apply (an_m (fun v => coef d p out h (x0 v) i false k) (fun v => (/h*g v)^k)). now apply AC. now apply an_pow. intro K. apply Rle_trans with (sum_f_R0 B K); auto. apply sum_Rle. intros k _. rewrite <- (Rmult_1_r (B k)) at 2. apply Rmult_le_compat_l; auto. apply demi.
 - intros v Hv Hx. set (s := s0+rho*v) in *. assert (Bc: bde d (coef d p out h (x0 v))). { intros j t Hj. exists (M+1). intro N. apply Rle_trans with (Nf (coef d q out h X j t) N); auto. apply Nf_le. intros k _. apply Rle_trans with (coef d q out h X j t k). exact (an_b _ _ v (AC k j t Hj) Hv). apply Rle_abs. }
   pose proof (sol_Y d p out Op Oo h (x0 v) Bc h0) as SY. set (f := fun (t:R) (j:nat) => Y d p out h (x0 v) (t/h) j false). assert (Sf: sv d p out f (-h) h). { intros t Ht j Hj. evar_last. apply (SY t Ht j false Hj). unfold ch,champ. now apply ev_pur. }
   assert (Sg: sv d p out (fun t => z s (t+t1)) (-h) h). { pose proof (sv_dec d p out Pu (z s) (-h+t1) (h+t1) (-t1) (Sz s Hx _ _)) as Q. replace (-h+t1+-t1) with (-h) in Q by ring. replace (h+t1+-t1) with h in Q by ring. apply (sv_ext d p out Op Oo Pu (fun t => z s (t- -t1))); auto. intros t _ j _. f_equal. ring. }
   pose proof (Eg v Hv Hx) as Et. fold s in Et. assert (Gb: Rabs (g v)<=h/2) by (pose proof (an_b _ _ v Ag Hv); lra). apply Rabs_le_between in Gb.
   pose proof (sv_u d p out Op Oo Pu _ _ (-h) h 0 Sg Sf ltac:(lra)) as U. specialize (U ltac:(intros j Hj; unfold f; replace (0/h) with 0 by (unfold Rdiv; ring); rewrite Y0,Rplus_0_l; unfold x0; exact (proj2 (Hf j Hj) v Hv Hx)) (g v) ltac:(lra) i Hi). cbv beta in U. rewrite <- Et in U at 1. replace (tau s-t1+t1) with (tau s) in U by ring. rewrite U. unfold f,Y,PSeries. apply Series_ext. intro k. unfold Rdiv. rewrite (Rmult_comm (g v)). reflexivity. Qed.
Theorem flot_ana tau : (forall i, (i<d)%nat -> Ana (fun s => z s 0 i) x y s0) -> (forall T, exists A, forall t i, Rabs t<=T -> (i<d)%nat -> Rabs (z s0 t i)<=A) -> Ana tau x y s0 -> forall i, (i<d)%nat -> Ana (fun s => z s (tau s) i) x y s0.
Proof. intros A0 Bo At. set (T := Rabs (tau s0)). destruct (Bo T) as [A HA]. destruct (flot_loc (Rabs A+1) ltac:(pose proof (Rabs_pos A); lra)) as [h [h0 L]]. assert (HA': forall t i, Rabs t<=T -> (i<d)%nat -> Rabs (z s0 t i)+1<=Rabs A+1) by (intros t i Ht Hi; pose proof (HA t i Ht Hi); pose proof (Rle_abs A); lra).
 assert (G: forall n t, Rabs t<=T -> Rabs t<=INR n*(h/4) -> forall i, (i<d)%nat -> Ana (fun s => z s t i) x y s0).
 { induction n as [|n IH]; intros t T1 T2 i Hi. simpl in T2. rewrite Rmult_0_l in T2. pose proof (Rabs_pos t). assert (t = 0) by (destruct (Req_dec t 0) as [|N]; auto; pose proof (Rabs_pos_lt t N); lra). subst t. now apply A0.
   set (t' := t*(INR n/(INR n+1))). pose proof (pos_INR n) as Pn. rewrite S_INR in T2. assert (Q: Rabs (INR n/(INR n+1)) = INR n/(INR n+1)) by (apply Rabs_right,Rle_ge,Rmult_le_pos; [auto|apply Rlt_le,Rinv_0_lt_compat; lra]). assert (Q1: INR n/(INR n+1)<=1) by (apply Rmult_le_reg_r with (INR n+1); [lra|unfold Rdiv; rewrite Rmult_assoc,Rinv_l; lra]). assert (Q0: 0<=INR n/(INR n+1)) by (rewrite <- Q; apply Rabs_pos). pose proof (Rabs_pos t) as Tp.
   assert (T3: Rabs t'<=T) by (unfold t'; rewrite Rabs_mult,Q; nra). assert (T4: Rabs t'<=INR n*(h/4)). { unfold t'. rewrite Rabs_mult,Q. replace (INR n*(h/4)) with ((INR n+1)*(h/4)*(INR n/(INR n+1))) by (field; lra). now apply Rmult_le_compat_r. }
   apply (L t' (fun _ => t)); auto. apply ana_c. replace (t-t') with (t*/(INR n+1)) by (unfold t'; field; lra). rewrite Rabs_mult,(Rabs_right (/(INR n+1))) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). replace (h/4) with ((INR n+1)*(h/4)*/(INR n+1)) by (field; lra). apply Rmult_le_compat_r; auto. apply Rlt_le,Rinv_0_lt_compat; lra. }
 destruct (nfloor_ex (T/(h/4))) as [n [_ Hn]]. apply Rmult_le_pos; [apply Rabs_pos|apply Rlt_le,Rinv_0_lt_compat; lra]. intros i Hi. apply (L (tau s0)); auto.
 - apply (G (S n)). apply Rle_refl. rewrite S_INR. fold T. apply Rmult_le_reg_r with (/(h/4)). apply Rinv_0_lt_compat; lra. rewrite Rmult_assoc,Rinv_r by lra. unfold Rdiv at 1 in Hn. lra. - intros j Hj. apply HA'; auto. unfold T. lra. - replace (tau s0-tau s0) with 0 by ring. rewrite Rabs_R0. lra. Qed.
End F.
