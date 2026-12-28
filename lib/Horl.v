(* L'horloge : une fonction de derivee minoree par 1/M > 0 a une reciproque, derivable. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Gen5 Flot Mot. Open Scope R_scope.
Section I.
Variables (h la:R->R)(a b M:R). Hypotheses (ab:a<b)(Mp:0<M)(Dh:forall t, a<=t<=b -> is_derive h t (la t))(L:forall t, a<=t<=b -> /M<=la t).
Lemma crois s t : a<=s<=t -> t<=b -> (t-s)/M<=h t-h s.
Proof. intros Hs Ht. pose proof (mono_neg (fun t => /M*t-h t) (fun t => /M*1-la t) s t ltac:(lra)) as Q. cbv beta in Q. assert (/M*t-h t<=/M*s-h s); [|unfold Rdiv; lra]. apply Q.
 - intros u Hu. apply dsub. apply dsca. apply (is_derive_id (K:=R_AbsRing)). apply Dh. lra. - intros u Hu. pose proof (L u ltac:(lra)). lra. Qed.
Definition inv (y:R) : R := real (Lub_Rbar (fun s => a<=s<=b /\ h s<=y)).
Lemma strict s t : a<=s<t -> t<=b -> h s<h t. Proof. intros Hs Ht. pose proof (crois s t ltac:(lra) Ht) as Q. assert (0<(t-s)/M) by (apply Rdiv_lt_0_compat; lra). lra. Qed.
Lemma inv_h s : a<=s<=b -> inv (h s) = s.
Proof. intro Hs. unfold inv. rewrite (is_lub_Rbar_unique _ (Finite s)); [reflexivity|]. split.
 - intros u [Hu Hh]. simpl. destruct (Rle_lt_dec u s) as [|K]; auto. pose proof (strict s u ltac:(lra) ltac:(lra)). lra. - intros m Hm. apply (Hm s). split; lra. Qed.
Lemma surj y : h a<=y<=h b -> exists s, a<=s<=b /\ h s = y.
Proof. intro Hy. apply (tvi h a b y); auto. lra. intros t Ht. eapply cont_der. now apply Dh. Qed.
Lemma d_inv s : a<s<b -> is_derive inv (h s) (/la s).
Proof. intro Hs. pose proof (L s ltac:(lra)) as Ls. assert (iM: 0</M) by (now apply Rinv_0_lt_compat). assert (l0: 0<la s) by lra. apply is_derive_Reals. intros eps Heps.
 assert (M2: 0<M*M) by nra. set (e' := eps/(M*M)). assert (Ee: 0<e') by (now apply Rdiv_lt_0_compat). destruct (proj1 (is_derive_Reals h s (la s)) (Dh s ltac:(lra)) e' Ee) as [d Hd]. pose proof (cond_pos d) as dp.
 pose proof (strict a s ltac:(lra) ltac:(lra)) as e1. pose proof (strict s b ltac:(lra) ltac:(lra)) as e2.
 assert (Dp: 0<Rmin (d/M) (Rmin (h s-h a) (h b-h s))). { apply Rmin_glb_lt. now apply Rdiv_lt_0_compat. apply Rmin_glb_lt; lra. }
 exists (mkposreal _ Dp). intros H H0 HH. cbn [pos] in HH. pose proof (Rmin_l (d/M) (Rmin (h s-h a) (h b-h s))) as m1. pose proof (Rmin_r (d/M) (Rmin (h s-h a) (h b-h s))) as m2. pose proof (Rmin_l (h s-h a) (h b-h s)) as m3. pose proof (Rmin_r (h s-h a) (h b-h s)) as m4. pose proof (Rle_abs H) as a1. pose proof (Rle_abs (-H)) as a2. rewrite Rabs_Ropp in a2.
 destruct (surj (h s+H) ltac:(lra)) as [s' [Hs' Es]]. rewrite <- Es. rewrite !inv_h by lra. set (k := s'-s). assert (k0: k<>0). { unfold k. intro Z. assert (s' = s) by lra. subst s'. lra. }
 assert (Q: /M<=H/k /\ Rabs k<=M*Rabs H).
 { assert (G: forall x y, 0<x -> x/M<=y -> /M<=y/x). { intros x y Hx Hy. apply Rmult_le_reg_r with x; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. unfold Rdiv in Hy. lra. } assert (G2: forall x y, 0<x -> x/M<=y -> x<=M*y). { intros x y Hx Hy. apply Rmult_le_reg_r with (/M); auto. replace (M*y*/M) with y by (field; lra). exact Hy. }
   destruct (Rle_lt_dec s' s) as [K|K].
   - assert (K': 0< -k) by (unfold k in *; lra). pose proof (crois s' s ltac:(lra) ltac:(lra)) as C. replace (s-s') with (-k) in C by (unfold k; ring). replace (h s-h s') with (-H) in C by lra. split. replace (H/k) with (-H/ -k) by (field; exact k0). now apply G. rewrite (Rabs_left k) by lra. assert (0<= -H). { eapply Rle_trans; [|exact C]. apply Rlt_le. now apply Rdiv_lt_0_compat. } rewrite (Rabs_left1 H) by lra. now apply G2.
   - assert (K': 0<k) by (unfold k; lra). pose proof (crois s s' ltac:(lra) ltac:(lra)) as C. fold k in C. replace (h s'-h s) with H in C by lra. split. now apply G. rewrite (Rabs_right k) by lra. assert (0<=H). { eapply Rle_trans; [|exact C]. apply Rlt_le. now apply Rdiv_lt_0_compat. } rewrite (Rabs_right H) by lra. now apply G2. }
 destruct Q as [Q1 Q2]. assert (Kd: Rabs k<d). { eapply Rle_lt_trans; [exact Q2|]. replace (pos d) with (M*(d/M)) by (field; lra). apply Rmult_lt_compat_l; lra. }
 pose proof (Hd k k0 Kd) as R. replace (s+k) with s' in R by (unfold k; ring). rewrite Es in R. replace (h s+H-h s) with H in R by ring. set (q := H/k) in *. assert (q0: 0<q) by lra.
 replace (k/H) with (/q) by (unfold q; field; auto). replace (/q-/la s) with (-(q-la s)*(/q*/la s)) by (field; lra). rewrite Rabs_mult,Rabs_Ropp.
 assert (iq: 0</q<=M). { split. now apply Rinv_0_lt_compat. rewrite <- (Rinv_inv M). now apply Rinv_le_contravar. } assert (il: 0</la s<=M). { split. now apply Rinv_0_lt_compat. rewrite <- (Rinv_inv M). now apply Rinv_le_contravar. }
 rewrite (Rabs_right (/q*/la s)) by nra. assert (P: /q*/la s<=M*M) by nra. assert (P0: 0</q*/la s) by nra. eapply Rle_lt_trans. apply Rmult_le_compat_l. apply Rabs_pos. exact P. replace eps with (e'*(M*M)) by (unfold e'; field; lra). now apply Rmult_lt_compat_r. Qed.
End I.
