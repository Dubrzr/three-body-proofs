(* La chaine la moins chere d'une classe a spineur suit, pas a pas, les lois de Newton discretisees. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Exis30 Euler30 Etat30 Conv30 Spin31 Exis31 Loc31. Open Scope R_scope.
Lemma pm_dt e u x : (e<3)%nat -> 0<dt e u x -> exists k, 0<k /\ forall z:vec, (forall i, (i<10)%nat -> Rabs (z i-x i)<=k) -> 0<dt e u z.
Proof. intros He H. set (B := Rabs (l1 e u)+Rabs (l2 e u)+1). pose proof (Rabs_pos (l1 e u)). pose proof (Rabs_pos (l2 e u)). exists (dt e u x/(2*B)). assert (B0: 0<B) by (unfold B; lra). split. apply Rdiv_lt_0_compat; lra. intros z Hz. set (k := dt e u x/(2*B)) in *. assert (kB: k*B = dt e u x/2) by (unfold k; field; lra). assert (k0: 0<k) by (apply Rdiv_lt_0_compat; lra).
 assert (A1: Rabs (l1 e z-l1 e x)<=k) by (unfold l1; apply Hz; lia). assert (A2: Rabs (l2 e z-l2 e x)<=k) by (unfold l2; apply Hz; lia). assert (E: dt e u z = dt e u x+(l1 e u*(l1 e z-l1 e x)+l2 e u*(l2 e z-l2 e x))) by (unfold dt; ring). rewrite E.
 assert (P: Rabs (l1 e u*(l1 e z-l1 e x)+l2 e u*(l2 e z-l2 e x))<=k*(Rabs (l1 e u)+Rabs (l2 e u))). { eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult. rewrite Rmult_plus_distr_l,!(Rmult_comm k). apply Rplus_le_compat; apply Rmult_le_compat_l; auto. } apply Rabs_le_between in P. unfold B in kB. nra. Qed.
Lemma pm_xi u x : 0<xi u x -> exists k, 0<k /\ forall z:vec, dw x z<=k^2 -> 0<xi u z.
Proof. intro H. set (B := Rabs (wa u)+Rabs (wb u)+Rabs (wc u)+Rabs (wd u)+1). pose proof (Rabs_pos (wa u)). pose proof (Rabs_pos (wb u)). pose proof (Rabs_pos (wc u)). pose proof (Rabs_pos (wd u)). assert (B0: 0<B) by (unfold B; lra). exists (xi u x/(2*B)). split. apply Rdiv_lt_0_compat; lra. intros z Hz. set (k := xi u x/(2*B)) in *. assert (kB: k*B = xi u x/2) by (unfold k; field; lra). assert (k0: 0<k) by (apply Rdiv_lt_0_compat; lra).
 destruct (dw_c x z k ltac:(lra) Hz) as [a1 [a2 [a3 a4]]]. assert (E: xi u z = xi u x+(wa u*(wa z-wa x)+wb u*(wb z-wb x)+(wc u*(wc z-wc x)+wd u*(wd z-wd x)))) by (unfold xi; ring). rewrite E.
 assert (P: Rabs (wa u*(wa z-wa x)+wb u*(wb z-wb x)+(wc u*(wc z-wc x)+wd u*(wd z-wd x)))<=k*(Rabs (wa u)+Rabs (wb u)+(Rabs (wc u)+Rabs (wd u)))). { eapply Rle_trans; [apply Rabs_triang|]. rewrite (Rmult_plus_distr_l k (Rabs (wa u)+Rabs (wb u))). apply Rplus_le_compat; (eapply Rle_trans; [apply Rabs_triang|]); rewrite !Rabs_mult,Rmult_plus_distr_l,!(Rmult_comm k); apply Rplus_le_compat; apply Rmult_le_compat_l; auto using Rabs_pos. }
 apply Rabs_le_between in P. unfold B in kB. nra. Qed.
Lemma xi_pos x y : spr x -> spr y -> (forall e, (e<3)%nat -> 0<dt e x y) -> 0<=xi x y -> 0<xi x y.
Proof. intros A B H K. destruct K as [K|K]; auto. exfalso. apply (xi_nz x y A B); auto. pose proof (H 0%nat ltac:(lia)). pose proof (H 1%nat ltac:(lia)). pose proof (H 2%nat ltac:(lia)). lra. Qed.
(* un point voisin de x reste relie aux deux voisins de x *)
Theorem loc_deux x u v : relS x -> spr u -> spr v -> (forall e, (e<3)%nat -> 0<dt e u x) -> 0<xi u x -> (forall e, (e<3)%nat -> 0<dt e x v) -> 0<xi x v -> exists r, 0<r /\ forall y:vec, (forall i, (i<4)%nat -> Rabs (y i-x i)<=r) -> exists z, relS z /\ ext4 z y /\ (forall e, (e<3)%nat -> 0<dt e u z) /\ 0<xi u z /\ (forall e, (e<3)%nat -> 0<dt e z v) /\ 0<xi z v.
Proof. intros Rx Su Sv H1 X1 H2 X2. assert (Q: forall w, (forall e, (e<3)%nat -> 0<dt e w x) -> 0<xi w x -> exists k, 0<k /\ forall z:vec, (forall i, (i<10)%nat -> Rabs (z i-x i)<=k) -> dw x z<=k^2 -> (forall e, (e<3)%nat -> 0<dt e w z) /\ 0<xi w z).
 { intros w Hw Xw. destruct (pm_dt 0 w x ltac:(lia) (Hw 0%nat ltac:(lia))) as [a [a0 Ha]]. destruct (pm_dt 1 w x ltac:(lia) (Hw 1%nat ltac:(lia))) as [b [b0 Hb]]. destruct (pm_dt 2 w x ltac:(lia) (Hw 2%nat ltac:(lia))) as [c [c0 Hc]]. destruct (pm_xi w x Xw) as [d [d0 Hd]]. exists (Rmin a (Rmin b (Rmin c d))). set (k := Rmin a (Rmin b (Rmin c d))). assert (k0: 0<k) by (repeat apply Rmin_glb_lt; auto).
   assert (ka: k<=a) by apply Rmin_l. assert (kb: k<=b) by (eapply Rle_trans; [apply Rmin_r|apply Rmin_l]). assert (kc: k<=c) by (eapply Rle_trans; [apply Rmin_r|eapply Rle_trans; [apply Rmin_r|apply Rmin_l]]). assert (kd: k<=d) by (eapply Rle_trans; [apply Rmin_r|eapply Rle_trans; [apply Rmin_r|apply Rmin_r]]).
   split; auto. intros z Hz Dz. split. apply t3; [apply Ha|apply Hb|apply Hc]; intros i Hi; (eapply Rle_trans; [now apply Hz|auto]). apply Hd. eapply Rle_trans; [exact Dz|]. apply pow_incr. lra. }
 destruct (Q u H1 X1) as [k1 [k10 K1]]. destruct (Q v) as [k2 [k20 K2]]. intros e He. rewrite dt_sy. now apply H2. now rewrite xi_sy. set (k := Rmin k1 k2). assert (k0: 0<k) by now apply Rmin_glb_lt. pose proof (Rmin_l k1 k2) as l1_. pose proof (Rmin_r k1 k2) as l2_. fold k in l1_,l2_.
 destruct (loc_rel x k Rx k0) as [r [r0 Hr]]. exists r. split; auto. intros y Hy. destruct (Hr y Hy) as [z [Rz [Ez [C1 [C2 _]]]]]. exists z. split; auto. split; auto.
 destruct (K1 z) as [A1 A2]. intros i Hi. eapply Rle_trans; [now apply C1|auto]. eapply Rle_trans; [exact C2|]. apply pow_incr. lra. destruct (K2 z) as [B1 B2]. intros i Hi. eapply Rle_trans; [now apply C1|auto]. eapply Rle_trans; [exact C2|]. apply pow_incr. lra.
 split; auto. split; auto. split. intros e He. rewrite dt_sy. now apply B1. now rewrite xi_sy. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Cst := (Cst m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation acc := (acc m1 m2 m3). Notation dW := (dW m1 m2 m3).
Section E.
Variables (dl h tau M d : R) (n : nat) (X Y : nat->R) (Z : nat->nat->R).
Hypotheses (Hdl : 0<dl) (Hh : 0<h) (A : admS n X Y tau Z) (Hmin : forall tau' Z', admS n X Y tau' Z' -> Cst dl h tau n Z<=Cst dl h tau' n Z') (HM : Cst dl h tau n Z<=M).
Theorem energie_moyS : som n (fun j => Kq (dfr (Z j) (Z (S j)))) = tau^2*som n (fun j => W dl (Z j)+h).
Proof. destruct A as [[t0 [A1 [A2 A3]]] A4]. set (a := som n (fun j => Kq (dfr (Z j) (Z (S j))))). set (b := som n (fun j => W dl (Z j)+h)). assert (Q: -a/tau^2+b = 0).
 { apply (fermat (fun s => a*/s+s*b) tau _ tau t0). evar_last. auto_derive. lra. reflexivity. field. lra. intros s Hs. apply Rabs_lt_between in Hs. pose proof (Hmin s Z ltac:(split; [split; [lra|split; [exact A1|split; auto]]|exact A4])) as H. rewrite !Cst_tau in H. exact H. }
 replace a with (tau^2*(a/tau^2)) by (field; lra). f_equal. unfold Rdiv in *. lra. Qed.
Hypotheses (d0 : 0<d) (Hd : forall j e, (j<=n)%nat -> (e<3)%nat -> d<=ns e (Z j)) (Hs : forall e, (e<3)%nat -> 8*Ms*M*tau<=mu e*d^2).
Lemma prod_stS j : (j<n)%nat -> (forall e, (e<3)%nat -> 0<dt e (Z j) (Z (S j))) /\ 0<xi (Z j) (Z (S j)).
Proof. intro Hj. destruct A as [[t0 [A1 _]] [[B1 B2] _]]. assert (Q: forall e, (e<3)%nat -> 0<dt e (Z j) (Z (S j))). { intros e He. apply prod_pos; auto. apply A1; lia. apply A1; lia. now apply A1. apply (cote_pas m1 m2 m3 M1 M2 M3 dl h tau M n Z Hdl Hh t0 A1 HM e d j); auto. } split; auto. apply xi_pos; auto. apply B1; lia. Qed.
Theorem eulerS j : (S j<n)%nat -> forall i, (i<4)%nat -> Z (S (S j)) i-Z (S j) i = Z (S j) i-Z j i+tau^2*acc dl (Z (S j)) i.
Proof. intro Hj. destruct A as [[t0 [[C1 C2] [A2 A3]]] [[B1 B2] [B3 B4]]]. set (x := Z (S j)). assert (Rx: rel x) by (apply C1; lia). assert (Sx: spr x) by (apply B1; lia).
 assert (Var: forall y, Dq (fun i => /tau*dfr (Z j) x i+-/tau*dfr x (Z (S (S j))) i+tau*acc dl x i) y = 0).
 { intro y. rewrite Dq_3,Dacc by auto. set (xs := fun s i => x i+s*y i). assert (Ds: forall s i, (i<4)%nat -> is_derive (fun s => xs s i) s (y i)) by (intros s i _; unfold xs; auto_derive; auto; ring).
   set (G := fun s => (Kq (dfr (Z j) (xs s))*/tau+Kq (dfr (xs s) (Z (S (S j))))*/tau)+tau*W dl (xs s)). assert (E0: ext4 (xs 0) x) by (intros i _; unfold xs; ring).
   assert (DG: is_derive G 0 (Dq (dfr (Z j) x) y*/tau+-Dq (dfr x (Z (S (S j)))) y*/tau+tau*dW dl x y)).
   { unfold G. apply (is_derive_plus (V:=R_NormedModule)). apply (is_derive_plus (V:=R_NormedModule)).
     - evar_last. apply (dml (fun s => Kq (dfr (Z j) (xs s)))). apply (dK_ m1 m2 m3 M1 M2 M3 (fun s => dfr (Z j) (xs s)) y). intros i Hi. unfold dfr. evar_last. apply (is_derive_minus (fun s => xs s i) (fun _ => Z j i)). now apply Ds. apply dcst. unfold minus,plus,opp; simpl. eqR. ring. eqR. f_equal. unfold Base30.Dq,tr. cbn [s1 s2]. unfold dfr,xs. rewrite !Rmult_0_l,!Rplus_0_r. reflexivity.
     - evar_last. apply (dml (fun s => Kq (dfr (xs s) (Z (S (S j)))))). apply (dK_ m1 m2 m3 M1 M2 M3 (fun s => dfr (xs s) (Z (S (S j)))) (fun i => -y i)). intros i Hi. unfold dfr. evar_last. apply (is_derive_minus (fun _ => Z (S (S j)) i) (fun s => xs s i)). apply dcst. now apply Ds. unfold minus,plus,opp; simpl. eqR. ring. eqR. rewrite (Dq_op m1 m2 m3 M1 M2 M3). f_equal. f_equal. unfold Base30.Dq,tr. cbn [s1 s2]. unfold dfr,xs. rewrite !Rmult_0_l,!Rplus_0_r. reflexivity.
     - evar_last. apply (is_derive_scal (fun s => W dl (xs s)) 0 tau). apply (dW_ m1 m2 m3 dl xs y 0). intros; now apply Ds. intros e He. destruct (s_ext e _ _ E0) as [_ [_ ->]]. now apply Rx. eqR. f_equal. unfold Base30.dW,tr. destruct (s_ext 0 _ _ E0) as [-> [-> ->]]. destruct (s_ext 1 _ _ E0) as [-> [-> ->]]. now destruct (s_ext 2 _ _ E0) as [-> [-> ->]]. }
   assert (Lo: exists r, 0<r /\ forall s, Rabs (s-0)<r -> G 0<=G s).
   { destruct (prod_stS j ltac:(lia)) as [P1 P2]. destruct (prod_stS (S j) Hj) as [P3 P4]. fold x in P1,P2,P3,P4. destruct (loc_deux x (Z j) (Z (S (S j))) (conj Rx Sx) (B1 j ltac:(lia)) (B1 (S (S j)) ltac:(lia)) P1 P2 P3 P4) as [r [r0 Hr]].
     set (q := Rabs (y 0%nat)+Rabs (y 1%nat)+Rabs (y 2%nat)+Rabs (y 3%nat)+1). pose proof (Rabs_pos (y 0%nat)). pose proof (Rabs_pos (y 1%nat)). pose proof (Rabs_pos (y 2%nat)). pose proof (Rabs_pos (y 3%nat)). assert (q0: 0<q) by (unfold q; lra). exists (r/q). split. now apply Rdiv_lt_0_compat.
     intros s Hs'. rewrite Rminus_0_r in Hs'. destruct (Hr (xs s)) as [z [[Rz Sz] [Ez [D1 [D2 [D3 D4]]]]]].
     { intros i Hi. unfold xs. replace (x i+s*y i-x i) with (s*y i) by ring. rewrite Rabs_mult. replace r with (r/q*q) by (field; lra). apply Rmult_le_compat; auto using Rabs_pos. lra. revert i Hi. apply q4; unfold q; lra. }
     set (Z' := fun k => if Nat.eqb k (S j) then z else Z k). assert (Zs: Z' (S j) = z) by (unfold Z'; now rewrite Nat.eqb_refl). assert (Zo: forall k, k<>S j -> Z' k = Z k) by (intros k Hk; unfold Z'; destruct (Nat.eqb_spec k (S j)); [contradiction|reflexivity]).
     assert (Ad: admS n X Y tau Z'). { split; [split; [exact t0|split; [split|split; rewrite Zo by lia; auto]]|split; [split|split; rewrite Zo by lia; auto]].
       - intros k Hk. destruct (Nat.eq_dec k (S j)) as [->|N]. now rewrite Zs. rewrite Zo by auto. now apply C1.
       - intros k e Hk He. destruct (Nat.eq_dec k (S j)) as [->|N]. rewrite Zs,Zo by lia. apply Rlt_le. exact (D3 e He). destruct (Nat.eq_dec k j) as [->|N']. rewrite Zs,Zo by lia. apply Rlt_le. exact (D1 e He). rewrite !Zo by lia. now apply C2.
       - intros k Hk. destruct (Nat.eq_dec k (S j)) as [->|N]. now rewrite Zs. rewrite Zo by auto. now apply B1.
       - intros k Hk. destruct (Nat.eq_dec k (S j)) as [->|N]. rewrite Zs,Zo by lia. lra. destruct (Nat.eq_dec k j) as [->|N']. rewrite Zs,Zo by lia. lra. rewrite !Zo by lia. now apply B2. }
     pose proof (Hmin tau Z' Ad) as Hm. unfold Chaine30.Cst in Hm. pose proof (som_deux n j (fun j => Kq (dfr (Z' j) (Z' (S j)))/tau+tau*(W dl (Z' j)+h)) (fun j => Kq (dfr (Z j) (Z (S j)))/tau+tau*(W dl (Z j)+h)) Hj) as Sd. cbv beta in Sd. assert (Hm2 := Sd ltac:(intros i Hi N1 N2; rewrite !Zo by lia; reflexivity)); clear Sd.
     rewrite !Zs,!Zo in Hm2 by lia. fold x in Hm2. rewrite (Kq_ext m1 m2 m3 _ _ (dfr_ext' (Z j) z (Z j) (xs s) (fun i _ => eq_refl) Ez)),(Kq_ext m1 m2 m3 _ _ (dfr_ext' z (Z (S (S j))) (xs s) (Z (S (S j))) Ez (fun i _ => eq_refl))),(W_ext m1 m2 m3 dl _ _ Ez) in Hm2.
     unfold G. rewrite (Kq_ext m1 m2 m3 _ _ (dfr_ext' (Z j) (xs 0) (Z j) x (fun i _ => eq_refl) E0)),(Kq_ext m1 m2 m3 _ _ (dfr_ext' (xs 0) (Z (S (S j))) x (Z (S (S j))) E0 (fun i _ => eq_refl))),(W_ext m1 m2 m3 dl _ _ E0). unfold Rdiv in *. lra. }
   destruct Lo as [r [r0 Hr]]. pose proof (fermat G 0 _ r r0 DG Hr) as F. rewrite <- F. ring. }
 pose proof (Dq_nul m1 m2 m3 M1 M2 M3 _ Var) as Nu. intros i Hi. specialize (Nu i Hi). cbv beta in Nu. unfold dfr in Nu. assert (Q: tau*(/tau*(x i-Z j i)+-/tau*(Z (S (S j)) i-x i)+tau*acc dl x i) = 0) by (rewrite Nu; ring). replace (tau*(/tau*(x i-Z j i)+-/tau*(Z (S (S j)) i-x i)+tau*acc dl x i)) with ((x i-Z j i)-(Z (S (S j)) i-x i)+tau^2*acc dl x i) in Q by (field; lra). lra. Qed.
End E.
End C.
