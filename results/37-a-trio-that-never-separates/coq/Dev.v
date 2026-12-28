(* Une fonction analytique est, a tout ordre, un polynome en mots de quatre lettres plus un reste. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Subst Subst2 An Germ Jets Jets2 Isq Norm Mots Grando Etape. Import ListNotations. Open Scope R_scope.
Definition nul4 (X:vec) := forall i, (4<=i)%nat -> X i = 0.
Definition tr (X:vec) : vec := fun i => if Nat.ltb i 4 then X i else 0.
Lemma tr_lt X i : (i<4)%nat -> tr X i = X i. Proof. intro H. unfold tr. now replace (Nat.ltb i 4) with true by (symmetry; now apply Nat.ltb_lt). Qed.
Lemma tr_nul X : nul4 (tr X). Proof. intros i H. unfold tr. now replace (Nat.ltb i 4) with false by (symmetry; now apply Nat.ltb_ge). Qed.
Lemma tr_bv X t : 0<=t -> bv X t -> bv (tr X) t. Proof. intros H B i. unfold tr. destruct (Nat.ltb i 4). apply B. now rewrite Rabs_R0. Qed.
(* enlever la premiere lettre *)
Definition der (i:nat) (l:list mot) : list mot := flat_map (fun t => match snd t with j::w => if Nat.eqb j i then [(fst t,w)] else [] | [] => [] end) l.
Lemma der_c i t l : der i (t::l) = match snd t with j::w => if Nat.eqb j i then (fst t,w)::der i l else der i l | [] => der i l end.
Proof. unfold der. cbn [flat_map]. destruct (snd t) as [|j w]; auto. destruct (Nat.eqb j i); reflexivity. Qed.
Lemma pl_c g t l : pl g (t::l) = fst t*g (snd t)+pl g l. Proof. reflexivity. Qed.
Lemma wps_c r t l : wps r (t::l) = Rabs (fst t)*r^length (snd t)+wps r l. Proof. reflexivity. Qed.
Lemma der_pl X l : nul4 X -> pl (fun w => mon w X) l = pl (fun w => mon w z0) l+(X 0%nat*pl (fun w => mon w X) (der 0 l)+X 1%nat*pl (fun w => mon w X) (der 1 l)+X 2%nat*pl (fun w => mon w X) (der 2 l)+X 3%nat*pl (fun w => mon w X) (der 3 l)).
Proof. intro N. induction l as [|[c w] l IH]. unfold pl,der; cbn. ring. rewrite !pl_c,IH,!der_c. cbn [fst snd]. destruct w as [|j w]; cbn [mon]. ring. change (z0 j) with 0.
 destruct j as [|[|[|[|j]]]]; cbn [Nat.eqb]; rewrite ?pl_c; cbn [fst snd]; try ring. rewrite (N (S (S (S (S j))))) by lia. ring. Qed.
Lemma der_wps r i l : 0<r -> r*wps r (der i l)<=wps r l.
Proof. intro r0. induction l as [|[c w] l IH]. unfold wps,der; cbn. lra. rewrite der_c,wps_c. cbn [fst snd]. destruct w as [|j w]; cbn [length pow]. pose proof (Rabs_pos c). lra. destruct (Nat.eqb j i). rewrite wps_c. cbn [fst snd]. rewrite Rmult_plus_distr_l. apply Rplus_le_compat; auto. right; ring.
 assert (0<=Rabs c*(r*r^length w)) by (apply Rmult_le_pos; [apply Rabs_pos|apply Rmult_le_pos; [lra|apply pow_le; lra]]). lra. Qed.
Theorem An_div f : An f -> exists g:nat->vec->R, (forall i, An (g i)) /\ exists r, 0<r /\ forall X, bv X r -> nul4 X -> f X = f z0+(X 0%nat*g 0%nat X+X 1%nat*g 1%nat X+X 2%nat*g 2%nat X+X 3%nat*g 3%nat X).
Proof. intros [r [m [r0 [s [W [HW [E Hf]]]]]]]. assert (D: forall i, exists W', ser (fun n => wps r (der i (s n))) W').
 { intro i. destruct (ser_ex (fun n => wps r (der i (s n))) (fun n => /r*wps r (s n)) (/r*W)) as [W' [H1 _]]; [|now apply ser_scal|exists W'; exact H1]. intro n. rewrite Rabs_right by (apply Rle_ge,wps0; lra). apply Rmult_le_reg_l with r; auto. rewrite <- Rmult_assoc,Rinv_r,Rmult_1_l by lra. now apply der_wps. }
 exists (fun i X => val (fun n => der i (s n)) X). split. { intro i. destruct (D i) as [W' H']. exists r,W'. split; auto. exists (fun n => der i (s n)),W'. split; auto. split. lra. intros [X B]. reflexivity. }
 exists r. split; auto. intros X B N. pose proof (Hf (exist _ X B)) as V. pose proof (Hf (exist _ z0 (bvz r (Rlt_le _ _ r0)))) as V0. unfold res in V,V0. cbn [proj1_sig] in V,V0. rewrite V,V0. pose proof (Rlt_le _ _ r0) as rr.
 destruct (valS s r W X rr HW B) as [S1 _]. destruct (valS s r W z0 rr HW (bvz r rr)) as [S2 _]. destruct (D 0%nat) as [W0 h0]. destruct (D 1%nat) as [W1 h1]. destruct (D 2%nat) as [W2 h2]. destruct (D 3%nat) as [W3 h3].
 destruct (valS _ r W0 X rr h0 B) as [a0 _]. destruct (valS _ r W1 X rr h1 B) as [a1 _]. destruct (valS _ r W2 X rr h2 B) as [a2 _]. destruct (valS _ r W3 X rr h3 B) as [a3 _].
 apply (ser_uni _ _ _ S1). eapply ser_ext; [|exact (ser_plus _ _ _ _ S2 (ser_plus _ _ _ _ (ser_plus _ _ _ _ (ser_plus _ _ _ _ (ser_scal (X 0%nat) _ _ a0) (ser_scal (X 1%nat) _ _ a1)) (ser_scal (X 2%nat) _ _ a2)) (ser_scal (X 3%nat) _ _ a3)))]. intro n. cbv beta. symmetry. now apply der_pl. Qed.
Lemma An_OO0 f : An f -> OO 0 (fun X => RtoC (f (tr X))).
Proof. intros [r [m [r0 B]]]. pose proof (bp_calg r (Rlt_le _ _ r0)) as A. exists m,r. split. exact (ca_pos _ A _ _ B). split; auto. intros t X Ht Hx. rewrite Cmod_R. cbn [pow]. rewrite Rmult_1_r. assert (B': bv (tr X) r) by (apply (bv_le _ t); [lra|apply tr_bv; [lra|auto]]). exact (ca_abs _ A _ _ (exist _ (tr X) B') B). Qed.
Ltac cring := match goal with |- @eq _ ?a ?b => change (@eq C a b); ring end.
Fixpoint sC (K:nat) (F:nat->C) : C := match K with O => F 0%nat | S K => (sC K F+F (S K))%C end.
Lemma sC_ext K F G : (forall k, F k = G k) -> sC K F = sC K G. Proof. intro H. induction K as [|K IH]; cbn [sC]; now rewrite ?IH,?H. Qed.
Lemma sC_S K F : sC (S K) F = (F 0%nat+sC K (fun k => F (S k)))%C. Proof. induction K as [|K IH]. reflexivity. cbn [sC] in *. rewrite IH. ring. Qed.
Lemma sC_S4 K (a:nat->C) (F:nat->nat->C) : S4c (fun i => a i*sC K (F i))%C = sC K (fun k => S4c (fun i => a i*F i k)%C).
Proof. induction K as [|K IH]; cbn [sC]. reflexivity. rewrite <- IH,!S4_c. cring. Qed.
Definition lt_ (X:vec) (i:nat) : C := RtoC (X i).
Theorem An_dev K : forall f, An f -> exists q:nat->list nat->C, EQ (S K) (fun X => RtoC (f (tr X))) (fun X => sC K (fun k => pw k (q k) (lt_ X))).
Proof. induction K as [|K IH]; intros f H; destruct (An_div f H) as [g [Hg [r [r0 E]]]].
 - exists (fun _ _ => RtoC (f z0)). cbn [sC pw]. apply (OO_ext 1 (fun X => S4c (fun i => lt_ X i*RtoC (g i (tr X)))%C) _ r r0).
   + intros X B. rewrite E; [|apply tr_bv; [lra|auto]|apply tr_nul]. rewrite !tr_lt by lia. rewrite S4_c. unfold lt_. rewrite !RtoC_plus,!RtoC_mult. ring.
   + apply (OO_ext' 1 (fun X => lt_ X 0*RtoC (g 0%nat (tr X))+lt_ X 1*RtoC (g 1%nat (tr X))+lt_ X 2*RtoC (g 2%nat (tr X))+lt_ X 3*RtoC (g 3%nat (tr X)))%C). intro X. now rewrite S4_c.
     assert (Q: forall i, OO 1 (fun X => lt_ X i*RtoC (g i (tr X)))%C). { intro i. apply (OO_mult 1 0); [|now apply An_OO0]. exists 1,1. split. lra. split. lra. intros t X Ht B. unfold lt_. rewrite Cmod_R. cbn. specialize (B i). lra. } repeat apply OO_plus; apply Q.
 - destruct (IH (g 0%nat) (Hg 0%nat)) as [q0 e0]. destruct (IH (g 1%nat) (Hg 1%nat)) as [q1 e1]. destruct (IH (g 2%nat) (Hg 2%nat)) as [q2 e2]. destruct (IH (g 3%nat) (Hg 3%nat)) as [q3 e3].
   set (qi := fun i => match i with 0 => q0 | 1 => q1 | 2 => q2 | _ => q3 end%nat). exists (fun k w => match k,w with O,_ => RtoC (f z0) | S k,i::w => qi i k w | _,_ => 0%C end).
   assert (Q: forall i, (i<4)%nat -> EQ (S (S K)) (fun X => lt_ X i*RtoC (g i (tr X)))%C (fun X => lt_ X i*sC K (fun k => pw k (qi i k) (lt_ X)))%C).
   { intros i Hi. apply (OO_ext' (S (S K)) (fun X => lt_ X i*(RtoC (g i (tr X))-sC K (fun k => pw k (qi i k) (lt_ X))))%C). intro; ring. apply (OO_mult 1 (S K)). exists 1,1. split. lra. split. lra. intros t X Ht B. unfold lt_. rewrite Cmod_R. cbn. specialize (B i). lra. destruct i as [|[|[|[|i]]]]; try lia; assumption. }
   apply (OO_ext (S (S K)) (fun X => (lt_ X 0*RtoC (g 0%nat (tr X))+lt_ X 1*RtoC (g 1%nat (tr X))+lt_ X 2*RtoC (g 2%nat (tr X))+lt_ X 3*RtoC (g 3%nat (tr X)))-(lt_ X 0*sC K (fun k => pw k (qi 0%nat k) (lt_ X))+lt_ X 1*sC K (fun k => pw k (qi 1%nat k) (lt_ X))+lt_ X 2*sC K (fun k => pw k (qi 2%nat k) (lt_ X))+lt_ X 3*sC K (fun k => pw k (qi 3%nat k) (lt_ X))))%C _ r r0).
   + intros X B. rewrite E; [|apply tr_bv; [lra|auto]|apply tr_nul]. rewrite !tr_lt by lia. rewrite sC_S. rewrite (sC_ext K (fun k => pw (S k) _ (lt_ X)) (fun k => S4c (fun i => lt_ X i*pw k (qi i k) (lt_ X))%C)) by (intro k; reflexivity). rewrite <- (sC_S4 K (lt_ X) (fun i k => pw k (qi i k) (lt_ X))). rewrite S4_c. cbn [pw]. unfold lt_ at 1 2 3 4 9 11 13 15. rewrite !RtoC_plus,!RtoC_mult. unfold lt_. ring.
   + pose proof (EQ_plus _ _ _ _ _ (EQ_plus _ _ _ _ _ (EQ_plus _ _ _ _ _ (Q 0%nat ltac:(lia)) (Q 1%nat ltac:(lia))) (Q 2%nat ltac:(lia))) (Q 3%nat ltac:(lia))) as T. exact T. Qed.
