(* Les positions et vitesses reconstruites a partir d'une solution regularisee verifient les equations de Newton (temps change). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc1 Bloc4 Lien1 Lien2. Require Ham. Import ListNotations. Open Scope R_scope.
Lemma Ss_pos x : R1 x<>0 -> 0<Ss x. Proof. unfold R1,Ss. intro H. pose proof (Rle_0_sqr (x 0%nat)). pose proof (Rle_0_sqr (x 2%nat)). pose proof (Rle_0_sqr (x 4%nat)). unfold Rsqr in *. destruct (Req_dec (x 2%nat*x 2%nat+x 4%nat*x 4%nat) 0); [now elim H|lra]. Qed.
Lemma rot (X Y S C N:R->R) t dX dY s o : is_derive X t dX -> is_derive Y t dY -> is_derive S t (S t*s) -> is_derive C t (-(S t*o)*N t) -> is_derive N t (S t*o*C t) ->
 is_derive (fun t => C t*X t-N t*(S t*Y t)) t (C t*(dX-S t*S t*o*Y t)-N t*(S t*(dY+s*Y t+o*X t))) /\ is_derive (fun t => N t*X t+C t*(S t*Y t)) t (N t*(dX-S t*S t*o*Y t)+C t*(S t*(dY+s*Y t+o*X t))).
Proof. intros HX HY HS HC HN. split; (eapply dval; [der|ring]). Qed.
Section H.
Variables (f:R->vec)(A B:R)(ep ps0:R). Hypotheses (Sol:solB f A B)(A0:A<0)(B0:0<B)(Ep:ep*ep = 1).
Hypotheses (G6:forall t, A<t<B -> f t 6%nat = 1)(G7:forall t, A<t<B -> f t 7%nat = 1)(GK:forall t, A<t<B -> Kx (f t) = 0).
Hypothesis P : forall t, A<t<B -> R1 (f t)<>0 /\ R2 (f t)<>0 /\ R3 (f t)<>0.
Definition Sf (t:R) := ep*sqrt (Ss (f t)).
Definition Psi (t:R) := ps0+RInt (fun u => Sf u*om (f u)) 0 t.
Lemma cfi t i : A<t<B -> (i<9)%nat -> ex_derive (fun t => f t i) t. Proof. intros Ht Hi. eexists. now apply (Sol t Ht i). Qed.
Lemma Sf2 t : A<t<B -> Sf t*Sf t = Ss (f t). Proof. intro Ht. pose proof (Ss_pos (f t) (proj1 (P t Ht))) as Q. unfold Sf. replace (ep*sqrt (Ss (f t))*(ep*sqrt (Ss (f t)))) with (ep*ep*(sqrt (Ss (f t))*sqrt (Ss (f t)))) by ring. rewrite Ep,sqrt_sqrt by lra. ring. Qed.
Lemma dSf t : A<t<B -> is_derive Sf t (Sf t*sig (f t)).
Proof. intro Ht. pose proof (Ss_pos (f t) (proj1 (P t Ht))) as Q. unfold Sf at 1. eapply dval. apply dsca. apply (is_derive_sqrt (fun t => Ss (f t)) t _ (dSs f A B t Sol Ht (G6 t Ht) (G7 t Ht)) Q). unfold Sf. pose proof (sqrt_lt_R0 _ Q) as R. rewrite <- (sqrt_sqrt (Ss (f t))) at 1 by lra. field. lra. Qed.
Lemma com t : A<t<B -> continuous (fun u => Sf u*om (f u)) t.
Proof. intro Ht. apply (continuous_mult Sf (fun u => om (f u))). eapply cont_der. now apply dSf.
 assert (D: forall i, (i<9)%nat -> is_derive (fun t => f t i) t (F (f t) i)) by (intros i Hi; now apply (Sol t Ht)). pose proof (D 0%nat ltac:(lia)) as D0. pose proof (D 1%nat ltac:(lia)) as D1. pose proof (D 2%nat ltac:(lia)) as D2. pose proof (D 3%nat ltac:(lia)) as D3. pose proof (D 4%nat ltac:(lia)) as D4. pose proof (D 5%nat ltac:(lia)) as D5. clear D.
 eapply cont_der. unfold om. apply dquo; [unfold R2,R3,M2,M3; der|unfold R1; der|apply (P t Ht)]. Qed.
Lemma dPsi t : A<t<B -> is_derive Psi t (Sf t*om (f t)).
Proof. intro Ht. unfold Psi. eapply dval. apply dadd. apply dcst. apply (is_derive_RInt (fun u => Sf u*om (f u)) (fun t => RInt (fun u => Sf u*om (f u)) 0 t) 0 t).
 - assert (L: locally t (fun u => A<u<B)). { apply (open_and (fun u => A<u) (fun u => u<B)); [apply open_gt|apply open_lt|exact Ht]. } eapply filter_imp; [|exact L]. intros u Hu. apply (RInt_correct (V:=R_CompleteNormedModule)). apply (ex_RInt_continuous (V:=R_CompleteNormedModule)). intros z Hz. apply com. unfold Rmin,Rmax in Hz. destruct (Rle_dec 0 u); lra.
 - now apply com. - ring. Qed.
Definition Cc t := cos (Psi t). Definition Nn t := sin (Psi t).
Lemma dCc t : A<t<B -> is_derive Cc t (-(Sf t*om (f t))*Nn t). Proof. intro Ht. unfold Cc. eapply dval. apply (is_derive_comp cos Psi t (-sin (Psi t)) (Sf t*om (f t))). apply is_derive_cos. now apply dPsi. unfold scal,Nn. simpl. unfold mult. simpl. ring. Qed.
Lemma dNn t : A<t<B -> is_derive Nn t (Sf t*om (f t)*Cc t). Proof. intro Ht. unfold Nn. eapply dval. apply (is_derive_comp sin Psi t (cos (Psi t)) (Sf t*om (f t))). apply is_derive_sin. now apply dPsi. unfold scal,Cc. simpl. unfold mult. simpl. ring. Qed.
Lemma CN t : Cc t*Cc t+Nn t*Nn t = 1. Proof. unfold Cc,Nn. pose proof (sin2_cos2 (Psi t)) as Q. unfold Rsqr in Q. lra. Qed.
(* les onze quantites reconstruites *)
Definition px_ (X Y:vec->R) t := Cc t*X (f t)-Nn t*(Sf t*Y (f t)). Definition py_ (X Y:vec->R) t := Nn t*X (f t)+Cc t*(Sf t*Y (f t)).
Definition Zh (t:R) (i:nat) : R := match i with 0 => px_ R1 (fun _ => 0%R) t | 1 => py_ R1 (fun _ => 0%R) t | 2 => px_ Xq2 Yq2 t | 3 => py_ Xq2 Yq2 t | 4 => px_ Xv2 Yv2 t | 5 => py_ Xv2 Yv2 t | 6 => px_ Xv3 Yv3 t | 7 => py_ Xv3 Yv3 t | 8 => /R1 (f t) | 9 => /R2 (f t) | 10 => /R3 (f t) | _ => 0%R end%nat.
Lemma dR2 t : A<t<B -> is_derive (fun t => R2 (f t)) t (-lam (f t)*(Xq2 (f t)*(Xv2 (f t)+2*Xv3 (f t))+Ss (f t)*(Yq2 (f t)*(Yv2 (f t)+2*Yv3 (f t))))/R2 (f t)).
Proof. intro Ht. destruct (P t Ht) as [P1 [P2 P3]]. pose proof (dc f A B t Sol Ht (G6 t Ht) (G7 t Ht) 0%nat ltac:(lia)) as D0. pose proof (dc f A B t Sol Ht (G6 t Ht) (G7 t Ht) 4%nat ltac:(lia)) as D4. cbn [Ham.Fh] in *. unfold R2 at 1. eapply dval. der. revert P1 P2 P3. dl. generalize (f t 0%nat) (f t 1%nat) (f t 2%nat) (f t 3%nat) (f t 4%nat) (f t 5%nat). intros. Ham.hd. field. auto. Qed.
Lemma dR3 t : A<t<B -> is_derive (fun t => R3 (f t)) t (-lam (f t)*((R1 (f t)+Xq2 (f t))*(2*Xv2 (f t)+Xv3 (f t))+Ss (f t)*(Yq2 (f t)*(2*Yv2 (f t)+Yv3 (f t))))/R3 (f t)).
Proof. intro Ht. destruct (P t Ht) as [P1 [P2 P3]]. pose proof (dc f A B t Sol Ht (G6 t Ht) (G7 t Ht) 0%nat ltac:(lia)) as D0. pose proof (dc f A B t Sol Ht (G6 t Ht) (G7 t Ht) 2%nat ltac:(lia)) as D2. cbn [Ham.Fh] in *. unfold R3 at 1. eapply dval. der. revert P1 P2 P3. dl. generalize (f t 0%nat) (f t 1%nat) (f t 2%nat) (f t 3%nat) (f t 4%nat) (f t 5%nat). intros. Ham.hd. field. auto. Qed.
Lemma ps_ X Y X' Y' : forall t, A<t<B -> px_ X Y t*px_ X' Y' t+py_ X Y t*py_ X' Y' t = X (f t)*X' (f t)+Ss (f t)*(Y (f t)*Y' (f t)).
Proof. intros t Ht. unfold px_,py_. pose proof (CN t) as Q. pose proof (Sf2 t Ht) as R. replace ((Cc t*X (f t)-Nn t*(Sf t*Y (f t)))*(Cc t*X' (f t)-Nn t*(Sf t*Y' (f t)))+(Nn t*X (f t)+Cc t*(Sf t*Y (f t)))*(Nn t*X' (f t)+Cc t*(Sf t*Y' (f t)))) with ((Cc t*Cc t+Nn t*Nn t)*(X (f t)*X' (f t)+Sf t*Sf t*(Y (f t)*Y' (f t)))) by ring. rewrite Q,R. ring. Qed.
Lemma dpq (X Y:vec->R) t dX dY : A<t<B -> is_derive (fun t => X (f t)) t dX -> is_derive (fun t => Y (f t)) t dY -> is_derive (px_ X Y) t (Cc t*(dX-Ss (f t)*om (f t)*Y (f t))-Nn t*(Sf t*(dY+sig (f t)*Y (f t)+om (f t)*X (f t)))) /\ is_derive (py_ X Y) t (Nn t*(dX-Ss (f t)*om (f t)*Y (f t))+Cc t*(Sf t*(dY+sig (f t)*Y (f t)+om (f t)*X (f t)))).
Proof. intros Ht HX HY. rewrite <- (Sf2 t Ht). exact (rot (fun t => X (f t)) (fun t => Y (f t)) Sf Cc Nn t dX dY (sig (f t)) (om (f t)) HX HY (dSf t Ht) (dCc t Ht) (dNn t Ht)). Qed.
Lemma qd3 t : A<t<B -> let z := Zh t in z 0%nat*(z 6%nat-z 4%nat)+z 1%nat*(z 7%nat-z 5%nat) = R1 (f t)*(Xv3 (f t)-Xv2 (f t)) /\
 z 2%nat*(z 4%nat+2*z 6%nat)+z 3%nat*(z 5%nat+2*z 7%nat) = Xq2 (f t)*(Xv2 (f t)+2*Xv3 (f t))+Ss (f t)*(Yq2 (f t)*(Yv2 (f t)+2*Yv3 (f t))) /\
 (z 0%nat+z 2%nat)*(2*z 4%nat+z 6%nat)+(z 1%nat+z 3%nat)*(2*z 5%nat+z 7%nat) = (R1 (f t)+Xq2 (f t))*(2*Xv2 (f t)+Xv3 (f t))+Ss (f t)*(Yq2 (f t)*(2*Yv2 (f t)+Yv3 (f t))).
Proof. intros Ht z. unfold z. cbn [Zh]. pose proof (ps_ R1 (fun _ => 0) Xv2 Yv2 t Ht) as a. pose proof (ps_ R1 (fun _ => 0) Xv3 Yv3 t Ht) as b. pose proof (ps_ Xq2 Yq2 Xv2 Yv2 t Ht) as c. pose proof (ps_ Xq2 Yq2 Xv3 Yv3 t Ht) as d. cbv beta in a,b. repeat split; nra. Qed.
Theorem dZh t i : A<t<B -> (i<11)%nat -> is_derive (fun t => Zh t i) t (Gn (lam (f t)) (Zh t) i).
Proof. intros Ht Hi. destruct (P t Ht) as [P1 [P2 P3]]. pose proof (GK t Ht) as K0. unfold Kx in K0. pose proof (G6 t Ht) as E6. pose proof (G7 t Ht) as E7.
 destruct (dpq R1 (fun _ => 0) t _ _ Ht (dR1 f A B t Sol Ht E6 E7 P1 P2 P3) (dcst 0 t)) as [a0 a1]. pose proof (eR1 f t P1 P2 P3) as E1.
 destruct (dpq Xq2 Yq2 t _ _ Ht (dXq2 f A B t Sol Ht E6 E7 P1 P2 P3) (dYq2 f A B t Sol Ht E6 E7 P1 P2 P3)) as [a2 a3].
 destruct (dpq Xv2 Yv2 t _ _ Ht (dXv2 f A B t Sol Ht E6 E7 P1 P2 P3 K0) (dYv2 f A B t Sol Ht E6 E7 P1 P2 P3 K0)) as [a4 a5].
 destruct (dpq Xv3 Yv3 t _ _ Ht (dXv3 f A B t Sol Ht E6 E7 P1 P2 P3 K0) (dYv3 f A B t Sol Ht E6 E7 P1 P2 P3 K0)) as [a6 a7]. destruct (qd3 t Ht) as [q1 [q2 q3]]. cbv zeta in q1,q2,q3.
 assert (IV: forall r, r<>0 -> (/r)^3 = /r^3) by (intros; field; auto).
 do 8 (destruct i as [|i]; [cbn [Zh Gn Nat.add]; first [eapply dval; [exact a0|]|eapply dval; [exact a1|]|eapply dval; [exact a2|]|eapply dval; [exact a3|]|eapply dval; [exact a4|]|eapply dval; [exact a5|]|eapply dval; [exact a6|]|eapply dval; [exact a7|]]; rewrite ?IV by auto; unfold px_,py_; cbv beta; try (replace (om (f t)*R1 (f t)) with (lam (f t)*(Yv3 (f t)-Yv2 (f t))) by lra); field; auto|]).
 destruct i as [|[|[|i]]]; [| | |lia]; cbn [Zh Gn Nat.add]; rewrite IV by auto.
 - eapply dval. apply dinv. exact (dR1 f A B t Sol Ht E6 E7 P1 P2 P3). exact P1. cbn [Zh] in q1. rewrite q1. field. exact P1.
 - eapply dval. apply dinv. exact (dR2 t Ht). exact P2. cbn [Zh] in q2. rewrite q2. field. exact P2.
 - eapply dval. apply dinv. exact (dR3 t Ht). exact P3. cbn [Zh] in q3. transitivity (lam (f t)*((px_ R1 (fun _ => 0) t+px_ Xq2 Yq2 t)*(2*px_ Xv2 Yv2 t+px_ Xv3 Yv3 t)+(py_ R1 (fun _ => 0) t+py_ Xq2 Yq2 t)*(2*py_ Xv2 Yv2 t+py_ Xv3 Yv3 t))/R3 (f t)^3). rewrite q3. field. exact P3. field. exact P3. Qed.
End H.
