(* D'une solution regularisee sans collision a un vrai mouvement de Newton. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc1 Bloc4 Bloc5 Bloc7 Lien1 Lien2 Lien3 Lien4 Lien6 Mot Horl Trois. Require Ham. Import ListNotations. Open Scope R_scope.
Definition P1x (Z:nat->R) (c i:nat) : R := match i with 1 => ((Z c+2*Z (2+c)%nat)/3)%R | 2 => ((-2*Z c-Z (2+c)%nat)/3)%R | _ => ((Z c-Z (2+c)%nat)/3)%R end%nat.
Definition P1v (Z:nat->R) (c i:nat) : R := match i with 1 => (-(Z (4+c)%nat+Z (6+c)%nat))%R | 2 => Z (4+c)%nat | _ => Z (6+c)%nat end%nat.
Lemma dext (f g:R->R) (x d:R) : (forall t:R, f t = g t) -> is_derive f x d -> is_derive g x d. Proof. intros E H. exact (is_derive_ext f g x d E H). Qed.
Section B.
Variables (f:R->vec)(A B:R). Hypotheses (Sol:solB f A B)(A0:A<0)(B0:0<B)(G6:forall t, A<t<B -> f t 6%nat = 1)(G7:forall t, A<t<B -> f t 7%nat = 1)(GK:forall t, A<t<B -> Kx (f t) = 0)(P:forall t, A<t<B -> Pk (f t)).
Notation Z := (Zh f 1 0). Notation la := (fun u => lam (f u)).
Lemma one1 : 1*1 = 1. Proof. ring. Qed.
Lemma dZ t i : A<t<B -> (i<11)%nat -> is_derive (fun t => Z t i) t (Gn (lam (f t)) (Z t) i). Proof. intros Ht Hi. exact (dZh f A B 1 0 Sol A0 B0 one1 G6 G7 GK P t i Ht Hi). Qed.
Lemma Rp x : 0<=R1 x /\ 0<=R2 x /\ 0<=R3 x. Proof. unfold R1,R2,R3. pose proof (Rle_0_sqr (x 0%nat)). pose proof (Rle_0_sqr (x 2%nat)). pose proof (Rle_0_sqr (x 4%nat)). unfold Rsqr in *. lra. Qed.
Lemma Rpp t : A<t<B -> 0<R1 (f t) /\ 0<R2 (f t) /\ 0<R3 (f t). Proof. intro Ht. destruct (P t Ht) as [p1 [p2 p3]]. destruct (Rp (f t)) as [q1 [q2 q3]]. lra. Qed.
Lemma lap t : A<t<B -> 0<lam (f t). Proof. intro Ht. destruct (Rpp t Ht) as [p1 [p2 p3]]. unfold lam. repeat apply Rmult_lt_0_compat; lra. Qed.
Lemma Dfi t i : A<t<B -> (i<9)%nat -> is_derive (fun t => f t i) t (F (f t) i). Proof. intros Ht Hi. now apply (Sol t Ht). Qed.
Lemma claB t : A<t<B -> continuous la t.
Proof. intro Ht. pose proof (Dfi t 0%nat Ht ltac:(lia)) as D0. pose proof (Dfi t 2%nat Ht ltac:(lia)) as D2. pose proof (Dfi t 4%nat Ht ltac:(lia)) as D4. eapply cont_der. unfold lam,R1,R2,R3. der. Qed.
Lemma dthB t : A<t<B -> is_derive (th f) t (lam (f t)).
Proof. intro Ht. apply (is_derive_RInt la (th f) 0 t).
 - assert (L: locally t (fun u => A<u<B)). { apply (open_and (fun u => A<u) (fun u => u<B)); [apply open_gt|apply open_lt|exact Ht]. } eapply filter_imp; [|exact L]. intros u Hu. apply (RInt_correct (V:=R_CompleteNormedModule)). apply (ex_RInt_continuous (V:=R_CompleteNormedModule)). intros z Hz. apply claB. unfold Rmin,Rmax in Hz. destruct (Rle_dec 0 u); lra.
 - now apply claB. Qed.
Variables (a b:R). Hypotheses (aA:A<a)(a0:a<0)(b0:0<b)(bB:b<B).
Lemma minl : exists M, 0<M /\ forall t, a<=t<=b -> /M<=lam (f t).
Proof. destruct (majf (fun t => /lam (f t)) a b ltac:(lra)) as [M [Mp HM]]. { intros t Ht. apply (continuous_comp la Rinv). apply claB. lra. eapply cont_der. apply is_derive_inv. apply is_derive_id. pose proof (lap t ltac:(lra)). lra. }
 exists (M+1). split. lra. intros t Ht. pose proof (HM t Ht) as K. pose proof (lap t ltac:(lra)) as L. assert (0</lam (f t)) by (now apply Rinv_0_lt_compat). rewrite Rabs_right in K by lra. rewrite <- (Rinv_inv (lam (f t))). apply Rinv_le_contravar; lra. Qed.
Variable M : R. Hypotheses (Mp:0<M)(LM:forall t, a<=t<=b -> /M<=lam (f t)).
Notation h := (th f). Notation g := (inv (th f) a b).
Lemma Dh t : a<=t<=b -> is_derive h t (lam (f t)). Proof. intro Ht. apply dthB. lra. Qed.
Definition mb : mouvement := Mv (fun i t => P1x (Z (g t)) 0 i) (fun i t => P1x (Z (g t)) 1 i) (fun i t => P1v (Z (g t)) 0 i) (fun i t => P1v (Z (g t)) 1 i).
Lemma gh s : a<=s<=b -> g (h s) = s. Proof. intro Hs. exact (inv_h h la a b M Mp Dh LM s Hs). Qed.
Lemma dZg s i : a<s<b -> (i<11)%nat -> is_derive (fun t => Z (g t) i) (h s) (Gn 1 (Z s) i).
Proof. intros Hs Hi. pose proof (d_inv h la a b M ltac:(lra) Mp Dh LM s Hs) as D. pose proof (dZ s i ltac:(lra) Hi) as E. rewrite <- (gh s ltac:(lra)) in E at 1. eapply dval. exact (is_derive_comp (fun t => Z t i) g (h s) _ _ E D).
 unfold scal. simpl. unfold mult. simpl. rewrite (Gn_lin (lam (f s))) by auto. field. pose proof (lap s ltac:(lra)). lra. Qed.
Lemma nq3 x : R1 x<>0 -> (R1 x+Xq2 x)*(R1 x+Xq2 x)+Ss x*(Yq2 x*Yq2 x) = R3 x*R3 x. Proof. dl. intro K. field. exact K. Qed.
Lemma dist s : a<=s<=b -> ecart mb 2 3 (h s) = R1 (f s) /\ ecart mb 1 3 (h s) = R2 (f s) /\ ecart mb 1 2 (h s) = R3 (f s).
Proof. intro Hs. assert (HA: A<s<B) by lra. destruct (Rpp s HA) as [p1 [p2 p3]]. assert (p1': R1 (f s)<>0) by lra. unfold ecart,mb. cbn [X Y]. rewrite (gh s Hs).
 assert (Q: forall c d r, 0<r -> c^2+d^2 = r*r -> sqrt (c^2+d^2) = r). { intros c d r Hr E. rewrite E. apply sqrt_square. lra. }
 pose proof (ps_ f A B 1 0 one1 P) as PS. pose proof (nq2 (f s) p1') as N2. pose proof (nq3 (f s) p1') as N3.
 pose proof (PS R1 (fun _ => 0) R1 (fun _ => 0) s HA) as E1. pose proof (PS Xq2 Yq2 Xq2 Yq2 s HA) as E2. pose proof (PS R1 (fun _ => 0) Xq2 Yq2 s HA) as E3. cbv beta in E1,E3.
 repeat split; apply Q; auto; cbn [P1x Zh Nat.add]; [nra|nra|]. replace (R3 (f s)*R3 (f s)) with (R1 (f s)*R1 (f s)+2*(R1 (f s)*Xq2 (f s))+(Xq2 (f s)*Xq2 (f s)+Ss (f s)*(Yq2 (f s)*Yq2 (f s)))) by (rewrite <- N3; ring). nra. Qed.
Lemma Yn_mb s i : a<=s<=b -> (i<11)%nat -> Z s i = Yn mb (h s) i.
Proof. intros Hs Hi. destruct (dist s Hs) as [e1 [e2 e3]]. cas i 11%nat; try lia; cbn [Yn]; rewrite ?e1,?e2,?e3; try reflexivity; unfold mb; cbn [X Y U V]; rewrite (gh s Hs); cbn [P1x P1v Nat.add]; field. Qed.
Lemma newton_mb : newton mb (h a) (h b).
Proof. intros t Ht. destruct (surj h la a b ltac:(lra) Dh t ltac:(lra)) as [s [Hs Es]]. assert (Hs': a<s<b). { assert (s<>a) by (intros ->; lra). assert (s<>b) by (intros ->; lra). lra. } subst t.
 assert (HA: A<s<B) by lra. destruct (Rpp s HA) as [p1 [p2 p3]]. destruct (dist s Hs) as [e1 [e2 e3]]. split.
 - intros i j Hi Hj Dij. assert (ecart mb i j (h s) = R1 (f s) \/ ecart mb i j (h s) = R2 (f s) \/ ecart mb i j (h s) = R3 (f s)). { rewrite <- e1,<- e2,<- e3. destruct Hi as [-> |[-> | ->]]; destruct Hj as [-> |[-> | ->]]; try congruence; auto; rewrite (ec_sym mb); auto. } intuition lra.
 - assert (DZ: forall i, (i<11)%nat -> is_derive (fun t => Z (g t) i) (h s) (Gn 1 (Z s) i)) by (intros; now apply dZg).
   pose proof (DZ 0%nat ltac:(lia)) as D0. pose proof (DZ 1%nat ltac:(lia)) as D1. pose proof (DZ 2%nat ltac:(lia)) as D2. pose proof (DZ 3%nat ltac:(lia)) as D3. pose proof (DZ 4%nat ltac:(lia)) as D4. pose proof (DZ 5%nat ltac:(lia)) as D5. pose proof (DZ 6%nat ltac:(lia)) as D6. pose proof (DZ 7%nat ltac:(lia)) as D7. clear DZ.
   assert (z8: Z s 8%nat = /R1 (f s)) by reflexivity. assert (z9: Z s 9%nat = /R2 (f s)) by reflexivity. assert (z10: Z s 10%nat = /R3 (f s)) by reflexivity.
   assert (T3: forall (F1 F2 F3:R->R) x d1 d2 (c1 c2:R), is_derive F1 x d1 -> is_derive F2 x d2 -> is_derive (fun t => (c1*F1 t+c2*F2 t)/3) x ((c1*d1+c2*d2)/3)). { intros F1 F2 _ x d1 d2 k1 k2 H1 H2. eapply dval. unfold Rdiv. apply (is_derive_mult (fun t => k1*F1 t+k2*F2 t) (fun _ => /3)). apply dadd; apply dsca; [exact H1|exact H2]. apply dcst. intros; apply Rmult_comm. unfold plus,mult. simpl. unfold mult. simpl. field. }
   assert (E1': (/R1 (f s))^3 = /R1 (f s)^3) by (field; lra). assert (E2': (/R2 (f s))^3 = /R2 (f s)^3) by (field; lra). assert (E3': (/R3 (f s))^3 = /R3 (f s)^3) by (field; lra).
   intros i Hi. unfold acc,attr. rewrite ?(ec_sym mb 2 1),?(ec_sym mb 3 1),?(ec_sym mb 3 2),e1,e2,e3. unfold mb. cbn [X Y U V]. rewrite (gh s Hs).
   destruct Hi as [-> |[-> | ->]]; cbn [P1x P1v Nat.add]; (split; [|split; [|split]]).
   + eapply dval. apply (dext (fun t => (1*Z (g t) 0%nat+2*Z (g t) 2%nat)/3)). intro; unfold Rdiv; ring. apply (T3 _ _ (fun _ => 0)); [exact D0|exact D2]. cbn [Gn Nat.add]. field.
   + eapply dval. apply (dext (fun t => (1*Z (g t) 1%nat+2*Z (g t) 3%nat)/3)). intro; unfold Rdiv; ring. apply (T3 _ _ (fun _ => 0)); [exact D1|exact D3]. cbn [Gn Nat.add]. field.
   + eapply dval. apply dopp. apply dadd; [exact D4|exact D6]. cbn [Gn Nat.add]. rewrite z8,z9,z10,E1',E2',E3'. field. repeat split; lra.
   + eapply dval. apply dopp. apply dadd; [exact D5|exact D7]. cbn [Gn Nat.add]. rewrite z8,z9,z10,E1',E2',E3'. field. repeat split; lra.
   + eapply dval. apply (dext (fun t => ((-2)*Z (g t) 0%nat+(-1)*Z (g t) 2%nat)/3)). intro; unfold Rdiv; ring. apply (T3 _ _ (fun _ => 0)); [exact D0|exact D2]. cbn [Gn Nat.add]. field.
   + eapply dval. apply (dext (fun t => ((-2)*Z (g t) 1%nat+(-1)*Z (g t) 3%nat)/3)). intro; unfold Rdiv; ring. apply (T3 _ _ (fun _ => 0)); [exact D1|exact D3]. cbn [Gn Nat.add]. field.
   + eapply dval. exact D4. cbn [Gn Nat.add]. rewrite z8,z10,E1',E3'. field. repeat split; lra.
   + eapply dval. exact D5. cbn [Gn Nat.add]. rewrite z8,z10,E1',E3'. field. repeat split; lra.
   + eapply dval. apply (dext (fun t => (1*Z (g t) 0%nat+(-1)*Z (g t) 2%nat)/3)). intro; unfold Rdiv; ring. apply (T3 _ _ (fun _ => 0)); [exact D0|exact D2]. cbn [Gn Nat.add]. field.
   + eapply dval. apply (dext (fun t => (1*Z (g t) 1%nat+(-1)*Z (g t) 3%nat)/3)). intro; unfold Rdiv; ring. apply (T3 _ _ (fun _ => 0)); [exact D1|exact D3]. cbn [Gn Nat.add]. field.
   + eapply dval. exact D6. cbn [Gn Nat.add]. rewrite z8,z9,E1',E2'. field. repeat split; lra.
   + eapply dval. exact D7. cbn [Gn Nat.add]. rewrite z8,z9,E1',E2'. field. repeat split; lra. Qed.
End B.
