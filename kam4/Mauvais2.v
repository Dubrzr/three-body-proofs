(* Mesure de tous les mauvais rayons : au plus une constante fois gam. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Init Init4 Dioph Couv Petit Etat Mauvais. Import ListNotations. Open Scope R_scope.
Lemma fm2 {A B} (g:A->list B) l : (forall a, length (g a) = 2%nat) -> length (flat_map g l) = (2*length l)%nat. Proof. intro H. induction l as [|a l IH]. reflexivity. cbn [flat_map length]. rewrite app_length,H,IH. lia. Qed.
Section M.
Variables (b bi:nat->nat->R)(K0:nat).
Hypotheses (Hbi:forall c c', (c<2)%nat -> (c'<2)%nat -> b c 0%nat*bi 0%nat c'+b c 1%nat*bi 1%nat c' = dl c c')(HK0:2*Bb b+3<=INR K0).
Definition nk (k:Z*Z) : nat := Z.to_nat (Z.abs (fst k)+Z.abs (snd k)).
Lemma nk_nf k : INR (nk k) = nf k. Proof. unfold nk,nf. rewrite INR_IZR_INZ,Z2Nat.id by lia. reflexivity. Qed.
Lemma Bi1 : 0<Bi bi. Proof. pose proof (Bi0 bi) as H. destruct (Req_dec (Bi bi) 0) as [E|N]; [|lra]. exfalso. pose proof (uv_min b bi Hbi (1,0)%Z) as Q. rewrite E,Rmult_0_l in Q. unfold nf in Q. cbn in Q. lra. Qed.
Section S.
Variables (al:R*R)(s gam:R). Hypotheses (Hs:0<s<=1)(Hg:0<gam).
Definition mauv (k:Z*Z) (z:R*R) := carre z /\ nf k^3*Rabs (sin (ph k (om al b s z)/2))<gam*(s*s).
Theorem bad_k k : k<>(0,0)%Z -> petit (mauv k) (144*INR K0*Bi bi*gam*/(nf k*nf k*nf k)).
Proof. intro Hk. assert (m1: 1<=nf k). { destruct (kz k) eqn:E. apply kz_t in E. contradiction. now apply kz_f in E. } set (m := nf k) in *. pose proof Bi1 as b0. pose proof (Bb0 b) as bb. pose proof PI_RGT_0 as p0. pose proof PI2_3_2 as p3. assert (s2: 0<s*s) by nra.
 destruct (proche (ph k al/2)) as [n0 [P0 _]]. set (M := (K0*nk k)%nat). assert (EM: INR M = INR K0*m) by (unfold M; rewrite mult_INR,nk_nf; reflexivity).
 set (w := 4*gam*/(m*m*m)). assert (m3: 0<m*m*m) by (repeat apply Rmult_lt_0_compat; lra). assert (w0: 0<w) by (unfold w; apply Rmult_lt_0_compat; [lra|now apply Rinv_0_lt_compat]). set (lam := m/Bi bi). assert (l0: 0<lam) by (unfold lam; apply Rdiv_lt_0_compat; lra).
 set (cn := fun n:Z => (ph k al-2*(IZR n*PI))/(s*s)). set (St := fun (n:Z) (z:R*R) => (1<=fst z<=2 /\ 1<=snd z<=2) /\ Rabs (cn n+uu b k*(fst z*fst z)+vv b k*(snd z*snd z))<=w).
 set (zl := map (fun i => (n0+Z.of_nat i-Z.of_nat M)%Z) (seq 0 (2*M+1))). apply (petit_s _ (fun z => exists n, In n zl /\ St n z) (INR (length zl)*(12*(w/lam)))).
 - intros z [Cz Bz]. destruct (proche (ph k (om al b s z)/2)) as [n [P1 P2]]. exists n. fold m in Bz.
   assert (E: ph k (om al b s z)/2-IZR n*PI = s*s/2*(cn n+uu b k*(fst z*fst z)+vv b k*(snd z*snd z))) by (rewrite phom; unfold cn; field; lra).
   assert (H: ph k (om al b s z)/2-ph k al/2 = s*s/2*(uu b k*(fst z*fst z)+vv b k*(snd z*snd z))) by (rewrite phom; field).
   assert (Hb: Rabs (ph k (om al b s z)/2-ph k al/2)<=2*(Bb b*m)). { rewrite H,Rabs_mult,(Rabs_right (s*s/2)) by lra. pose proof (uv_maj b k) as Q. fold m in Q. destruct Cz as [[x1 x2] [y1 y2]]. assert (X: 0<=fst z*fst z<=4) by (split; nra). assert (Y: 0<=snd z*snd z<=4) by (split; nra).
     assert (R1: Rabs (uu b k*(fst z*fst z)+vv b k*(snd z*snd z))<=4*(Bb b*m)). { eapply Rle_trans. apply Rabs_triang. rewrite (Rabs_mult (uu b k)),(Rabs_mult (vv b k)),(Rabs_right (fst z*fst z)),(Rabs_right (snd z*snd z)) by lra. pose proof (Rabs_pos (uu b k)). pose proof (Rabs_pos (vv b k)). assert (Rabs (uu b k)*(fst z*fst z)<=Rabs (uu b k)*4) by (apply Rmult_le_compat_l; lra). assert (Rabs (vv b k)*(snd z*snd z)<=Rabs (vv b k)*4) by (apply Rmult_le_compat_l; lra). lra. }
     apply Rle_trans with (1/2*(4*(Bb b*m))). apply Rmult_le_compat; try lra; try apply Rabs_pos. nra. lra. }
   split.
   + assert (D: Rabs (IZR n-IZR n0)*PI<=PI+2*(Bb b*m)). { rewrite <- (Rabs_right PI) at 1 by lra. rewrite <- Rabs_mult. replace ((IZR n-IZR n0)*PI) with (-(ph k (om al b s z)/2-IZR n*PI)+(ph k (om al b s z)/2-ph k al/2)+(ph k al/2-IZR n0*PI)) by ring. eapply Rle_trans. apply Rabs_triang. eapply Rle_trans. apply Rplus_le_compat_r. apply Rabs_triang. rewrite Rabs_Ropp. lra. }
     assert (D2: Rabs (IZR n-IZR n0)<=INR M). { rewrite EM. apply Rmult_le_reg_r with PI; auto. eapply Rle_trans; [exact D|]. assert (b1: 0<=Bb b*m) by (apply Rmult_le_pos; lra). assert (Q1: (2*Bb b+3)*m<=INR K0*m) by (apply Rmult_le_compat_r; lra). assert (Q2: (2*Bb b+3)*m*PI<=INR K0*m*PI) by (apply Rmult_le_compat_r; lra). assert (Q3: 2*(Bb b*m)*1<=2*(Bb b*m)*PI) by (apply Rmult_le_compat_l; lra). assert (Q4: PI*1<=PI*m) by (apply Rmult_le_compat_l; lra). lra. }
     rewrite INR_IZR_INZ in D2. rewrite <- minus_IZR,<- abs_IZR in D2. apply le_IZR in D2. unfold zl. apply in_map_iff. exists (Z.to_nat (n-n0+Z.of_nat M)). split. rewrite Z2Nat.id by lia. lia. apply in_seq. lia.
   + split. exact Cz. rewrite E,Rabs_mult,(Rabs_right (s*s/2)) in P2 by lra. set (T := Rabs (cn n+uu b k*(fst z*fst z)+vv b k*(snd z*snd z))) in *. set (Sn := Rabs (sin (ph k (om al b s z)/2))) in *. apply Rmult_le_reg_l with (m*m*m*(s*s)). now apply Rmult_lt_0_compat. replace (m*m*m*(s*s)*w) with (4*(gam*(s*s))) by (unfold w; field; lra). replace (m^3) with (m*m*m) in Bz by ring. assert (Q: m*m*m*(s*s/2*T)<=m*m*m*(2*Sn)) by (apply Rmult_le_compat_l; lra). lra.
 - unfold zl. rewrite map_length,seq_length. rewrite plus_INR,mult_INR,EM. cbn [INR]. replace (12*(w/lam)) with (48*(Bi bi*gam)*/(m*m*m*m)) by (unfold w,lam; field; lra). assert (Q: (1+1)*(INR K0*m)+1<=3*(INR K0*m)). { assert (1*1<=INR K0*m) by (apply Rmult_le_compat; lra). lra. } assert (P: 0<=48*(Bi bi*gam)*/(m*m*m*m)). { apply Rmult_le_pos. assert (0<=Bi bi*gam) by (apply Rmult_le_pos; lra). lra. apply Rlt_le,Rinv_0_lt_compat. apply Rmult_lt_0_compat; lra. }
   eapply Rle_trans. apply Rmult_le_compat_r; [exact P|exact Q]. right. field. lra.
 - apply petit_L. assert (0<w/lam) by (apply Rdiv_lt_0_compat; lra). lra. intros n _. pose proof (uv_min b bi Hbi k) as Um. fold m in Um. assert (L: lam<=Rmax (Rabs (uu b k)) (Rabs (vv b k))). { unfold lam. apply Rmult_le_reg_l with (Bi bi); auto. replace (Bi bi*(m/Bi bi)) with m by (field; lra). exact Um. }
   unfold Rmax in L. destruct (Rle_dec (Rabs (uu b k)) (Rabs (vv b k))).
   + apply (petit_s _ (fun z => (fun z => (1<=fst z<=2 /\ 1<=snd z<=2) /\ Rabs (cn n+vv b k*(fst z*fst z)+uu b k*(snd z*snd z))<=w) (snd z,fst z)) (12*(w/lam))). intros z [[h1 h2] h3]. cbn [fst snd]. split; auto. replace (cn n+vv b k*(snd z*snd z)+uu b k*(fst z*fst z)) with (cn n+uu b k*(fst z*fst z)+vv b k*(snd z*snd z)) by ring. exact h3. lra. apply (petit_swap (fun z => (1<=fst z<=2 /\ 1<=snd z<=2) /\ Rabs (cn n+vv b k*(fst z*fst z)+uu b k*(snd z*snd z))<=w)). apply bande; auto.
   + apply bande; auto. Qed.
(* tous les k de norme m *)
Definition kl (m:nat) : list (Z*Z) := flat_map (fun i => let a := (Z.of_nat i-Z.of_nat m)%Z in [(a,(Z.of_nat m-Z.abs a)%Z);(a,(-(Z.of_nat m-Z.abs a))%Z)]) (seq 0 (2*m+1)).
Lemma kl_in k : In k (kl (nk k)). Proof. destruct k as [x y]. unfold kl,nk. cbn [fst snd]. apply in_flat_map. exists (Z.to_nat (x+Z.of_nat (Z.to_nat (Z.abs x+Z.abs y)))). split. apply in_seq. lia. rewrite Z2Nat.id by lia. replace (x+Z.of_nat (Z.to_nat (Z.abs x+Z.abs y))-Z.of_nat (Z.to_nat (Z.abs x+Z.abs y)))%Z with x by lia. rewrite Z2Nat.id by lia. destruct (Z_le_dec 0 y). left. f_equal. lia. right. left. f_equal. lia. Qed.
Lemma kl_len m : length (kl m) = (2*(2*m+1))%nat. Proof. unfold kl. rewrite (fm2 _ (seq 0 (2*m+1))). now rewrite seq_length. reflexivity. Qed.
Theorem mauvais : petit (fun z => carre z /\ ~DD al b s gam 3 z) (1728*INR K0*Bi bi*gam).
Proof. pose proof Bi1 as b0. pose proof (Bb0 b) as bb. set (Q := 144*INR K0*Bi bi*gam). assert (Q0: 0<=Q) by (unfold Q; repeat apply Rmult_le_pos; lra).
 apply (petit_s _ (fun z => exists n:nat, (exists k, In k (kl (S n)) /\ (k<>(0,0)%Z /\ nk k = S n /\ mauv k z))) (12*Q)). 2:{ right. unfold Q. ring. }
 - intros z [Cz H]. assert (X: exists k:Z*Z, k<>(0,0)%Z /\ nf k^3*Rabs (sin (ph k (om al b s z)/2))<gam*(s*s)). { apply Classical_Prop.NNPP. intro N. apply H. split. exact Cz. intros k Hk. apply Rnot_lt_le. intro L. apply N. now exists k. }
   destruct X as [k [Hk Hb]]. assert (n1: (1<=nk k)%nat). { destruct k as [x y]. unfold nk. cbn [fst snd]. assert (x<>0 \/ y<>0)%Z. { destruct (Z.eq_dec x 0) as [->|]; [|auto]. right. intros ->. now apply Hk. } lia. } exists (nk k-1)%nat. exists k. replace (S (nk k-1)) with (nk k) by lia. split. apply kl_in. repeat split; auto; apply Cz.
 - apply (petit_U _ (fun n => 12*Q*/(INR (S n)*INR (S (S n))))). 2:{ apply (ser_val _ (12*Q*1)); [|ring]. apply ser_scal. exact tele. }
   intro n. set (m := INR (S n)). assert (m1: 1<=m) by (unfold m; rewrite S_INR; pose proof (pos_INR n); lra). assert (Em: INR (S (S n)) = m+1) by (unfold m; rewrite (S_INR (S n)); reflexivity). rewrite Em.
   assert (m3: 0</(m*m*m)) by (apply Rinv_0_lt_compat; repeat apply Rmult_lt_0_compat; lra).
   apply (petit_s _ (fun z => exists k, In k (kl (S n)) /\ (k<>(0,0)%Z /\ nk k = S n /\ mauv k z)) (INR (length (kl (S n)))*(Q*/(m*m*m)))); auto.
   + rewrite kl_len,!mult_INR,plus_INR,mult_INR. fold m. cbn [INR]. replace ((1+1)*((1+1)*m+1)*(Q*/(m*m*m))) with (Q*((4*m+2)*/(m*m*m))) by (field; lra). replace (12*Q*/(m*(m+1))) with (Q*(12*/(m*(m+1)))) by (field; lra). apply Rmult_le_compat_l; auto. apply Rmult_le_reg_r with (m*m*m*(m+1)). repeat apply Rmult_lt_0_compat; lra. replace ((4*m+2)*/(m*m*m)*(m*m*m*(m+1))) with ((4*m+2)*(m+1)) by (field; lra). replace (12*/(m*(m+1))*(m*m*m*(m+1))) with (12*(m*m)) by (field; lra). nra.
   + apply petit_L. apply Rmult_le_pos; lra. intros k _. destruct (Classical_Prop.classic (k<>(0,0)%Z /\ nk k = S n)) as [[h1 h2]|h]. apply (petit_s _ (mauv k) (Q*/(m*m*m))). now intros z [_ [_ Hz]]. lra. assert (E: nf k = m) by (unfold m; rewrite <- h2; symmetry; apply nk_nf). rewrite <- E. unfold Q. now apply bad_k. apply (petit_s _ (fun _ => False) 0). intros z [h1 [h2 _]]. now apply h. apply Rmult_le_pos; lra. apply petit_vide. lra. Qed.
End S.
End M.
