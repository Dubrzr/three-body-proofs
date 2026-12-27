(* Un astre leger entre deux autres : jamais plus d'un demi-tour, donc un nombre limite de traversees. *)
From Coq Require Import Reals Arith Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Bodies Crossing Meeting HalfTurn. Open Scope R_scope.
Definition dot d (u w:nat->R) := sum d (fun j => u j*w j).
Lemma dot_sym d u w : dot d u w = dot d w u. Proof. apply sum_e. intros. ring. Qed.
Lemma dot_l d u w k c : dot d (fun j => u j+c*w j) k = dot d u k+c*dot d w k. Proof. unfold dot. rewrite <- sum_c,<- sum_p. apply sum_e. intros. ring. Qed.
Lemma dot_c d c u w : dot d (fun j => c*u j) w = c*dot d u w. Proof. unfold dot. rewrite <- sum_c. apply sum_e. intros. ring. Qed.
Lemma dot_cc d c k u w : dot d (fun j => c*u j) (fun j => k*w j) = c*k*dot d u w. Proof. rewrite dot_c,dot_sym,dot_c,(dot_sym d w u). ring. Qed.
Lemma dot_e d u u' w w' : (forall j, (j<d)%nat -> u j = u' j) -> (forall j, (j<d)%nat -> w j = w' j) -> dot d u w = dot d u' w'. Proof. intros H K. apply sum_e. intros j Hj. now rewrite H,K. Qed.
Lemma dot_pos d u : 0<=dot d u u. Proof. apply sum_pos. intros. nra. Qed.
Lemma dot_cs d u w : dot d u w^2<=dot d u u*dot d w w.
Proof. pose proof (bil_cs 1 d (fun _ => 1) (fun _ _ => Rlt_0_1) (fun _ => u) (fun _ => w)) as Q. unfold bil in Q. cbn [sum] in Q. rewrite !Rplus_0_l,!Rmult_1_l in Q. exact Q. Qed.
Lemma bil3 d m f g : bil 3 d m f g = m 0%nat*dot d (f 0%nat) (g 0%nat)+m 1%nat*dot d (f 1%nat) (g 1%nat)+m 2%nat*dot d (f 2%nat) (g 2%nat). Proof. unfold bil,dot. cbn [sum]. ring. Qed.
Section Ja.
Variables (d:nat) (m:nat->R). Hypothesis Hm : forall i, (i<3)%nat -> 0<m i.
Notation m0 := (m 0%nat). Notation m1 := (m 1%nat). Notation m2 := (m 2%nat). Notation MM := (m0+m1+m2). Notation B := (bil 3 d m).
Lemma M3 : 0<m0 /\ 0<m1 /\ 0<m2. Proof. repeat split; apply Hm; lia. Qed.
Definition c0 := sqrt (m0*m2/((m0+m1)*(m1+m2))).
Lemma c0_ : 0<c0<1 /\ c0*c0 = m0*m2/((m0+m1)*(m1+m2)).
Proof. destruct M3 as [a [b c]]. assert (D: 0<(m0+m1)*(m1+m2)) by (apply Rmult_lt_0_compat; lra). assert (P: 0<m0*m2) by now apply Rmult_lt_0_compat. assert (Q: 0<m0*m2/((m0+m1)*(m1+m2))) by now apply Rdiv_lt_0_compat. assert (E: c0*c0 = m0*m2/((m0+m1)*(m1+m2))) by (apply sqrt_sqrt; lra). assert (s0: 0<c0) by now apply sqrt_lt_R0. split; auto. split; auto. apply Rnot_le_lt. intro L. assert (1*1<=c0*c0) by (apply Rmult_le_compat; lra). rewrite E in H. apply Rmult_le_compat_r with (r:=(m0+m1)*(m1+m2)) in H; [|lra]. replace (m0*m2/((m0+m1)*(m1+m2))*((m0+m1)*(m1+m2))) with (m0*m2) in H by (field; lra). assert (0<m1*(m0+m1+m2)) by (apply Rmult_lt_0_compat; lra). lra. Qed.
Section Xy.
Variables x y : nat->nat->R. Hypotheses (Cx : forall j, (j<d)%nat -> m0*x 0%nat j+m1*x 1%nat j+m2*x 2%nat j = 0) (Cy : forall j, (j<d)%nat -> m0*y 0%nat j+m1*y 1%nat j+m2*y 2%nat j = 0).
(* les barycentres des deux paires *)
Definition g j := (m0*x 0%nat j+m1*x 1%nat j)/(m0+m1). Definition g' j := (m1*y 1%nat j+m2*y 2%nat j)/(m1+m2).
Definition cp i := match i with 2%nat => -(m0+m1)/m2 | _ => 1 end. Definition cp' i := match i with 0%nat => -(m1+m2)/m0 | _ => 1 end.
Definition p i j := cp i*g j. Definition p' i j := cp' i*g' j.
Definition a j := x 0%nat j-x 1%nat j. Definition b j := y 2%nat j-y 1%nat j.
Definition ce i := match i with 0%nat => m1/(m0+m1) | 1%nat => -m0/(m0+m1) | _ => 0 end. Definition ce' i := match i with 0%nat => 0 | 1%nat => -m2/(m1+m2) | _ => m1/(m1+m2) end.
Definition e i j := ce i*a j. Definition e' i j := ce' i*b j.
Lemma x_pe i j : (i<3)%nat -> (j<d)%nat -> x i j = p i j+1*e i j.
Proof. intros Hi Hj. destruct M3 as [a0 [b0 c]]. pose proof (Cx j Hj) as C. assert (E: x 2%nat j = -(m0*x 0%nat j+m1*x 1%nat j)/m2) by (apply Rmult_eq_reg_l with m2; [|lra]; replace (m2*(-(m0*x 0%nat j+m1*x 1%nat j)/m2)) with (-(m0*x 0%nat j+m1*x 1%nat j)) by (field; lra); lra). destruct i as [|[|[|i]]]; [| | |lia]; unfold p,e,g,a,cp,ce. field; lra. field; lra. rewrite E. field; lra. Qed.
Lemma y_pe i j : (i<3)%nat -> (j<d)%nat -> y i j = p' i j+1*e' i j.
Proof. intros Hi Hj. destruct M3 as [a0 [b0 c]]. pose proof (Cy j Hj) as C. assert (E: y 0%nat j = -(m1*y 1%nat j+m2*y 2%nat j)/m0) by (apply Rmult_eq_reg_l with m0; [|lra]; replace (m0*(-(m1*y 1%nat j+m2*y 2%nat j)/m0)) with (-(m1*y 1%nat j+m2*y 2%nat j)) by (field; lra); lra). destruct i as [|[|[|i]]]; [| | |lia]; unfold p',e',g',b,cp',ce'. rewrite E. field; lra. field; lra. field; lra. Qed.
Lemma bil_e (f f' h h':nat->nat->R) : (forall i j, (i<3)%nat -> (j<d)%nat -> f i j = f' i j) -> (forall i j, (i<3)%nat -> (j<d)%nat -> h i j = h' i j) -> B f h = B f' h'.
Proof. intros H K. apply sum_e. intros i Hi. f_equal. apply sum_e. intros j Hj. now rewrite H,K. Qed.
Lemma Bee : B e e = m0*m1/(m0+m1)*dot d a a. Proof. destruct M3 as [a0 [b0 c]]. rewrite bil3. unfold e. rewrite !dot_cc. unfold cp,cp',ce,ce'. field. lra. Qed.
Lemma Bee' : B e' e' = m1*m2/(m1+m2)*dot d b b. Proof. destruct M3 as [a0 [b0 c]]. rewrite bil3. unfold e'. rewrite !dot_cc. unfold cp,cp',ce,ce'. field. lra. Qed.
Lemma Bpe : B p e = 0. Proof. destruct M3 as [a0 [b0 c]]. rewrite bil3. unfold p,e. rewrite !dot_cc. unfold cp,cp',ce,ce'. field. lra. Qed.
Lemma Bpe' : B p' e' = 0. Proof. destruct M3 as [a0 [b0 c]]. rewrite bil3. unfold p',e'. rewrite !dot_cc. unfold cp,cp',ce,ce'. field. lra. Qed.
Lemma Bpp : B p p = (m0+m1)*MM/m2*dot d g g. Proof. destruct M3 as [a0 [b0 c]]. rewrite bil3. unfold p. rewrite !dot_cc. unfold cp,cp',ce,ce'. field. lra. Qed.
Lemma Bpp' : B p' p' = (m1+m2)*MM/m0*dot d g' g'. Proof. destruct M3 as [a0 [b0 c]]. rewrite bil3. unfold p'. rewrite !dot_cc. unfold cp,cp',ce,ce'. field. lra. Qed.
Lemma Bqq : B p p' = -MM*dot d g g'. Proof. destruct M3 as [a0 [b0 c]]. rewrite bil3. unfold p,p'. rewrite !dot_cc. unfold cp,cp',ce,ce'. field. lra. Qed.
Lemma Bx : B x x = B p p+B e e. Proof. rewrite (bil_e x (fun i j => p i j+1*e i j) x (fun i j => p i j+1*e i j) x_pe x_pe). rewrite bil_l,(bil_sym _ _ _ p (fun i j => p i j+1*e i j)),(bil_sym _ _ _ e (fun i j => p i j+1*e i j)),!bil_l,(bil_sym _ _ _ e p),Bpe. ring. Qed.
Lemma By : B y y = B p' p'+B e' e'. Proof. rewrite (bil_e y (fun i j => p' i j+1*e' i j) y (fun i j => p' i j+1*e' i j) y_pe y_pe). rewrite bil_l,(bil_sym _ _ _ p' (fun i j => p' i j+1*e' i j)),(bil_sym _ _ _ e' (fun i j => p' i j+1*e' i j)),!bil_l,(bil_sym _ _ _ e' p'),Bpe'. ring. Qed.
Lemma Bxy : B x y = B p p'+B e y+B p e'.
Proof. rewrite (bil_e x (fun i j => p i j+1*e i j) y y x_pe (fun _ _ _ _ => eq_refl)). rewrite bil_l. rewrite (bil_e p p y (fun i j => p' i j+1*e' i j) (fun _ _ _ _ => eq_refl) y_pe). rewrite (bil_sym _ _ _ p (fun i j => p' i j+1*e' i j)),bil_l,(bil_sym _ _ _ p' p),(bil_sym _ _ _ e' p). ring. Qed.
Lemma cs_ f h : B f h<=sqrt (B f f)*sqrt (B h h).
Proof. pose proof (bil_cs 3 d m Hm f h) as Q. pose proof (bil_pos 3 d m Hm f) as F. pose proof (bil_pos 3 d m Hm h) as H. rewrite <- sqrt_mult by auto. eapply Rle_trans. apply Rle_abs. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. rewrite Rsqr_pow2. exact Q. Qed.
Lemma principal : B p p'<=c0*(sqrt (B p p)*sqrt (B p' p')).
Proof. destruct M3 as [a0 [b0 c]]. destruct c0_ as [[c1 _] cc]. pose proof (bil_pos 3 d m Hm p) as F. pose proof (bil_pos 3 d m Hm p') as H. rewrite <- sqrt_mult by auto. rewrite <- (sqrt_square c0) by lra. rewrite <- sqrt_mult; [|nra|now apply Rmult_le_pos]. eapply Rle_trans. apply Rle_abs. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. rewrite Rsqr_pow2,cc,Bqq,Bpp,Bpp'.
 pose proof (dot_cs d g g') as Q. replace (m0*m2/((m0+m1)*(m1+m2))*((m0+m1)*MM/m2*dot d g g*((m1+m2)*MM/m0*dot d g' g'))) with (MM^2*(dot d g g*dot d g' g')) by (field; lra). replace ((-MM*dot d g g')^2) with (MM^2*dot d g g'^2) by ring. apply Rmult_le_compat_l; auto. apply pow2_ge_0. Qed.
(* la distance entre 0 et 2 est bornee par la taille *)
Lemma dist2_ (z:nat->nat->R) : dist d (z 0%nat) (z 2%nat)^2<=(/m0+/m2)*B z z.
Proof. destruct M3 as [a0 [b0 c]]. assert (E: dist d (z 0%nat) (z 2%nat)^2 = dot d (z 0%nat) (z 0%nat)-2*dot d (z 0%nat) (z 2%nat)+dot d (z 2%nat) (z 2%nat)). { replace (dist d (z 0%nat) (z 2%nat)^2) with (dist d (z 0%nat) (z 2%nat)*dist d (z 0%nat) (z 2%nat)) by ring. rewrite dist2. unfold dot. transitivity (sum d (fun j => z 0%nat j*z 0%nat j+(-2*(z 0%nat j*z 2%nat j)+z 2%nat j*z 2%nat j))). apply sum_e; intros; ring. rewrite !sum_p,sum_c. ring. }
 rewrite E,bil3. pose proof (dot_pos d (z 1%nat)) as P1. set (A0 := dot d (z 0%nat) (z 0%nat)). set (A2 := dot d (z 2%nat) (z 2%nat)). set (A1 := dot d (z 1%nat) (z 1%nat)) in *.
 (* 0 <= |m0 z0+m2 z2|^2/(m0 m2) *)
 pose proof (dot_pos d (fun j => m0*z 0%nat j+m2*z 2%nat j)) as P. rewrite dot_l,(dot_sym d (fun j => m0*z 0%nat j)),(dot_sym d (z 2%nat) (fun j => m0*z 0%nat j+m2*z 2%nat j)),dot_l,(dot_sym d (fun j => m0*z 0%nat j+m2*z 2%nat j)) in P || idtac.
 assert (P': 0<=m0^2*A0+2*(m0*m2)*dot d (z 0%nat) (z 2%nat)+m2^2*A2). { assert (Q: dot d (fun j => m0*z 0%nat j+m2*z 2%nat j) (fun j => m0*z 0%nat j+m2*z 2%nat j) = m0^2*A0+2*(m0*m2)*dot d (z 0%nat) (z 2%nat)+m2^2*A2). { unfold A0,A2,dot. rewrite <- !sum_c,<- !sum_p. apply sum_e. intros. ring. } rewrite <- Q. apply dot_pos. }
 assert (F: (/m0+/m2)*(m0*A0+m1*A1+m2*A2)-(A0-2*dot d (z 0%nat) (z 2%nat)+A2) = (/m0+/m2)*(m1*A1)+(m0^2*A0+2*(m0*m2)*dot d (z 0%nat) (z 2%nat)+m2^2*A2)*(/m0*/m2)) by (field; lra). assert (i0: 0</m0) by now apply Rinv_0_lt_compat. assert (i2: 0</m2) by now apply Rinv_0_lt_compat.
 assert (0<=(/m0+/m2)*(m1*A1)) by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]). assert (0<=(m0^2*A0+2*(m0*m2)*dot d (z 0%nat) (z 2%nat)+m2^2*A2)*(/m0*/m2)) by (apply Rmult_le_pos; auto; apply Rlt_le; now apply Rmult_lt_0_compat). lra. Qed.
Definition Kc := (m0*m1/(m0+m1)+m1*m2/(m1+m2)+1)*(/m0+/m2+1).
Lemma Kc1 : 1<=Kc /\ m0*m1/(m0+m1)*(/m0+/m2)<=Kc^2 /\ m1*m2/(m1+m2)*(/m0+/m2)<=Kc^2.
Proof. destruct M3 as [a0 [b0 c]]. assert (i0: 0</m0) by now apply Rinv_0_lt_compat. assert (i2: 0</m2) by now apply Rinv_0_lt_compat. assert (u: 0<m0*m1/(m0+m1)) by (apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|lra]). assert (w: 0<m1*m2/(m1+m2)) by (apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|lra]). unfold Kc. set (u0 := m0*m1/(m0+m1)) in *. set (w0 := m1*m2/(m1+m2)) in *. set (k := /m0+/m2). assert (k0: 0<k) by (unfold k; lra).
 assert (K1: 1<=(u0+w0+1)*(k+1)). { rewrite <- (Rmult_1_r 1) at 1. apply Rmult_le_compat; lra. } assert (K2: (u0+w0+1)*(k+1)<=((u0+w0+1)*(k+1))^2) by nra. split; auto. split; (eapply Rle_trans; [|exact K2]); apply Rmult_le_compat; lra. Qed.
Theorem proche eta : 0<=eta -> dist d (x 1%nat) (x 0%nat)<=eta*dist d (x 0%nat) (x 2%nat) -> dist d (y 1%nat) (y 2%nat)<=eta*dist d (y 0%nat) (y 2%nat) -> B x y<=(c0+2*Kc*eta)*(sqrt (B x x)*sqrt (B y y)).
Proof. intros He Hx Hy. destruct M3 as [a0 [b0 c]]. destruct c0_ as [[c1 _] _]. destruct Kc1 as [K1 [K2 K3]]. pose proof (bil_pos 3 d m Hm x) as X0. pose proof (bil_pos 3 d m Hm y) as Y0. pose proof (bil_pos 3 d m Hm p) as P0. pose proof (bil_pos 3 d m Hm p') as P0'. pose proof (bil_pos 3 d m Hm e) as E0. pose proof (bil_pos 3 d m Hm e') as E0'.
 assert (S: forall u w k, 0<=w -> 0<=k -> u<=k^2*w -> sqrt u<=k*sqrt w). { intros u w k Hw Hk H. rewrite <- (sqrt_pow2 k Hk) at 1. rewrite <- sqrt_mult; auto. now apply sqrt_le_1_alt. apply pow2_ge_0. }
 assert (Ds: forall u w, dist d u w^2 = dot d (fun j => u j-w j) (fun j => u j-w j)). { intros u w. replace (dist d u w^2) with (dist d u w*dist d u w) by ring. rewrite dist2. apply sum_e. intros. ring. }
 assert (Dn: forall u w, 0<=dist d u w) by (intros; apply sqrt_pos).
 assert (Ea: dot d a a<=eta^2*((/m0+/m2)*B x x)). { replace (dot d a a) with (dist d (x 1%nat) (x 0%nat)^2) by (rewrite dsym,Ds; reflexivity). apply Rle_trans with ((eta*dist d (x 0%nat) (x 2%nat))^2). apply pow_incr. auto. rewrite Rpow_mult_distr. apply Rmult_le_compat_l. apply pow2_ge_0. apply dist2_. }
 assert (Eb: dot d b b<=eta^2*((/m0+/m2)*B y y)). { replace (dot d b b) with (dist d (y 1%nat) (y 2%nat)^2) by (rewrite dsym,Ds; reflexivity). apply Rle_trans with ((eta*dist d (y 0%nat) (y 2%nat))^2). apply pow_incr. auto. rewrite Rpow_mult_distr. apply Rmult_le_compat_l. apply pow2_ge_0. apply dist2_. }
 assert (u: 0<m0*m1/(m0+m1)) by (apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|lra]). assert (w: 0<m1*m2/(m1+m2)) by (apply Rdiv_lt_0_compat; [now apply Rmult_lt_0_compat|lra]). assert (ke: 0<=Kc*eta) by (apply Rmult_le_pos; lra).
 assert (Se: sqrt (B e e)<=Kc*eta*sqrt (B x x)). { apply S; auto. rewrite Bee. apply Rle_trans with (m0*m1/(m0+m1)*(eta^2*((/m0+/m2)*B x x))). apply Rmult_le_compat_l; lra. replace (m0*m1/(m0+m1)*(eta^2*((/m0+/m2)*B x x))) with ((m0*m1/(m0+m1)*(/m0+/m2))*(eta^2*B x x)) by ring. replace ((Kc*eta)^2*B x x) with (Kc^2*(eta^2*B x x)) by ring. apply Rmult_le_compat_r; auto. apply Rmult_le_pos; auto. apply pow2_ge_0. }
 assert (Se': sqrt (B e' e')<=Kc*eta*sqrt (B y y)). { apply S; auto. rewrite Bee'. apply Rle_trans with (m1*m2/(m1+m2)*(eta^2*((/m0+/m2)*B y y))). apply Rmult_le_compat_l; lra. replace (m1*m2/(m1+m2)*(eta^2*((/m0+/m2)*B y y))) with ((m1*m2/(m1+m2)*(/m0+/m2))*(eta^2*B y y)) by ring. replace ((Kc*eta)^2*B y y) with (Kc^2*(eta^2*B y y)) by ring. apply Rmult_le_compat_r; auto. apply Rmult_le_pos; auto. apply pow2_ge_0. }
 assert (Sp: sqrt (B p p)<=sqrt (B x x)) by (apply sqrt_le_1_alt; rewrite Bx; lra). assert (Sp': sqrt (B p' p')<=sqrt (B y y)) by (apply sqrt_le_1_alt; rewrite By; lra).
 pose proof (sqrt_pos (B p p)) as q1. pose proof (sqrt_pos (B p' p')) as q2. pose proof (sqrt_pos (B x x)) as q3. pose proof (sqrt_pos (B y y)) as q4. pose proof (sqrt_pos (B e e)) as q5. pose proof (sqrt_pos (B e' e')) as q6.
 set (sx := sqrt (B x x)) in *. set (sy := sqrt (B y y)) in *. rewrite Bxy. pose proof principal as T1. pose proof (cs_ e y) as T2. pose proof (cs_ p e') as T3. fold sy in T2.
 assert (U1: c0*(sqrt (B p p)*sqrt (B p' p'))<=c0*(sx*sy)) by (apply Rmult_le_compat_l; [lra|apply Rmult_le_compat; auto]). assert (U2: sqrt (B e e)*sy<=Kc*eta*sx*sy) by (apply Rmult_le_compat_r; auto). assert (U3: sqrt (B p p)*sqrt (B e' e')<=sx*(Kc*eta*sy)) by (apply Rmult_le_compat; auto). lra. Qed.
End Xy.
End Ja.
Lemma sum_ge c f n : (forall k, (k<n)%nat -> c<=f k) -> INR n*c<=sum n f.
Proof. induction n as [|n IH]; intro H. simpl. lra. rewrite S_INR. cbn [sum]. pose proof (IH ltac:(intros; apply H; lia)). pose proof (H n ltac:(lia)). lra. Qed.
(* une traversee coute au moins l'angle ga *)
Theorem cout d m q eta ga s u i j : (forall i, (i<3)%nat -> 0<m i) -> no_collision 3 d q -> centred 3 d m q -> 0<=eta -> 0<=ga<=PI -> c0 m+2*Kc m*eta<=cos ga -> (i = 0%nat \/ i = 2%nat) -> (j = 0%nat \/ j = 2%nat) -> j<>i ->
 next_to d q eta i s -> next_to d q eta j u -> ga<=angle 3 d m q s u.
Proof. intros Hm HC HG e0 Hga Ee S1 S2 Ha N1 N2.
 assert (HG': forall s j, (j<d)%nat -> m 0%nat*pos q 0%nat s j+m 1%nat*pos q 1%nat s j+m 2%nat*pos q 2%nat s j = 0) by (intros s0 j0 Hj; pose proof (HG s0 j0 Hj) as Q; cbn [sum] in Q; lra).
 pose proof (I0 3 d m q ltac:(lia) Hm HC s) as i1. pose proof (I0 3 d m q ltac:(lia) Hm HC u) as i2. assert (P: 0<sqrt (size 3 d m q s)*sqrt (size 3 d m q u)) by (apply Rmult_lt_0_compat; now apply sqrt_lt_R0).
 assert (Sy: together 3 d m q s u = together 3 d m q u s) by exact (bil_sym 3 d m (pt q s) (pt q u)).
 assert (Z: together 3 d m q s u<=cos ga*(sqrt (size 3 d m q s)*sqrt (size 3 d m q u))).
 { apply Rle_trans with ((c0 m+2*Kc m*eta)*(sqrt (size 3 d m q s)*sqrt (size 3 d m q u))). 2: { apply Rmult_le_compat_r; lra. } unfold next_to in N1,N2. rewrite !I_bil. destruct S1 as [E1|E1]; destruct S2 as [E2|E2]; rewrite E1 in N1; rewrite E2 in N2; try congruence.
   - apply (proche d m Hm (fun i => pos q i s) (fun i => pos q i u) (HG' s) (HG' u) eta e0 N1 N2).
   - rewrite Sy,(Rmult_comm (sqrt _)). apply (proche d m Hm (fun i => pos q i u) (fun i => pos q i s) (HG' u) (HG' s) eta e0 N2 N1). }
 unfold angle. set (z := together 3 d m q s u/(sqrt (size 3 d m q s)*sqrt (size 3 d m q u))). assert (z1: z<=cos ga). { apply Rmult_le_reg_r with (sqrt (size 3 d m q s)*sqrt (size 3 d m q u)); auto. unfold z,Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. exact Z. }
 assert (zb: -1<=z<=1). { pose proof (c_b 3 d m q ltac:(lia) Hm HC s u) as Cb. unfold A in Cb. assert (z^2<=1). { apply Rmult_le_reg_r with ((sqrt (size 3 d m q s)*sqrt (size 3 d m q u))*(sqrt (size 3 d m q s)*sqrt (size 3 d m q u))). now apply Rmult_lt_0_compat. unfold z. replace ((together 3 d m q s u/(sqrt (size 3 d m q s)*sqrt (size 3 d m q u)))^2*((sqrt (size 3 d m q s)*sqrt (size 3 d m q u))*(sqrt (size 3 d m q s)*sqrt (size 3 d m q u)))) with (together 3 d m q s u^2). lra. field. split; apply Rgt_not_eq,sqrt_lt_R0; auto. } nra. }
 apply Rnot_lt_le. intro G. pose proof (acos_bound z). assert (cos ga<cos (acos z)) by (apply cos_decreasing_1; lra). rewrite cos_acos in H0 by auto. lra. Qed.
(* une precision qui convient, des que ga est plus petit que l'ecart *)
Lemma precis m ga : (forall i, (i<3)%nat -> 0<m i) -> 0<=ga -> ga<gap m -> exists eta, 0<eta /\ c0 m+2*Kc m*eta<=cos ga.
Proof. intros Hm g0 g1. destruct (c0_ m Hm) as [[c1 c2] _]. destruct (Kc1 m Hm) as [K1 _]. change (gap m) with (acos (c0 m)) in g1. pose proof (acos_bound (c0 m)) as ab. assert (cg: c0 m<cos ga). { rewrite <- (cos_acos (c0 m)) by lra. apply cos_decreasing_1; lra. }
 exists ((cos ga-c0 m)/(2*Kc m)). split. apply Rdiv_lt_0_compat; lra. right. field. lra. Qed.
Theorem never_more : never_more_statement.
Proof. intros m Hm n Hn. pose proof PI_RGT_0 as pi0. destruct n as [|n]. simpl in Hn. lra. set (nn := Datatypes.S n) in *. assert (n0: 0<INR nn) by (apply lt_0_INR; unfold nn; lia). assert (n1: 1<=INR nn) by (change 1 with (INR 1); apply le_INR; unfold nn; lia).
 set (ga := PI/INR nn). assert (g0: 0<ga) by now apply Rdiv_lt_0_compat. assert (g1: ga<gap m). { apply Rmult_lt_reg_l with (INR nn); auto. unfold ga. replace (INR nn*(PI/INR nn)) with PI by (field; lra). exact Hn. } assert (g2: ga<=PI). { apply Rmult_le_reg_l with (INR nn); auto. unfold ga. replace (INR nn*(PI/INR nn)) with PI by (field; lra). rewrite <- (Rmult_1_l PI) at 1. apply Rmult_le_compat_r; lra. }
 destruct (precis m ga Hm (Rlt_le _ _ g0) g1) as [eta [e0 Ee]]. exists eta. split; auto.
 intros d q h HN HC HG Hh HE [t [side [Ht [Hs Ha]]]]. destruct (half_turn 3%nat d m q h ltac:(lia) Hm HN HC Hh HE) as [_ L]. specialize (L nn t (fun k Hk => Rlt_le _ _ (Ht k Hk)) (fun k Hk => proj1 (Hs k Hk))).
 assert (A: forall k, (k<nn)%nat -> ga<=angle 3 d m q (t k) (t (Datatypes.S k))).
 { intros k Hk. destruct (Hs k ltac:(lia)) as [_ [S1 N1]]. destruct (Hs (Datatypes.S k) ltac:(lia)) as [_ [S2 N2]]. exact (cout d m q eta ga _ _ _ _ Hm HC HG (Rlt_le _ _ e0) (conj (Rlt_le _ _ g0) g2) Ee S1 S2 (Ha k Hk) N1 N2). }
 pose proof (sum_ge _ _ _ A) as Q. assert (INR nn*ga = PI) by (unfold ga; field; lra). cbv beta in Q. lra. Qed.
