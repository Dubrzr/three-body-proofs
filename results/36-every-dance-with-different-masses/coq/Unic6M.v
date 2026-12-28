(* Resultat VI : deux solutions qui passent par le meme etat au meme instant sont egales tant qu'elles existent. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import SuiteM FlotM ArcM.
Open Scope R_scope.
(* une borne des coefficients du mouvement *)
Definition Bm (mu:ms) := 1+Rabs (m1 mu)+Rabs (m2 mu)+Rabs (m3 mu).
Lemma Bm1 mu : 1<=Bm mu. Proof. unfold Bm. pose proof (Rabs_pos (m1 mu)). pose proof (Rabs_pos (m2 mu)). pose proof (Rabs_pos (m3 mu)). lra. Qed.
Section M.
Variable mu : ms.
Definition s15 (a:etat) : R := (a A3 CX+a A3 CY+a A3 CU+a A3 CV+a A3 CG)+(a A2 CX+a A2 CY+a A2 CU+a A2 CV+a A2 CG)+(a A1 CX+a A1 CY+a A1 CU+a A1 CV+a A1 CG).
Lemma s15_le a b : (forall p c, a p c<=b p c) -> s15 a<=s15 b.
Proof. intro H. unfold s15. pose proof (H A3 CX). pose proof (H A3 CY). pose proof (H A3 CU). pose proof (H A3 CV). pose proof (H A3 CG). pose proof (H A2 CX). pose proof (H A2 CY). pose proof (H A2 CU). pose proof (H A2 CV). pose proof (H A2 CG). pose proof (H A1 CX). pose proof (H A1 CY). pose proof (H A1 CU). pose proof (H A1 CV). pose proof (H A1 CG). lra. Qed.
Lemma s15_un a p c : (forall p c, 0<=a p c) -> a p c<=s15 a.
Proof. intro H. unfold s15. pose proof (H A3 CX). pose proof (H A3 CY). pose proof (H A3 CU). pose proof (H A3 CV). pose proof (H A3 CG). pose proof (H A2 CX). pose proof (H A2 CY). pose proof (H A2 CU). pose proof (H A2 CV). pose proof (H A2 CG). pose proof (H A1 CX). pose proof (H A1 CY). pose proof (H A1 CU). pose proof (H A1 CV). pose proof (H A1 CG). destruct p,c; lra. Qed.
Lemma cs5 a b c d e : (a+b+c+d+e)^2<=5*(a^2+b^2+c^2+d^2+e^2).
Proof. pose proof (pow2_ge_0 (a-b)). pose proof (pow2_ge_0 (a-c)). pose proof (pow2_ge_0 (a-d)). pose proof (pow2_ge_0 (a-e)). pose proof (pow2_ge_0 (b-c)). pose proof (pow2_ge_0 (b-d)). pose proof (pow2_ge_0 (b-e)). pose proof (pow2_ge_0 (c-d)). pose proof (pow2_ge_0 (c-e)). pose proof (pow2_ge_0 (d-e)).
 replace (5*(a^2+b^2+c^2+d^2+e^2)) with ((a+b+c+d+e)^2+((a-b)^2+(a-c)^2+(a-d)^2+(a-e)^2+(b-c)^2+(b-d)^2+(b-e)^2+(c-d)^2+(c-e)^2+(d-e)^2)) by ring. lra. Qed.
Lemma cs3 a b c : (a+b+c)^2<=3*(a^2+b^2+c^2). Proof. pose proof (pow2_ge_0 (a-b)). pose proof (pow2_ge_0 (a-c)). pose proof (pow2_ge_0 (b-c)). replace (3*(a^2+b^2+c^2)) with ((a+b+c)^2+((a-b)^2+(a-c)^2+(b-c)^2)) by ring. lra. Qed.
Lemma cs15 a : (s15 a)^2<=15*s15 (fun p c => a p c^2).
Proof. unfold s15. eapply Rle_trans; [apply cs3|]. pose proof (cs5 (a A3 CX) (a A3 CY) (a A3 CU) (a A3 CV) (a A3 CG)). pose proof (cs5 (a A2 CX) (a A2 CY) (a A2 CU) (a A2 CV) (a A2 CG)). pose proof (cs5 (a A1 CX) (a A1 CY) (a A1 CU) (a A1 CV) (a A1 CG)). lra. Qed.
Lemma majf (g:R->R) a b : a<=b -> (forall t, a<=t<=b -> continuous g t) -> exists M, 0<=M /\ forall t, a<=t<=b -> Rabs (g t)<=M.
Proof. intros ab H. destruct (continuity_ab_maj (fun t => Rabs (g t)) a b ab) as [m [Hm Im]]. { intros c Hc. apply continuity_pt_filterlim. apply (continuous_comp g Rabs). now apply H. apply continuous_Rabs. } exists (Rabs (g m)). split. apply Rabs_pos. exact Hm. Qed.
Lemma cont_sol h A B a b : sol mu h A B -> A<a -> b<B -> a<=b -> exists M, 0<=M /\ forall t p c, a<=t<=b -> Rabs (h t p c)<=M.
Proof. intros H Ha Hb ab. assert (C: forall p c, exists M, 0<=M /\ forall t, a<=t<=b -> Rabs (h t p c)<=M). { intros p c. apply (majf (fun t => h t p c) a b ab). intros t Ht. apply (ex_derive_continuous (fun t => h t p c)). eexists. apply H. lra. }
 destruct (C A3 CX) as [m1 [o1 h1]]. destruct (C A3 CY) as [m2 [o2 h2]]. destruct (C A3 CU) as [m3 [o3 h3]]. destruct (C A3 CV) as [m4 [o4 h4]]. destruct (C A3 CG) as [m5 [o5 h5]].
 destruct (C A2 CX) as [m6 [o6 h6]]. destruct (C A2 CY) as [m7 [o7 h7]]. destruct (C A2 CU) as [m8 [o8 h8]]. destruct (C A2 CV) as [m9 [o9 h9]]. destruct (C A2 CG) as [n1 [q1 k1]].
 destruct (C A1 CX) as [n2 [q2 k2]]. destruct (C A1 CY) as [n3 [q3 k3]]. destruct (C A1 CU) as [n4 [q4 k4]]. destruct (C A1 CV) as [n5 [q5 k5]]. destruct (C A1 CG) as [n6 [q6 k6]].
 exists (m1+m2+m3+m4+m5+m6+m7+m8+m9+n1+n2+n3+n4+n5+n6). split. lra. intros t p c Ht. specialize (h1 t Ht). specialize (h2 t Ht). specialize (h3 t Ht). specialize (h4 t Ht). specialize (h5 t Ht). specialize (h6 t Ht). specialize (h7 t Ht). specialize (h8 t Ht). specialize (h9 t Ht). specialize (k1 t Ht). specialize (k2 t Ht). specialize (k3 t Ht). specialize (k4 t Ht). specialize (k5 t Ht). specialize (k6 t Ht). destruct p,c; lra. Qed.
Lemma prod2 a b a' b' M N : Rabs a<=M -> Rabs b'<=M -> Rabs (a-a')<=N -> Rabs (b-b')<=N -> 0<=M -> 0<=N -> Rabs (a*b-a'*b')<=2*M*N.
Proof. intros. replace (a*b-a'*b') with (a*(b-b')+b'*(a-a')) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult. assert (Rabs a*Rabs (b-b')<=M*N) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs b'*Rabs (a-a')<=M*N) by (apply Rmult_le_compat; auto using Rabs_pos). lra. Qed.
Lemma champ_lip y y' M N : 1<=M -> 0<=N -> (forall p c, Rabs (y p c)<=M) -> (forall p c, Rabs (y' p c)<=M) -> (forall p c, Rabs (y p c-y' p c)<=N) -> forall p c, Rabs (champ mu y p c-champ mu y' p c)<=100*(Bm mu*(M^4*N)).
Proof. intros M1 N0 H H' D. assert (M0: 0<=M) by lra. pose proof (Bm1 mu) as B1.
 assert (P1: 1<=M^2) by (simpl; nra). assert (P2: M^2<=M^3) by (simpl; nra). assert (P3: M^3<=M^4). { replace (M^4) with (M*M^3) by ring. assert (0<=M^3) by (apply pow_le; lra). nra. }
 assert (G2: forall p, Rabs (y p CG*y p CG-y' p CG*y' p CG)<=2*M*N) by (intro; apply prod2; auto). assert (B2: forall (z:etat) p, (forall p c, Rabs (z p c)<=M) -> Rabs (z p CG*z p CG)<=M^2) by (intros z p Hz; rewrite Rabs_mult; simpl; rewrite Rmult_1_r; apply Rmult_le_compat; auto using Rabs_pos).
 assert (G3: forall p, Rabs (y p CG^3-y' p CG^3)<=3*M^2*N). { intro p. replace (y p CG^3-y' p CG^3) with (y p CG*(y p CG*y p CG-y' p CG*y' p CG)+(y' p CG*y' p CG)*(y p CG-y' p CG)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !(Rabs_mult (y p CG) (_-_)),(Rabs_mult (y' p CG*y' p CG) (_-_)).
   assert (Rabs (y p CG)*Rabs (y p CG*y p CG-y' p CG*y' p CG)<=M*(2*M*N)) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs (y' p CG*y' p CG)*Rabs (y p CG-y' p CG)<=M^2*N) by (apply Rmult_le_compat; auto using Rabs_pos). simpl in *. lra. }
 assert (B3: forall (z:etat) p, (forall p c, Rabs (z p c)<=M) -> Rabs (z p CG^3)<=M^3). { intros z p Hz. rewrite <- RPow_abs. apply pow_incr. split. apply Rabs_pos. apply Hz. }
 assert (N4: 0<=M^3*N /\ M^3*N<=M^4*N). { split. apply Rmult_le_pos; auto. apply pow_le; lra. now apply Rmult_le_compat_r. }
 assert (T: forall p c, Rabs (y p c*y p CG^3-y' p c*y' p CG^3)<=4*M^3*N). { intros p c. replace (y p c*y p CG^3-y' p c*y' p CG^3) with (y p c*(y p CG^3-y' p CG^3)+y' p CG^3*(y p c-y' p c)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !(Rabs_mult _ (_-_)).
   assert (Rabs (y p c)*Rabs (y p CG^3-y' p CG^3)<=M*(3*M^2*N)) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs (y' p CG^3)*Rabs (y p c-y' p c)<=M^3*N) by (apply Rmult_le_compat; auto using Rabs_pos). simpl in *. lra. }
 assert (N5: N<=M^4*N). { rewrite <- (Rmult_1_l N) at 1. apply Rmult_le_compat_r; lra. }
 assert (S: forall p c, Rabs (sg (fun q => cr mu p q*(y q c*y q CG^3))/2-sg (fun q => cr mu p q*(y' q c*y' q CG^3))/2)<=12*(Bm mu*(M^3*N))).
 { intros p c. unfold sg. pose proof (T A3 c) as t3. pose proof (T A2 c) as t2. pose proof (T A1 c) as t1. set (a := y A3 c*y A3 CG^3) in *. set (a' := y' A3 c*y' A3 CG^3) in *. set (b := y A2 c*y A2 CG^3) in *. set (b' := y' A2 c*y' A2 CG^3) in *. set (e := y A1 c*y A1 CG^3) in *. set (e' := y' A1 c*y' A1 CG^3) in *.
   replace ((cr mu p A3*a+cr mu p A2*b+cr mu p A1*e)/2-(cr mu p A3*a'+cr mu p A2*b'+cr mu p A1*e')/2) with ((cr mu p A3/2)*(a-a')+(cr mu p A2/2)*(b-b')+(cr mu p A1/2)*(e-e')) by field.
   assert (C: forall q, Rabs (cr mu p q/2)<=Bm mu). { intro q. pose proof (Rle_abs (m1 mu)). pose proof (Rle_abs (m2 mu)). pose proof (Rle_abs (m3 mu)). pose proof (Rle_abs (-m1 mu)) as n1. pose proof (Rle_abs (-m2 mu)) as n2. pose proof (Rle_abs (-m3 mu)) as n3. rewrite Rabs_Ropp in n1,n2,n3. pose proof (Rabs_pos (m1 mu)). pose proof (Rabs_pos (m2 mu)). pose proof (Rabs_pos (m3 mu)). apply Rabs_le; unfold cr,Bm; destruct p,q; lra. }
   assert (K: forall q u, Rabs u<=4*M^3*N -> Rabs (cr mu p q/2*u)<=4*(Bm mu*(M^3*N))). { intros q u Hu. rewrite Rabs_mult. replace (4*(Bm mu*(M^3*N))) with (Bm mu*(4*M^3*N)) by ring. apply Rmult_le_compat; auto using Rabs_pos. }
   pose proof (K A3 _ t3). pose proof (K A2 _ t2). pose proof (K A1 _ t1). pose proof (Rabs_triang (cr mu p A3/2*(a-a')+cr mu p A2/2*(b-b')) (cr mu p A1/2*(e-e'))). pose proof (Rabs_triang (cr mu p A3/2*(a-a')) (cr mu p A2/2*(b-b'))). lra. }
 assert (N6: 0<=M^4*N) by lra. assert (N7: M^4*N<=Bm mu*(M^4*N)). { rewrite <- (Rmult_1_l (M^4*N)) at 1. apply Rmult_le_compat_r; lra. } assert (N8: Bm mu*(M^3*N)<=Bm mu*(M^4*N)) by (apply Rmult_le_compat_l; lra).
 intros p c. destruct c; cbn [champ].
 - eapply Rle_trans; [apply D|]. lra. - eapply Rle_trans; [apply D|]. lra. - eapply Rle_trans; [apply S|]. lra. - eapply Rle_trans; [apply S|]. lra.
 - assert (R1: Rabs ((y p CX*y p CU+y p CY*y p CV)-(y' p CX*y' p CU+y' p CY*y' p CV))<=4*M*N). { pose proof (prod2 (y p CX) (y p CU) (y' p CX) (y' p CU) M N ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) M0 N0). pose proof (prod2 (y p CY) (y p CV) (y' p CY) (y' p CV) M N ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) M0 N0).
     replace ((y p CX*y p CU+y p CY*y p CV)-(y' p CX*y' p CU+y' p CY*y' p CV)) with ((y p CX*y p CU-y' p CX*y' p CU)+(y p CY*y p CV-y' p CY*y' p CV)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
   assert (R2: Rabs (y p CX*y p CU+y p CY*y p CV)<=2*M^2). { eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult. assert (Rabs (y p CX)*Rabs (y p CU)<=M*M) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs (y p CY)*Rabs (y p CV)<=M*M) by (apply Rmult_le_compat; auto using Rabs_pos). simpl. lra. }
   set (a := y p CX*y p CU+y p CY*y p CV) in *. set (a' := y' p CX*y' p CU+y' p CY*y' p CV) in *. replace (-(a*y p CG^3)--(a'*y' p CG^3)) with (-(a*(y p CG^3-y' p CG^3)+y' p CG^3*(a-a'))) by ring. rewrite Rabs_Ropp. eapply Rle_trans; [apply Rabs_triang|]. rewrite !(Rabs_mult _ (_-_)).
   assert (Rabs a*Rabs (y p CG^3-y' p CG^3)<=(2*M^2)*(3*M^2*N)) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs (y' p CG^3)*Rabs (a-a')<=M^3*(4*M*N)) by (apply Rmult_le_compat; auto using Rabs_pos).
   replace ((2*M^2)*(3*M^2*N)) with (6*(M^4*N)) in * by ring. replace (M^3*(4*M*N)) with (4*(M^4*N)) in * by ring. lra. Qed.
Lemma ds15 (h:R->etat) t (d:etat) : (forall p c, is_derive (fun t => h t p c) t (d p c)) -> is_derive (fun t => s15 (h t)) t (s15 d).
Proof. intro H. unfold s15. repeat apply (is_derive_plus (V:=R_NormedModule)); apply H. Qed.
Lemma mono_neg (h dh:R->R) a b : a<=b -> (forall t, a<=t<=b -> is_derive h t (dh t)) -> (forall t, a<=t<=b -> dh t<=0) -> h b<=h a.
Proof. intros ab D N. destruct (MVT_gen h a b dh) as [c [Hc E]]. - intros x Hx. apply D. unfold Rmin,Rmax in Hx. destruct (Rle_dec a b); lra. - intros x Hx. apply continuity_pt_filterlim. apply (ex_derive_continuous h). exists (dh x). apply D. unfold Rmin,Rmax in Hx. destruct (Rle_dec a b); lra.
 - rewrite Rmin_left,Rmax_right in Hc by lra. pose proof (N c Hc). assert (dh c*(b-a)<=0) by nra. lra. Qed.
Theorem unicite f g A B t0 : sol mu f A B -> sol mu g A B -> A<t0<B -> f t0 = g t0 -> forall t, A<t<B -> f t = g t.
Proof. intros Hf Hg H0 E0 t1 H1. set (a := Rmin t0 t1). set (b := Rmax t0 t1). assert (Hab: A<a /\ b<B /\ a<=b /\ a<=t0<=b /\ a<=t1<=b) by (unfold a,b,Rmin,Rmax; destruct (Rle_dec t0 t1); lra). destruct Hab as [Aa [Bb [ab [t0ab t1ab]]]].
 destruct (cont_sol f A B a b Hf Aa Bb ab) as [m1 [m1p B1]]. destruct (cont_sol g A B a b Hg Aa Bb ab) as [m2 [m2p B2]]. set (M := 1+m1+m2). assert (M1: 1<=M) by (unfold M; lra).
 set (di := fun t => (fun p c => f t p c-g t p c):etat). set (dd := fun t => (fun p c => 2*di t p c*(champ mu (f t) p c-champ mu (g t) p c)):etat). set (En := fun t => s15 (fun p c => di t p c^2)). set (K := 3000*(Bm mu*M^4)). pose proof (Bm1 mu) as Bm1'. assert (BM0: 0<=Bm mu*M^4) by (apply Rmult_le_pos; [lra|apply pow_le; lra]). assert (K0: 0<=K) by (unfold K; lra).
 assert (DE: forall t, a<=t<=b -> is_derive En t (s15 (dd t))). { intros t Ht. apply (ds15 (fun t p c => di t p c^2)). intros p c. assert (Q: is_derive (fun t => di t p c) t (champ mu (f t) p c-champ mu (g t) p c)). { apply (is_derive_minus (fun t => f t p c) (fun t => g t p c)). apply Hf; lra. apply Hg; lra. }
   evar_last. apply (is_derive_pow (fun t => di t p c) 2 t _ Q). unfold dd. simpl. ring. }
 assert (E1: forall t, 0<=En t) by (intro t; unfold En,s15; repeat apply Rplus_le_le_0_compat; apply pow2_ge_0).
 assert (BD: forall t, a<=t<=b -> Rabs (s15 (dd t))<=K*En t).
 { intros t Ht. set (N := s15 (fun p c => Rabs (di t p c))). assert (N0: 0<=N) by (unfold N,s15; repeat apply Rplus_le_le_0_compat; apply Rabs_pos). assert (NN: forall p c, Rabs (di t p c)<=N) by (intros p c; apply (s15_un (fun p c => Rabs (di t p c))); intros; apply Rabs_pos).
   assert (L: forall p c, Rabs (champ mu (f t) p c-champ mu (g t) p c)<=100*(Bm mu*(M^4*N))). { apply champ_lip; auto. intros p c. pose proof (B1 t p c Ht). unfold M; lra. intros p c. pose proof (B2 t p c Ht). unfold M; lra. }
   assert (T: forall a:etat, Rabs (s15 a)<=s15 (fun p c => Rabs (a p c))). { intro u. apply Rabs_le. split. replace (-s15 (fun p c => Rabs (u p c))) with (s15 (fun p c => -Rabs (u p c))) by (unfold s15; ring). apply s15_le. intros p c. pose proof (Rle_abs (-u p c)). rewrite Rabs_Ropp in H. lra. apply s15_le. intros; apply Rle_abs. }
   eapply Rle_trans; [apply T|]. eapply Rle_trans; [apply (s15_le _ (fun p c => Rabs (di t p c)*(200*(Bm mu*M^4)*N)))|].
   { intros p c. unfold dd. rewrite !Rabs_mult,(Rabs_right 2) by lra. replace (Rabs (di t p c)*(200*(Bm mu*M^4)*N)) with (2*Rabs (di t p c)*(100*(Bm mu*(M^4*N)))) by ring. apply Rmult_le_compat_l; auto. apply Rmult_le_pos. lra. apply Rabs_pos. }
   replace (s15 (fun p c => Rabs (di t p c)*(200*(Bm mu*M^4)*N))) with (200*(Bm mu*M^4)*N^2) by (unfold N,s15; ring). pose proof (cs15 (fun p c => Rabs (di t p c))) as C. fold N in C. assert (EQ: s15 (fun p c => (fun p c => Rabs (di t p c)) p c^2) = En t) by (unfold En,s15; cbv beta; rewrite !pow2_abs; reflexivity). change (N^2<=15*s15 (fun p c => Rabs (di t p c)^2)) in C. change (s15 (fun p c => Rabs (di t p c)^2) = En t) in EQ. rewrite EQ in C.
   unfold K. replace (3000*(Bm mu*M^4)*En t) with (200*(Bm mu*M^4)*(15*En t)) by ring. apply Rmult_le_compat_l; auto. lra. }
 assert (Z0: En t0 = 0) by (unfold En,di,s15; rewrite E0; ring).
 assert (EX: forall k t, is_derive (fun t => exp (k*(t-t0))) t (k*exp (k*(t-t0)))) by (intros; auto_derive; auto; unfold Rminus; ring).
 assert (PM: forall k t, a<=t<=b -> is_derive (fun t => En t*exp (k*(t-t0))) t ((s15 (dd t)+k*En t)*exp (k*(t-t0)))). { intros k t Ht. evar_last. apply (is_derive_mult En (fun t => exp (k*(t-t0))) t _ _ (DE t Ht) (EX k t)). intros; apply Rmult_comm. unfold plus,mult; simpl. ring. }
 assert (Z1: En t1<=0). { destruct (Rle_dec t0 t1) as [L|L].
   - pose proof (mono_neg (fun t => En t*exp (-K*(t-t0))) (fun t => (s15 (dd t)+-K*En t)*exp (-K*(t-t0))) t0 t1 L ltac:(intros t Ht; apply PM; lra)) as Q. cbv beta in Q. rewrite Z0,Rmult_0_l in Q. assert (P: En t1*exp (-K*(t1-t0))<=0). { apply Q. intros t Ht. pose proof (BD t ltac:(lra)) as b0. apply Rabs_le_between in b0. pose proof (exp_pos (-K*(t-t0))). nra. } pose proof (exp_pos (-K*(t1-t0))). nra.
   - pose proof (mono_neg (fun t => -(En t*exp (K*(t-t0)))) (fun t => -((s15 (dd t)+K*En t)*exp (K*(t-t0)))) t1 t0 ltac:(lra) ltac:(intros t Ht; apply (is_derive_opp (fun t => En t*exp (K*(t-t0)))); apply PM; lra)) as Q. cbv beta in Q. rewrite Z0,Rmult_0_l in Q. assert (P: -0<=-(En t1*exp (K*(t1-t0)))). { apply Q. intros t Ht. pose proof (BD t ltac:(lra)) as b0. apply Rabs_le_between in b0. pose proof (exp_pos (K*(t-t0))). nra. } pose proof (exp_pos (K*(t1-t0))). nra. }
 apply etat_ext. intros p c. assert (Q: di t1 p c^2<=0). { eapply Rle_trans; [apply (s15_un (fun p c => di t1 p c^2)); intros; apply pow2_ge_0|exact Z1]. } unfold di in Q. pose proof (pow2_ge_0 (f t1 p c-g t1 p c)). assert (W: f t1 p c-g t1 p c = 0) by nra. lra. Qed.
End M.
