(* (repris du resultat XI) Deux solutions qui partent de deux etats voisins restent voisines sur tout intervalle borne ou elles existent. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Unic6.
Open Scope R_scope.
Lemma cont_eps (h:R->R) x : continuous h x -> forall e, 0<e -> exists d, 0<d /\ forall y, Rabs (y-x)<d -> Rabs (h y-h x)<e.
Proof. intros H e He. apply continuity_pt_filterlim in H. destruct (H e He) as [d [d0 Hd]]. exists d. split; auto. intros y Hy. destruct (Req_dec y x) as [->|N]. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. exact He. apply (Hd y). split. split. exact I. auto. exact Hy. Qed.
Lemma eps_cont (h:R->R) x : (forall e, 0<e -> exists d, 0<d /\ forall y, Rabs (y-x)<d -> Rabs (h y-h x)<e) -> continuous h x.
Proof. intro H. apply continuity_pt_filterlim. intros e He. destruct (H e He) as [d [d0 Hd]]. exists d. split; auto. intros y [_ Hy]. apply Hd. exact Hy. Qed.
(* premier instant ou h atteint c *)
Lemma premier (h:R->R) a b c : a<=b -> (forall t, a<=t<=b -> continuous h t) -> h a<c -> c<h b -> exists t, a<=t<=b /\ h t = c /\ forall u, a<=u<=t -> h u<=c.
Proof. intros ab C Ha Hb. set (E := fun t => a<=t<=b /\ forall u, a<=u<=t -> h u<=c).
 assert (E0: E a). { split. lra. intros u Hu. replace u with a by lra. lra. }
 destruct (completeness E) as [m [Um Lm]]. { exists b. intros t [Ht _]. lra. } { exists a. exact E0. }
 assert (m1: a<=m) by (apply Um; exact E0). assert (m2: m<=b) by (apply Lm; intros t [Ht _]; lra).
 assert (B: forall u, a<=u -> u<m -> h u<=c). { intros u u1 u2. destruct (Rle_dec (h u) c) as [|N]; auto. exfalso. assert (m<=u). { apply Lm. intros t [t1 t2]. destruct (Rle_dec t u); auto. exfalso. apply N. apply t2. lra. } lra. }
 assert (Bm: h m<=c). { destruct (Rle_dec (h m) c) as [|N]; auto. exfalso. destruct (Req_dec m a) as [->|Na]. lra. destruct (cont_eps h m (C m (conj m1 m2)) (h m-c) ltac:(lra)) as [d [d0 Hd]].
   set (u := Rmax a (m-d/2)). assert (Hu: a<=u /\ u<m /\ m-d<u) by (unfold u,Rmax; destruct (Rle_dec a (m-d/2)); lra). pose proof (B u (proj1 Hu) (proj1 (proj2 Hu))). pose proof (Hd u ltac:(apply Rabs_def1; lra)) as q. apply Rabs_def2 in q. lra. }
 exists m. split. lra. split.
 - destruct (Rle_lt_dec c (h m)) as [|N]. lra. exfalso. assert (Nb: m<>b) by (intro e; subst m; lra). destruct (cont_eps h m (C m (conj m1 m2)) (c-h m) ltac:(lra)) as [d [d0 Hd]]. set (u := Rmin b (m+d/2)). assert (Hu: m<u /\ u<=b /\ u<m+d) by (unfold u,Rmin; destruct (Rle_dec b (m+d/2)); lra).
   assert (E u). { split. lra. intros x Hx. destruct (Rlt_le_dec x m). apply B; lra. pose proof (Hd x ltac:(apply Rabs_def1; lra)) as q. apply Rabs_def2 in q. lra. } pose proof (Um u H). lra.
 - intros u Hu. destruct (Req_dec u m) as [->|]; auto. apply B; lra. Qed.
Section G.
Variables (f g:R->etat)(A B A' B':R). Hypotheses (Hf:sol 1 f A B)(Hg:sol 1 g A' B').
Definition di t := (fun p c => f t p c-g t p c):etat.
Definition En t := s15 (fun p c => di t p c^2).
Definition dd t := (fun p c => 2*di t p c*(champ 1 (f t) p c-champ 1 (g t) p c)):etat.
Lemma En0 t : 0<=En t. Proof. unfold En,s15. repeat apply Rplus_le_le_0_compat; apply pow2_ge_0. Qed.
Lemma En_un t p c : di t p c^2<=En t. Proof. apply (s15_un (fun p c => di t p c^2)). intros; apply pow2_ge_0. Qed.
Lemma En_d t : A<t<B -> A'<t<B' -> is_derive En t (s15 (dd t)).
Proof. intros H H'. apply (ds15 (fun t p c => di t p c^2)). intros p c. assert (Q: is_derive (fun t => di t p c) t (champ 1 (f t) p c-champ 1 (g t) p c)). { apply (is_derive_minus (fun t => f t p c) (fun t => g t p c)). apply Hf; lra. apply Hg; lra. }
 evar_last. apply (is_derive_pow (fun t => di t p c) 2 t _ Q). unfold dd. change (INR 2) with (1+1). change (Init.Nat.pred 2) with 1%nat. set (X := champ 1 (f t) p c-champ 1 (g t) p c). rewrite pow_1. ring. Qed.
Lemma En_c t : A<t<B -> A'<t<B' -> continuous En t. Proof. intros H H'. apply (ex_derive_continuous En). eexists. now apply En_d. Qed.
Variables (a b M:R). Hypotheses (Aa:A<a)(Aa':A'<a)(bB:b<B)(bB':b<B')(ab:a<=b)(M1:1<=M)(B1:forall t p c, a<=t<=b -> Rabs (f t p c)<=M)(B2:forall t p c, a<=t<=b -> Rabs (g t p c)<=M).
Notation K := (3000*M^4).
Lemma K0 : 0<=K. Proof. apply Rmult_le_pos; [lra|apply pow_le; lra]. Qed.
Lemma dBD t : a<=t<=b -> Rabs (s15 (dd t))<=K*En t.
Proof. intro Ht. set (N := s15 (fun p c => Rabs (di t p c))). assert (N0: 0<=N) by (unfold N,s15; repeat apply Rplus_le_le_0_compat; apply Rabs_pos). assert (NN: forall p c, Rabs (di t p c)<=N) by (intros p c; apply (s15_un (fun p c => Rabs (di t p c))); intros; apply Rabs_pos).
 assert (L: forall p c, Rabs (champ 1 (f t) p c-champ 1 (g t) p c)<=100*M^4*N). { apply champ_lip; auto. }
 assert (T: forall a:etat, Rabs (s15 a)<=s15 (fun p c => Rabs (a p c))). { intro u. apply Rabs_le. split. replace (-s15 (fun p c => Rabs (u p c))) with (s15 (fun p c => -Rabs (u p c))) by (unfold s15; ring). apply s15_le. intros p c. pose proof (Rle_abs (-u p c)). rewrite Rabs_Ropp in H. lra. apply s15_le. intros; apply Rle_abs. }
 eapply Rle_trans; [apply T|]. eapply Rle_trans; [apply (s15_le _ (fun p c => Rabs (di t p c)*(200*M^4*N)))|].
 { intros p c. unfold dd. rewrite !Rabs_mult,(Rabs_right 2) by lra. replace (Rabs (di t p c)*(200*M^4*N)) with (2*Rabs (di t p c)*(100*M^4*N)) by ring. apply Rmult_le_compat_l; auto. apply Rmult_le_pos. lra. apply Rabs_pos. }
 replace (s15 (fun p c => Rabs (di t p c)*(200*M^4*N))) with (200*M^4*N^2) by (unfold N,s15; ring). pose proof (cs15 (fun p c => Rabs (di t p c))) as C. fold N in C. assert (EQ: s15 (fun p c => Rabs (di t p c)^2) = En t) by (unfold En,s15; cbv beta; rewrite !pow2_abs; reflexivity). change (N^2<=15*s15 (fun p c => Rabs (di t p c)^2)) in C. rewrite EQ in C.
 replace (3000*M^4*En t) with (200*M^4*(15*En t)) by ring. apply Rmult_le_compat_l; auto. apply Rmult_le_pos; [lra|apply pow_le; lra]. Qed.
Lemma gron : En b<=En a*exp (K*(b-a)).
Proof. assert (EX0: forall k t, is_derive (fun t => exp (k*(t-a))) t (k*exp (k*(t-a)))) by (intros; auto_derive; auto; unfold Rminus; ring). pose proof (EX0 (-K)) as EX. clear EX0.
 pose proof (mono_neg (fun t => En t*exp (-K*(t-a))) (fun t => (s15 (dd t)+-K*En t)*exp (-K*(t-a))) a b ab) as Q. cbv beta in Q.
 assert (P: En b*exp (-K*(b-a))<=En a*exp (-K*(a-a))). { apply Q. - intros t Ht. evar_last. apply (is_derive_mult En (fun t => exp (-K*(t-a))) t _ _ (En_d t ltac:(lra) ltac:(lra)) (EX t)). intros; apply Rmult_comm. unfold plus,mult; simpl. ring.
   - intros t Ht. pose proof (dBD t Ht) as b0. apply Rabs_le_between in b0. pose proof (exp_pos (-K*(t-a))). nra. }
 replace (-K*(a-a)) with 0 in P by ring. rewrite exp_0,Rmult_1_r in P. replace (-K*(b-a)) with (-(K*(b-a))) in P by ring. rewrite exp_Ropp in P. pose proof (exp_pos (K*(b-a))) as e0. apply (Rmult_le_compat_r (exp (K*(b-a)))) in P; [|lra]. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in P by lra. exact P. Qed.
End G.
Lemma carre_lt x e : 0<e -> x^2<e^2 -> Rabs x<e. Proof. intros e0 H. apply Rabs_def1; nra. Qed.
Theorem proche f A B T : sol 1 f A B -> A<0 -> 0<=T -> T<B -> forall eps, 0<eps -> exists de, 0<de /\ forall g A' B' S0, sol 1 g A' B' -> A'<0 -> 0<=S0<=T -> S0<B' -> (forall p c, Rabs (g 0 p c-f 0 p c)<de) -> forall t p c, 0<=t<=S0 -> Rabs (g t p c-f t p c)<eps.
Proof. intros Hf A0 T0 TB eps He. destruct (cont_sol f A B 0 T Hf A0 TB T0) as [m [m0 Bf]]. set (M := m+1). assert (M1: 1<=M) by (unfold M; lra).
 set (K := 3000*M^4). assert (K0': 0<=K) by (apply (K0 M M1)). set (et := Rmin eps 1/2). assert (Het: 0<et /\ et<eps /\ et<1) by (unfold et,Rmin; destruct (Rle_dec eps 1); lra). set (ex := exp (K*T)). assert (e1: 1<=ex). { unfold ex. rewrite <- exp_0. destruct (Req_dec (K*T) 0) as [->|N]. lra. left. apply exp_increasing. assert (0<=K*T) by now apply Rmult_le_pos. lra. }
 set (de := et/(16*ex)). assert (d0: 0<de) by (unfold de; apply Rdiv_lt_0_compat; lra). exists de. split; auto. intros g A' B' S0 Hg A1 HS0 TB' D0.
 assert (Z: En f g 0*ex<et^2). { assert (D1: En f g 0<=15*de^2). { unfold En. apply Rle_trans with (s15 (fun _ _ => de^2)). apply s15_le. intros p c. unfold di. pose proof (D0 p c) as q. apply Rabs_def2 in q. nra. unfold s15. lra. }
   apply Rle_lt_trans with (15*de^2*ex). apply Rmult_le_compat_r; lra. unfold de. replace (15*(et/(16*ex))^2*ex) with (et^2*(15/(256*ex))) by (field; lra). rewrite <- (Rmult_1_r (et^2)) at 2. apply Rmult_lt_compat_l. apply pow_lt; lra. apply Rmult_lt_reg_r with (256*ex). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 assert (Z0: En f g 0<et^2) by (pose proof (En0 f g 0); nra).
 (* tant que l'ecart est petit les deux solutions sont bornees par M *)
 assert (S: forall b, 0<=b<=S0 -> (forall u, 0<=u<=b -> En f g u<=et^2) -> En f g b<et^2).
 { intros b Hb H. eapply Rle_lt_trans; [|exact Z]. eapply Rle_trans. apply (gron f g A B A' B' Hf Hg 0 b M); try lra.
   - intros t p c Ht. eapply Rle_trans. apply Bf. lra. unfold M. lra.
   - intros t p c Ht. pose proof (H t Ht) as q. pose proof (En_un f g t p c) as r. unfold di in r. assert (Rabs (f t p c-g t p c)<=1) by (apply Rabs_le; split; nra). pose proof (Bf t p c ltac:(lra)). unfold M. replace (g t p c) with (f t p c-(f t p c-g t p c)) by ring. eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. lra.
   - apply Rmult_le_compat_l. apply En0. unfold ex. fold K. replace (K*(b-0)) with (K*b) by ring. destruct (Req_dec b T) as [->|N]. lra. destruct (Req_dec K 0) as [->|NK]. rewrite !Rmult_0_l. lra. left. apply exp_increasing. apply Rmult_lt_compat_l; lra. }
 assert (F: forall t, 0<=t<=S0 -> En f g t<=et^2).
 { intros t Ht. destruct (Rle_dec (En f g t) (et^2)) as [|N]; auto. exfalso. destruct (premier (En f g) 0 t (et^2)) as [m1 [h1 [h2 h3]]]; try lra. intros u Hu. apply (En_c f g A B A' B' Hf Hg); lra. pose proof (S m1 ltac:(lra) h3). lra. }
 intros t p c Ht. rewrite Rabs_minus_sym. apply carre_lt; auto. eapply Rle_lt_trans. apply (En_un f g t p c). eapply Rle_lt_trans. apply F; auto. nra. Qed.
