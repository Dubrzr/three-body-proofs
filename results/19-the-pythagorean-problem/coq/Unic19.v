(* Un seul mouvement part du triangle de Burrau : des trois corps aux coordonnees relatives. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Local Outils Fuite Fuite2 Fuite3 Newton19. Import ListNotations. Open Scope R_scope.
Definition rl (m:St.motion) (t:R) : vec := fun i => match i with
 | 0%nat => St.x m St.Three t-St.x m St.Five t | 1%nat => St.y m St.Three t-St.y m St.Five t | 2%nat => St.x m St.Four t-St.x m St.Three t | 3%nat => St.y m St.Four t-St.y m St.Three t
 | 4%nat => St.vx m St.Three t-St.vx m St.Five t | 5%nat => St.vy m St.Three t-St.vy m St.Five t | 6%nat => St.vx m St.Four t-St.vx m St.Three t | 7%nat => St.vy m St.Four t-St.vy m St.Three t
 | 8%nat => /St.dist m St.Five St.Three t | 9%nat => /St.dist m St.Three St.Four t | 10%nat => /St.dist m St.Five St.Four t | _ => 0 end.
Lemma dinv (X Y U V:R->R) t : is_derive X t (U t) -> is_derive Y t (V t) -> 0<X t*X t+Y t*Y t -> let g := /sqrt (X t^2+Y t^2) in bonp g (X t*X t+Y t*Y t) /\ is_derive (fun t => /sqrt (X t^2+Y t^2)) t (-((X t*U t+Y t*V t)*(g*(g*g)))).
Proof. intros dX dY P g. assert (E: X t^2+Y t^2 = X t*X t+Y t*Y t) by ring. assert (P': 0<X t^2+Y t^2) by lra. pose proof (sqrt_lt_R0 _ P') as S. pose proof (sqrt_sqrt _ (Rlt_le _ _ P')) as SS. split.
 - split. now apply Rinv_0_lt_compat. unfold g. set (r := sqrt (X t^2+Y t^2)) in *. replace (X t*X t+Y t*Y t) with (r*r) by lra. field. lra.
 - assert (dU: is_derive (fun t => X t^2+Y t^2) t (2*(X t*U t+Y t*V t))). { apply (is_derive_ext (fun t => X t*X t+Y t*Y t)). intro; match goal with |- @eq _ ?a ?b => change (@eq R a b) end; ring. eapply dval; [apply (dadd (fun t => X t*X t) (fun t => Y t*Y t)); apply dmul; eassumption|ring]. }
   eapply dval; [apply (is_derive_inv (fun t => sqrt (X t^2+Y t^2)) t _ (is_derive_sqrt (fun t => X t^2+Y t^2) t _ dU P') (Rgt_not_eq _ _ S))|]. unfold g. field. lra. Qed.
Lemma dist_sym m a b t : St.dist m a b t = St.dist m b a t. Proof. unfold St.dist. f_equal. ring. Qed.
Lemma dist0 m a b t : St.dist m a b t<>0 -> 0<(St.x m b t-St.x m a t)*(St.x m b t-St.x m a t)+(St.y m b t-St.y m a t)*(St.y m b t-St.y m a t).
Proof. intro N. apply Rnot_le_lt. intro L. apply N. unfold St.dist. rewrite <- sqrt_0. f_equal. set (a_ := St.x m b t-St.x m a t) in *. set (b_ := St.y m b t-St.y m a t) in *. nra. Qed.
Section U.
Variables (m:St.motion)(t:R). Hypothesis N : St.newton m t.
Lemma dpaire a b : a<>b -> bonp (/St.dist m a b t) ((St.x m b t-St.x m a t)*(St.x m b t-St.x m a t)+(St.y m b t-St.y m a t)*(St.y m b t-St.y m a t)) /\
 is_derive (fun t => /St.dist m a b t) t (-(((St.x m b t-St.x m a t)*(St.vx m b t-St.vx m a t)+(St.y m b t-St.y m a t)*(St.vy m b t-St.vy m a t))*(/St.dist m a b t*(/St.dist m a b t*/St.dist m a b t)))).
Proof. intro ab. destruct N as [N1 N2]. pose proof (dist0 m a b t (N1 a b ab)) as P. destruct (N2 a) as [xa [ya _]]. destruct (N2 b) as [xb [yb _]].
 exact (dinv (fun t => St.x m b t-St.x m a t) (fun t => St.y m b t-St.y m a t) (fun t => St.vx m b t-St.vx m a t) (fun t => St.vy m b t-St.vy m a t) t (dsub _ _ _ _ _ xb xa) (dsub _ _ _ _ _ yb ya) P). Qed.
Lemma rl_bon : bonG (rl m t).
Proof. destruct (dpaire St.Five St.Three ltac:(congruence)) as [b3 _]. destruct (dpaire St.Three St.Four ltac:(congruence)) as [b2 _]. destruct (dpaire St.Five St.Four ltac:(congruence)) as [b1 _]. unfold bonG,r3,r2,r1,X1,Y1. cbn [rl]. repeat split; try apply b3; try apply b2; try apply b1.
 replace (St.x m St.Three t-St.x m St.Five t+(St.x m St.Four t-St.x m St.Three t)) with (St.x m St.Four t-St.x m St.Five t) by ring. replace (St.y m St.Three t-St.y m St.Five t+(St.y m St.Four t-St.y m St.Three t)) with (St.y m St.Four t-St.y m St.Five t) by ring. apply b1. Qed.
Lemma cub d : d<>0 -> forall z, z/d^3 = z*(/d*(/d*/d)). Proof. intros. field. auto. Qed.
Lemma rl_d i : (i<11)%nat -> is_derive (fun t => rl m t i) t (F (rl m t) i).
Proof. intro Hi. destruct (dpaire St.Five St.Three ltac:(congruence)) as [_ d3]. destruct (dpaire St.Three St.Four ltac:(congruence)) as [_ d2]. destruct (dpaire St.Five St.Four ltac:(congruence)) as [_ d1].
 destruct N as [N1 N2]. pose proof (N1 St.Five St.Three ltac:(congruence)) as n3. pose proof (N1 St.Three St.Four ltac:(congruence)) as n2. pose proof (N1 St.Five St.Four ltac:(congruence)) as n1.
 destruct (N2 St.Three) as [x3 [y3 [u3 v3]]]. destruct (N2 St.Four) as [x4 [y4 [u4 v4]]]. destruct (N2 St.Five) as [x5 [y5 [u5 v5]]]. unfold St.force,St.pull in u3,v3,u4,v4,u5,v5. rewrite (dist_sym m St.Three St.Five) in u3,v3. rewrite (dist_sym m St.Four St.Three),(dist_sym m St.Four St.Five) in u4,v4.
 rewrite !cub in u3,v3,u4,v4,u5,v5 by assumption. cbn [St.mass] in *.
 cas i 11%nat; try lia; cbn [rl F].
 - exact (dsub _ _ _ _ _ x3 x5). - exact (dsub _ _ _ _ _ y3 y5). - exact (dsub _ _ _ _ _ x4 x3). - exact (dsub _ _ _ _ _ y4 y3).
 - eapply dval; [exact (dsub _ _ _ _ _ u3 u5)|]. unfold Fa_,Fb_,facR,G3,G2,G1,q3,q2,q1,X1,Y1; cbn [rl]. ring.
 - eapply dval; [exact (dsub _ _ _ _ _ v3 v5)|]. unfold Fa_,Fb_,facR,G3,G2,G1,q3,q2,q1,X1,Y1; cbn [rl]. ring.
 - eapply dval; [exact (dsub _ _ _ _ _ u4 u3)|]. unfold Fa_,Fb_,facR,G3,G2,G1,q3,q2,q1,X1,Y1; cbn [rl]. ring.
 - eapply dval; [exact (dsub _ _ _ _ _ v4 v3)|]. unfold Fa_,Fb_,facR,G3,G2,G1,q3,q2,q1,X1,Y1; cbn [rl]. ring.
 - eapply dval; [exact d3|]. unfold facR,s3,G3,q3; cbn [rl]. ring.
 - eapply dval; [exact d2|]. unfold facR,s2,G2,q2; cbn [rl]. ring.
 - eapply dval; [exact d1|]. unfold facR,s1,G1,q1,X1,Y1,U1,V1; cbn [rl]. ring. Qed.
(* le centre de masse avance en ligne droite, a vitesse constante *)
Definition cdm (c:St.body->R->R) (t:R) := 3*c St.Three t+4*c St.Four t+5*c St.Five t.
Lemma d_cdm : is_derive (cdm (St.x m)) t (cdm (St.vx m) t) /\ is_derive (cdm (St.y m)) t (cdm (St.vy m) t) /\ is_derive (cdm (St.vx m)) t 0 /\ is_derive (cdm (St.vy m)) t 0.
Proof. destruct N as [N1 N2]. pose proof (N1 St.Five St.Three ltac:(congruence)) as n3. pose proof (N1 St.Three St.Four ltac:(congruence)) as n2. pose proof (N1 St.Five St.Four ltac:(congruence)) as n1.
 destruct (N2 St.Three) as [x3 [y3 [u3 v3]]]. destruct (N2 St.Four) as [x4 [y4 [u4 v4]]]. destruct (N2 St.Five) as [x5 [y5 [u5 v5]]]. unfold St.force,St.pull in u3,v3,u4,v4,u5,v5. rewrite (dist_sym m St.Three St.Five) in u3,v3. rewrite (dist_sym m St.Four St.Three),(dist_sym m St.Four St.Five) in u4,v4.
 rewrite !cub in u3,v3,u4,v4,u5,v5 by assumption. cbn [St.mass] in *.
 assert (K: forall (a b c:R->R) a' b' c', is_derive a t a' -> is_derive b t b' -> is_derive c t c' -> is_derive (fun t => 3*a t+4*b t+5*c t) t (3*a'+4*b'+5*c')) by (intros; apply (dadd (fun t => 3*a t+4*b t) (fun t => 5*c t)); [apply (dadd (fun t => 3*a t) (fun t => 4*b t))|]; now apply dsca).
 unfold cdm. split; [|split; [|split]]. - apply K; assumption. - apply K; assumption. - eapply dval; [apply K; [exact u3|exact u4|exact u5]|]. ring. - eapply dval; [apply K; [exact v3|exact v4|exact v5]|]. ring. Qed.
End U.
Lemma constante (h:R->R) T : (forall t, 0<=t<T -> is_derive h t 0) -> forall t, 0<=t<T -> h t = h 0.
Proof. intros D t Ht. apply Rle_antisym.
 - assert (Q: -h 0<=-h t). { apply (croit (fun t => -h t) (fun _ => -0) 0 t); try lra. intros u Hu. apply dopp. apply D. lra. intros; lra. } lra.
 - apply (croit h (fun _ => 0) 0 t); try lra. intros u Hu. apply D. lra. intros; lra. Qed.
Definition dep : vec := fun i => match i with 1%nat => 4 | 2%nat => -3 | 3%nat => -4 | _ => 0 end.
Lemma net_dep : net dep. Proof. unfold net,r3,r2,r1,X1,Y1,dep. lra. Qed.
Lemma sq a b : 0<=b -> a = b*b -> sqrt a = b. Proof. intros H ->. now apply sqrt_square. Qed.
Lemma full_dep i : full dep i = match i with 1%nat => 4 | 2%nat => -3 | 3%nat => -4 | 8%nat => 1/4 | 9%nat => 1/5 | 10%nat => 1/3 | _ => 0 end.
Proof. cas i 11%nat; try reflexivity; cbn [full]; unfold r3,r2,r1,X1,Y1; cbn [dep]. rewrite (sq _ 4) by lra. lra. rewrite (sq _ 5) by lra. lra. rewrite (sq _ 3) by lra. lra. Qed.
Lemma rl_dep m : St.burrau m -> eq11 (rl m 0) (full dep).
Proof. intros [V [[a1 a2] [[b1 b2] [c1 c2]]]] i Hi. rewrite full_dep. pose proof (V St.Three) as [u3 v3]. pose proof (V St.Four) as [u4 v4]. pose proof (V St.Five) as [u5 v5].
 assert (S: forall X Y r, 0<r -> X^2+Y^2 = r*r -> /sqrt (X^2+Y^2) = /r) by (intros X Y r r0 E; rewrite E,sqrt_square; lra).
 cas i 11%nat; try lia; cbn [rl]; rewrite ?a1,?a2,?b1,?b2,?c1,?c2,?u3,?v3,?u4,?v4,?u5,?v5; try ring; unfold St.dist; rewrite ?a1,?a2,?b1,?b2,?c1,?c2; [rewrite (S _ _ 4)|rewrite (S _ _ 5)|rewrite (S _ _ 3)]; lra. Qed.
(* deux mouvements qui partent du triangle de Burrau sont les memes, aussi longtemps que le second existe *)
Theorem unique_ (Q:R->vec) (m:St.motion) T : (forall A, solB Q (-A) A) -> eq11 (Q 0) (full dep) -> St.burrau m -> (forall t, 0<=t<T -> St.newton m t) -> forall t, 0<=t<T -> St.same_state m (mv Q) t.
Proof. intros SQ Q0 Bu N t Ht. assert (T0: 0<T) by lra. pose proof (rl_dep m Bu) as R0_. assert (Rp: repos (rl m 0)) by (unfold repos; rewrite !R0_ by lia; rewrite !full_dep; auto).
 pose proof (miroir (rl m) T T0 Rp (fun s Hs i Hi => rl_d m s (N s Hs) i Hi)) as SZ. set (Z := fun t => if Rle_dec t 0 then trv (rl m (-t)) else rl m t) in *.
 assert (E: eq11 (rl m t) (Q t)). { intros i Hi. assert (K: Z t i = Q t i). { apply (uniB Z Q (-T) T 0); auto; try lra. intros k Hk. unfold Z. destruct (Rle_dec 0 0) as [_|n]; [|lra]. rewrite Ropp_0,(trv_repos _ Rp k Hk),R0_,Q0 by auto. reflexivity. }
   rewrite <- K. unfold Z. destruct (Rle_dec t 0) as [l|l]; auto. replace t with 0 by lra. rewrite Ropp_0. symmetry. now apply trv_repos. }
 destruct Bu as [V [[a1 a2] [[b1 b2] [c1 c2]]]]. pose proof (V St.Three) as [u3 v3]. pose proof (V St.Four) as [u4 v4]. pose proof (V St.Five) as [u5 v5].
 assert (PX: forall s, 0<=s<T -> cdm (St.vx m) s = 0) by (intros s Hs; rewrite (constante (cdm (St.vx m)) T (fun s Hs => proj1 (proj2 (proj2 (d_cdm m s (N s Hs))))) s Hs); unfold cdm; rewrite u3,u4,u5; ring).
 assert (PY: forall s, 0<=s<T -> cdm (St.vy m) s = 0) by (intros s Hs; rewrite (constante (cdm (St.vy m)) T (fun s Hs => proj2 (proj2 (proj2 (d_cdm m s (N s Hs))))) s Hs); unfold cdm; rewrite v3,v4,v5; ring).
 assert (CX: cdm (St.x m) t = 0). { rewrite (constante (cdm (St.x m)) T); auto. unfold cdm. rewrite a1,b1,c1. ring. intros s Hs. rewrite <- (PX s Hs). apply (d_cdm m s (N s Hs)). }
 assert (CY: cdm (St.y m) t = 0). { rewrite (constante (cdm (St.y m)) T); auto. unfold cdm. rewrite a2,b2,c2. ring. intros s Hs. rewrite <- (PY s Hs). apply (d_cdm m s (N s Hs)). }
 pose proof (PX t Ht) as CU. pose proof (PY t Ht) as CV. unfold cdm in CX,CY,CU,CV.
 pose proof (E 0%nat ltac:(lia)) as e0. pose proof (E 1%nat ltac:(lia)) as e1. pose proof (E 2%nat ltac:(lia)) as e2. pose proof (E 3%nat ltac:(lia)) as e3. pose proof (E 4%nat ltac:(lia)) as e4. pose proof (E 5%nat ltac:(lia)) as e5. pose proof (E 6%nat ltac:(lia)) as e6. pose proof (E 7%nat ltac:(lia)) as e7. cbn [rl] in e0,e1,e2,e3,e4,e5,e6,e7.
 intros [| |]; cbn [St.x St.y St.vx St.vy mv co]; unfold li; rewrite <- ?e0,<- ?e1,<- ?e2,<- ?e3,<- ?e4,<- ?e5,<- ?e6,<- ?e7; repeat split; lra. Qed.
