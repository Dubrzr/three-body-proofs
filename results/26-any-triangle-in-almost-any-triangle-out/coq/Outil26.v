(* Petits outils d'analyse : accroissements, convexite, norme dans le plan, et un raisonnement par « tant que ». *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
Ltac dv := match goal with |- is_derive _ _ ?l => eapply (eq_rect _ (fun v => is_derive _ _ v)); [auto_derive; [repeat split; auto|reflexivity]|] end.
Ltac eqR := match goal with |- @eq _ ?a ?b => change (@eq R a b) end.
Lemma cont_d (f:R->R) t l : is_derive f t l -> continuous f t. Proof. intro D. apply (ex_derive_continuous (V:=R_NormedModule)). now exists l. Qed.
Lemma dcst (c:R) t : is_derive (fun _:R => c) t 0. Proof. auto_derive; auto. Qed.
Lemma dpc (f:R->R) c t l : is_derive f t l -> is_derive (fun t => f t+c) t l. Proof. intro D. replace l with (l+0) by ring. apply (is_derive_plus f (fun _ => c)). exact D. apply dcst. Qed.
Lemma tac (f f':R->R) a b : a<=b -> (forall t, a<=t<=b -> is_derive f t (f' t)) -> exists c, a<=c<=b /\ f b-f a = f' c*(b-a).
Proof. intros H D. destruct (MVT_gen f a b f') as [c [C1 C2]]. - rewrite Rmin_left,Rmax_right by lra. intros x Hx. apply D. lra. - rewrite Rmin_left,Rmax_right by lra. intros x Hx. apply continuity_pt_filterlim. apply (cont_d f x (f' x)). now apply D. - rewrite Rmin_left,Rmax_right in C1 by lra. exists c. auto. Qed.
Lemma acc (f f':R->R) a b k : a<=b -> (forall t, a<=t<=b -> is_derive f t (f' t)) -> (forall t, a<=t<=b -> f' t<=k) -> f b-f a<=k*(b-a).
Proof. intros H D K. destruct (tac f f' a b H D) as [c [C1 ->]]. apply Rmult_le_compat_r. lra. auto. Qed.
Lemma accb (f f':R->R) a b k : a<=b -> (forall t, a<=t<=b -> is_derive f t (f' t)) -> (forall t, a<=t<=b -> k<=f' t) -> k*(b-a)<=f b-f a.
Proof. intros H D K. destruct (tac f f' a b H D) as [c [C1 ->]]. apply Rmult_le_compat_r. lra. auto. Qed.
Lemma acca (f f':R->R) a b k : a<=b -> (forall t, a<=t<=b -> is_derive f t (f' t)) -> (forall t, a<=t<=b -> Rabs (f' t)<=k) -> Rabs (f b-f a)<=k*(b-a).
Proof. intros H D K. destruct (tac f f' a b H D) as [c [C1 ->]]. rewrite Rabs_mult,(Rabs_right (b-a)) by lra. apply Rmult_le_compat_r. lra. auto. Qed.
(* |f'| <= g' entraine |f(b)-f(a)| <= g(b)-g(a) *)
Lemma accg (f f' g g':R->R) a b : a<=b -> (forall t, a<=t<=b -> is_derive f t (f' t)) -> (forall t, a<=t<=b -> is_derive g t (g' t)) -> (forall t, a<=t<=b -> Rabs (f' t)<=g' t) -> Rabs (f b-f a)<=g b-g a.
Proof. intros H D E K. apply Rabs_le_between. split.
 - assert (Q: 0*(b-a)<=(f b+g b)-(f a+g a)); [|lra]. apply (accb (fun t => f t+g t) (fun t => f' t+g' t)); auto. intros t Ht. apply (is_derive_plus f g); auto. intros t Ht. specialize (K t Ht). apply Rabs_le_between in K. lra.
 - assert (Q: (f b-g b)-(f a-g a)<=0*(b-a)); [|lra]. apply (acc (fun t => f t-g t) (fun t => f' t-g' t)); auto. intros t Ht. apply (is_derive_minus f g); auto. intros t Ht. specialize (K t Ht). apply Rabs_le_between in K. lra. Qed.
Lemma convexe (f f' f2:R->R) a b k : a<=b -> (forall t, a<=t<=b -> is_derive f t (f' t)) -> (forall t, a<=t<=b -> is_derive f' t (f2 t)) -> (forall t, a<=t<=b -> k<=f2 t) -> f' a+k*(b-a)<=f' b /\ f a+f' a*(b-a)+k*(b-a)^2/2<=f b.
Proof. intros H D E K. assert (A: forall c, a<=c<=b -> f' a+k*(c-a)<=f' c). { intros c Hc. assert (k*(c-a)<=f' c-f' a); [|lra]. apply (accb f' f2); auto. lra. intros; apply E; lra. intros; apply K; lra. } split. apply A. lra.
 assert (Q: 0*(b-a)<=(f b-f' a*(b-a)-k*(b-a)^2/2)-(f a-f' a*(a-a)-k*(a-a)^2/2)). { apply (accb (fun t => f t-f' a*(t-a)-k*(t-a)^2/2) (fun t => f' t-f' a-k*(t-a))); auto. - intros t Ht. apply (is_derive_minus (fun t => f t-f' a*(t-a)) (fun t => k*(t-a)^2/2) t (f' t-f' a) (k*(t-a))). apply (is_derive_minus f (fun t => f' a*(t-a)) t (f' t) (f' a)). now apply D. auto_derive; auto; ring. auto_derive; auto; field. - intros t Ht. specialize (A t Ht). lra. } replace (a-a) with 0 in Q by ring. lra. Qed.
(* la norme *)
Definition nr x y := sqrt (x^2+y^2).
Lemma nr0 x y : 0<=nr x y. Proof. apply sqrt_pos. Qed.
Lemma nr2 x y : nr x y*nr x y = x^2+y^2. Proof. apply sqrt_sqrt. nra. Qed.
Lemma nr_bas x y c : 0<=c -> c^2<=x^2+y^2 -> c<=nr x y. Proof. intros H K. unfold nr. rewrite <- (sqrt_pow2 c H). now apply sqrt_le_1_alt. Qed.
Lemma nr_haut x y c : 0<=c -> x^2+y^2<=c^2 -> nr x y<=c. Proof. intros H K. unfold nr. rewrite <- (sqrt_pow2 c H). now apply sqrt_le_1_alt. Qed.
Lemma nr_x x y : Rabs x<=nr x y. Proof. apply nr_bas. apply Rabs_pos. rewrite pow2_abs. nra. Qed.
Lemma nr_y x y : Rabs y<=nr x y. Proof. apply nr_bas. apply Rabs_pos. rewrite pow2_abs. nra. Qed.
Lemma nr_s x y : nr x y<=Rabs x+Rabs y. Proof. apply nr_haut. pose proof (Rabs_pos x). pose proof (Rabs_pos y). lra. rewrite <- (pow2_abs x),<- (pow2_abs y). pose proof (Rabs_pos x). pose proof (Rabs_pos y). nra. Qed.
Lemma nr_p x y : 0<x^2+y^2 -> 0<nr x y. Proof. apply sqrt_lt_R0. Qed.
Lemma car_le a b : 0<=b -> a*a<=b*b -> Rabs a<=b. Proof. intros H K. apply Rabs_le_between. nra. Qed.
Lemma nr_cs x y u v : Rabs (x*u+y*v)<=nr x y*nr u v.
Proof. apply car_le. apply Rmult_le_pos; apply nr0. replace (nr x y*nr u v*(nr x y*nr u v)) with ((nr x y*nr x y)*(nr u v*nr u v)) by ring. rewrite !nr2. pose proof (pow2_ge_0 (x*v-y*u)). nra. Qed.
Lemma nr_cr x y u v : Rabs (x*v-y*u)<=nr x y*nr u v.
Proof. apply car_le. apply Rmult_le_pos; apply nr0. replace (nr x y*nr u v*(nr x y*nr u v)) with ((nr x y*nr x y)*(nr u v*nr u v)) by ring. rewrite !nr2. pose proof (pow2_ge_0 (x*u+y*v)). nra. Qed.
Lemma nr_t x y u v : nr (x+u) (y+v)<=nr x y+nr u v.
Proof. pose proof (nr0 x y). pose proof (nr0 u v). apply nr_haut. lra. pose proof (nr_cs x y u v) as C. apply Rabs_le_between in C. pose proof (nr2 x y). pose proof (nr2 u v). nra. Qed.
Lemma nr_opp x y : nr (-x) (-y) = nr x y. Proof. unfold nr. f_equal. ring. Qed.
Lemma nr_ec x y u v : Rabs (nr x y-nr u v)<=nr (x-u) (y-v).
Proof. pose proof (nr_t (x-u) (y-v) u v) as A. replace (x-u+u) with x in A by ring. replace (y-v+v) with y in A by ring. pose proof (nr_t (-(x-u)) (-(y-v)) x y) as B. replace (-(x-u)+x) with u in B by ring. replace (-(y-v)+y) with v in B by ring. rewrite nr_opp in B. apply Rabs_le_between. lra. Qed.
Lemma dnr (x y:R->R) (t x' y':R) : is_derive x t x' -> is_derive y t y' -> 0<nr (x t) (y t) -> is_derive (fun t => nr (x t) (y t)) t ((x t*x'+y t*y')/nr (x t) (y t)).
Proof. intros Dx Dy H. pose proof (nr2 (x t) (y t)) as N. assert (P: 0<x t^2+y t^2) by nra. assert (D: is_derive (fun t => x t^2+y t^2) t (2*(x t*x'+y t*y'))).
 { apply (is_derive_ext (fun t => x t*x t+y t*y t)). intro s. simpl. ring. assert (D1: is_derive (fun t => x t*x t) t (x'*x t+x t*x')) by (apply (is_derive_mult x x t x' x' Dx Dx); intros; apply Rmult_comm). assert (D2: is_derive (fun t => y t*y t) t (y'*y t+y t*y')) by (apply (is_derive_mult y y t y' y' Dy Dy); intros; apply Rmult_comm). replace (2*(x t*x'+y t*y')) with ((x'*x t+x t*x')+(y'*y t+y t*y')) by ring. exact (is_derive_plus _ _ t _ _ D1 D2). }
 pose proof (is_derive_sqrt _ t _ D P) as E. unfold nr in *. replace ((x t*x'+y t*y')/sqrt (x t^2+y t^2)) with (2*(x t*x'+y t*y')/(2*sqrt (x t^2+y t^2))) by (field; lra). exact E. Qed.
Lemma kern x y c : 0<c -> c<=nr x y -> Rabs (x/nr x y^3)<=/c^2 /\ Rabs (y/nr x y^3)<=/c^2.
Proof. intros Hc H. set (r := nr x y) in *. assert (Pr: 0<r) by lra. assert (K: /r^2<=/c^2). { apply Rinv_le_contravar. nra. nra. } assert (P3: 0</r^3) by (apply Rinv_0_lt_compat; apply pow_lt; auto).
 assert (G: forall z, Rabs z<=r -> Rabs (z/r^3)<=/c^2). { intros z Hz. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/r^3)) by lra. apply Rle_trans with (r*/r^3). apply Rmult_le_compat_r; lra. replace (r*/r^3) with (/r^2) by (field; lra). exact K. } split; apply G. apply nr_x. apply nr_y. Qed.
(* une fonction continue, positive au depart, qui ne peut pas s'annuler tant qu'elle est restee positive, reste positive *)
Lemma tantque1 (h:R->R) T : (forall t, 0<=t<T -> continuous h t) -> 0<h 0 -> (forall t, 0<=t<T -> (forall s, 0<=s<=t -> 0<=h s) -> 0<h t) -> forall t, 0<=t<T -> 0<h t.
Proof. intros C H0 H t Ht. apply Rnot_le_lt. intro B. set (S_ := fun s => 0<=s<=t /\ forall r, 0<=r<=s -> 0<h r). destruct (completeness S_) as [c [C1 C2]].
 - exists t. intros s [Hs _]. lra. - exists 0. split. lra. intros r Hr. replace r with 0 by lra. auto.
 - assert (c0: 0<=c). { apply C1. split. lra. intros r Hr. replace r with 0 by lra. auto. } assert (c1: c<=t). { apply C2. intros s [Hs _]. lra. }
   assert (cT: 0<=c<T) by lra.
   assert (A: forall r, 0<=r<c -> 0<h r). { intros r Hr. apply NNPP. intro N. assert (U: is_upper_bound S_ r). { intros s [Hs Ks]. apply Rnot_lt_le. intro G. apply N. apply Ks. lra. } apply C2 in U. lra. }
   assert (Pc: 0<=h c). { apply Rnot_lt_le. intro G. destruct (Req_dec c 0) as [E|E]. subst c. lra. destruct (proj1 (filterlim_locally h (h c)) (C c cT) (mkposreal (-h c) (Ropp_0_gt_lt_contravar _ G))) as [d Hd]. set (r := c-Rmin (d/2) c).
     assert (dp := cond_pos d). assert (R1: 0<Rmin (d/2) c<=d/2 /\ Rmin (d/2) c<=c). { split. split. apply Rmin_glb_lt; lra. apply Rmin_l. apply Rmin_r. } specialize (Hd r). cbn in Hd. assert (Bl: ball c d r). { change (Rabs (r-c)<d). unfold r. rewrite Rabs_left; lra. } specialize (Hd Bl). change (Rabs (h r-h c) < -h c) in Hd. apply Rabs_lt_between in Hd. specialize (A r ltac:(unfold r; lra)). lra. }
   assert (Pc': 0<h c). { apply H. lra. intros s Hs. destruct (Req_dec s c) as [->|G]. auto. apply Rlt_le,A. lra. }
   destruct (Req_dec c t) as [E|E]. subst c. lra.
   destruct (proj1 (filterlim_locally h (h c)) (C c cT) (mkposreal (h c) Pc')) as [d Hd]. assert (dp := cond_pos d). set (r := c+Rmin (d/2) (t-c)). assert (R1: 0<Rmin (d/2) (t-c)<=d/2 /\ Rmin (d/2) (t-c)<=t-c). { split. split. apply Rmin_glb_lt; lra. apply Rmin_l. apply Rmin_r. }
   assert (S_ r). { split. unfold r. lra. intros s Hs. destruct (Rlt_or_le s c) as [G|G]. apply A. lra. assert (Bl: ball c d s). { change (Rabs (s-c)<d). unfold r in Hs. rewrite Rabs_right; lra. } specialize (Hd s Bl). change (Rabs (h s-h c)<h c) in Hd. apply Rabs_lt_between in Hd. lra. } apply C1 in H1. unfold r in H1. lra. Qed.
Lemma cmin (f g:R->R) t : continuous f t -> continuous g t -> continuous (fun t => Rmin (f t) (g t)) t.
Proof. intros Cf Cg. apply (continuous_ext (fun t => (f t+g t-Rabs (f t-g t))/2)). { intro s. eqR. unfold Rmin. destruct (Rle_dec (f s) (g s)). rewrite Rabs_left1 by lra. field. rewrite Rabs_right by lra. field. }
 apply (continuous_mult (K:=R_AbsRing)). apply (continuous_minus (V:=R_NormedModule)). now apply (continuous_plus (V:=R_NormedModule)). apply (continuous_comp (fun t => f t-g t) Rabs). now apply (continuous_minus (V:=R_NormedModule)). apply continuous_Rabs. apply continuous_const. Qed.
Lemma tantque (f g:R->R) T : (forall t, 0<=t<T -> continuous f t /\ continuous g t) -> 0<f 0 -> 0<g 0 -> (forall t, 0<=t<T -> (forall s, 0<=s<=t -> 0<=f s /\ 0<=g s) -> 0<f t /\ 0<g t) -> forall t, 0<=t<T -> 0<f t /\ 0<g t.
Proof. intros C F0 G0 H t Ht. assert (K: 0<Rmin (f t) (g t)). { apply (tantque1 (fun t => Rmin (f t) (g t)) T); auto. - intros s Hs. destruct (C s Hs). now apply cmin. - apply Rmin_glb_lt; auto.
  - intros s Hs K. destruct (H s Hs) as [K1 K2]. intros r Hr. specialize (K r Hr). cbv beta in K. pose proof (Rmin_l (f r) (g r)). pose proof (Rmin_r (f r) (g r)). lra. apply Rmin_glb_lt; auto. } pose proof (Rmin_l (f t) (g t)). pose proof (Rmin_r (f t) (g t)). lra. Qed.
Lemma dinr (x y:R->R) (c t x' y':R) : is_derive x t x' -> is_derive y t y' -> 0<nr (x t) (y t) -> is_derive (fun t => c/nr (x t) (y t)) t (-(c*(x t*x'+y t*y')/nr (x t) (y t)^3)).
Proof. intros Dx Dy H. pose proof (dnr x y t x' y' Dx Dy H) as D. replace (-(c*(x t*x'+y t*y')/nr (x t) (y t)^3)) with (c*(-((x t*x'+y t*y')/nr (x t) (y t))/nr (x t) (y t)^2)) by (field; lra).
 apply (is_derive_scal (fun t => /nr (x t) (y t)) t c). apply (is_derive_inv (fun t => nr (x t) (y t)) t _ D). lra. Qed.
Lemma dcar (x:R->R) (t x':R) : is_derive x t x' -> is_derive (fun t => x t^2) t (2*x t*x').
Proof. intro D. apply (is_derive_ext (fun t => x t*x t)). intro s. eqR. ring. replace (2*x t*x') with (x'*x t+x t*x') by ring. apply (is_derive_mult (K:=R_AbsRing) x x t x' x' D D). intros; apply Rmult_comm. Qed.
Lemma inv3 r s D : 0<D -> D<=r -> D<=s -> Rabs (/r^3-/s^3)<=3*Rabs (r-s)/D^4.
Proof. intros H Hr Hs. replace (/r^3-/s^3) with ((s-r)*(/r*/r*/r*/s+/r*/r*/s*/s+/r*/s*/s*/s)) by (field; lra). rewrite Rabs_mult. rewrite (Rabs_minus_sym s r). assert (A: 0</r<=/D) by (split; [apply Rinv_0_lt_compat|apply Rinv_le_contravar]; lra). assert (B: 0</s<=/D) by (split; [apply Rinv_0_lt_compat|apply Rinv_le_contravar]; lra).
 assert (P4: forall a b c d, 0<a<=/D -> 0<b<=/D -> 0<c<=/D -> 0<d<=/D -> 0<a*b*c*d<=/D^4). { intros a b c d Ha Hb Hc Hd. replace (/D^4) with (/D*/D*/D*/D) by (field; lra). split. repeat apply Rmult_lt_0_compat; lra. repeat apply Rmult_le_compat; try lra; repeat apply Rmult_le_pos; lra. }
 pose proof (P4 _ _ _ _ A A A B). pose proof (P4 _ _ _ _ A A B B). pose proof (P4 _ _ _ _ A B B B). rewrite (Rabs_right (/r*/r*/r*/s+/r*/r*/s*/s+/r*/s*/s*/s)) by lra. replace (3*Rabs (r-s)/D^4) with (Rabs (r-s)*(3*/D^4)) by (unfold Rdiv; ring). apply Rmult_le_compat_l. apply Rabs_pos. lra. Qed.
Lemma lipH D V s a1 a2 b1 b2 c1 c2 d1 d2 : 0<D -> 0<=V -> 0<=s ->
 Rabs a1<=V -> Rabs a2<=V -> Rabs b1<=V -> Rabs b2<=V -> Rabs c1<=V -> Rabs c2<=V -> Rabs d1<=V -> Rabs d2<=V ->
 Rabs (a1-c1)<=s -> Rabs (a2-c2)<=s -> Rabs (b1-d1)<=s -> Rabs (b2-d2)<=s -> D<=nr a1 a2 -> D<=nr (a1-b1) (a2-b2) -> D<=nr c1 c2 -> D<=nr (c1-d1) (c2-d2) ->
 Rabs ((b1*a2-b2*a1)*(/nr (a1-b1) (a2-b2)^3-/nr a1 a2^3)-(d1*c2-d2*c1)*(/nr (c1-d1) (c2-d2)^3-/nr c1 c2^3))<=s*(4*V/D^3+36*V^2/D^4).
Proof. intros HD HV Hs A1 A2 B1 B2 C1 C2 D1 D2 E1 E2 F1 F2 N1 N2 N3 N4. assert (ab2: forall a b A B, Rabs a<=A -> Rabs b<=B -> Rabs (a+b)<=A+B) by (intros; eapply Rle_trans; [apply Rabs_triang|lra]). assert (abm: forall a b A B, Rabs a<=A -> Rabs b<=B -> Rabs (a*b)<=A*B) by (intros; rewrite Rabs_mult; apply Rmult_le_compat; auto using Rabs_pos).
 set (X := b1*a2-b2*a1). set (X' := d1*c2-d2*c1). set (Y := /nr (a1-b1) (a2-b2)^3-/nr a1 a2^3). set (Y' := /nr (c1-d1) (c2-d2)^3-/nr c1 c2^3).
 assert (HX: Rabs (X-X')<=4*V*s). { unfold X,X'. replace (b1*a2-b2*a1-(d1*c2-d2*c1)) with ((b1-d1)*a2+d1*(a2-c2)+(-(b2-d2)*a1+-d2*(a1-c1))) by ring. replace (4*V*s) with (s*V+V*s+(s*V+V*s)) by ring. repeat apply ab2; apply abm; auto; now rewrite Rabs_Ropp. }
 assert (HX': Rabs X'<=2*V^2). { unfold X'. replace (d1*c2-d2*c1) with (d1*c2+-d2*c1) by ring. replace (2*V^2) with (V*V+V*V) by ring. apply ab2; apply abm; auto. now rewrite Rabs_Ropp. }
 assert (I3: forall r, D<=r -> 0</r^3<=/D^3). { intros r Hr. split. apply Rinv_0_lt_compat. apply pow_lt. lra. apply Rinv_le_contravar. now apply pow_lt. apply pow_incr. lra. }
 assert (HY: Rabs Y<=/D^3). { unfold Y. pose proof (I3 _ N1). pose proof (I3 _ N2). apply Rabs_le_between. lra. }
 assert (HY': Rabs (Y-Y')<=18*s/D^4). { unfold Y,Y'. replace (/nr (a1-b1) (a2-b2)^3-/nr a1 a2^3-(/nr (c1-d1) (c2-d2)^3-/nr c1 c2^3)) with ((/nr (a1-b1) (a2-b2)^3-/nr (c1-d1) (c2-d2)^3)+-(/nr a1 a2^3-/nr c1 c2^3)) by ring.
   assert (D4: 0</D^4) by (apply Rinv_0_lt_compat; now apply pow_lt). replace (18*s/D^4) with (3*(4*s)/D^4+3*(2*s)/D^4) by (unfold Rdiv; ring). apply ab2; [|rewrite Rabs_Ropp]; (eapply Rle_trans; [now apply (inv3 _ _ D)|]); unfold Rdiv; (apply Rmult_le_compat_r; [lra|]); (apply Rmult_le_compat_l; [lra|]).
   - eapply Rle_trans. apply nr_ec. eapply Rle_trans. apply nr_s. replace (a1-b1-(c1-d1)) with ((a1-c1)+-(b1-d1)) by ring. replace (a2-b2-(c2-d2)) with ((a2-c2)+-(b2-d2)) by ring. replace (4*s) with ((s+s)+(s+s)) by ring. apply Rplus_le_compat; apply ab2; auto; now rewrite Rabs_Ropp.
   - eapply Rle_trans. apply nr_ec. eapply Rle_trans. apply nr_s. lra. }
 replace (X*Y-X'*Y') with ((X-X')*Y+X'*(Y-Y')) by ring. replace (s*(4*V/D^3+36*V^2/D^4)) with (4*V*s*/D^3+2*V^2*(18*s/D^4)) by (field; lra). apply ab2; now apply abm. Qed.
