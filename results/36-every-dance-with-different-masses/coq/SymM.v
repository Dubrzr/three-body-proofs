(* Prolongement par symetrie : un arc entre deux instants de symetrie donne un mouvement defini pour tout temps. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Sorted FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import SuiteM FlotM ArcM PointM BoutsM.
Import ListNotations. Open Scope R_scope.
(* symetrie d'axe horizontal combinee au renversement du temps ; rotation *)
Definition mir (y:etat) : etat := fun p c => match c with CX => y p CX | CY => -y p CY | CU => -y p CU | CV => y p CV | CG => y p CG end.
Definition rot (c s:R) (y:etat) : etat := fun p o => match o with CX => c*y p CX-s*y p CY | CY => s*y p CX+c*y p CY | CU => c*y p CU-s*y p CV | CV => s*y p CU+c*y p CV | CG => y p CG end.
Lemma bon_mir y : bon y -> bon (mir y).
Proof. intros [H [h1 [h2 [h3 h4]]]]. split. intro p. destruct (H p) as [a b]. split; auto. unfold mir. rewrite <- b. ring. unfold mir. repeat split; lra. Qed.
Lemma bon_rot c s y : c^2+s^2 = 1 -> bon y -> bon (rot c s y).
Proof. intros E [H [h1 [h2 [h3 h4]]]]. split. intro p. destruct (H p) as [a b]. split; auto. unfold rot. rewrite <- b. transitivity (y p CG^2*((c^2+s^2)*(y p CX^2+y p CY^2))). ring. rewrite E. ring. unfold rot. rewrite h1,h2,h3,h4. repeat split; ring. Qed.
Lemma aire_rot c s y : c^2+s^2 = 1 -> aire (rot c s y) = aire y. Proof. intro E. unfold aire,rot. transitivity ((c^2+s^2)*(y A3 CX*y A2 CY-y A3 CY*y A2 CX)). ring. rewrite E. ring. Qed.
Lemma ps_rot c s y p q : c^2+s^2 = 1 -> ps (rot c s y) p q = ps y p q. Proof. intro E. unfold ps,rot. transitivity ((c^2+s^2)*(y p CX*y q CX+y p CY*y q CY)). ring. rewrite E. ring. Qed.
Lemma aire_mir y : aire (mir y) = -aire y. Proof. unfold aire,mir. ring. Qed.
Lemma ps_mir y p q : ps (mir y) p q = ps y p q. Proof. unfold ps,mir. ring. Qed.
Lemma typ_rot k c s y : c^2+s^2 = 1 -> typ k (rot c s y) <-> typ k y. Proof. intro E. unfold typ. rewrite aire_rot,!ps_rot by auto. tauto. Qed.
Lemma typ_mir k y : typ k (mir y) <-> typ k y. Proof. unfold typ. rewrite aire_mir,!ps_mir. split; intros [a b]; split; auto; lra. Qed.
Lemma rot_rot c s c' s' y : rot c s (rot c' s' y) = rot (c*c'-s*s') (s*c'+c*s') y.
Proof. apply etat_ext. intros p [| | | |]; unfold rot; ring. Qed.
Lemma rot_1 y : rot 1 0 y = y. Proof. apply etat_ext. intros p [| | | |]; unfold rot; ring. Qed.
Section S.
Variable mu:ms.
Lemma sol_rot c s f A B : c^2+s^2 = 1 -> sol mu f A B -> sol mu (fun t => rot c s (f t)) A B.
Proof. intros E H t Ht. destruct (H t Ht) as [h1 h2]. split. now apply bon_rot. intros p o.
 pose proof (h2 p CX) as d1. pose proof (h2 p CY) as d2. pose proof (h2 p CU) as d3. pose proof (h2 p CV) as d4. pose proof (h2 p CG) as d5.
 assert (K: forall (a b:R) (g1 g2:R->R) (l1 l2 l:R), is_derive g1 t l1 -> is_derive g2 t l2 -> l = a*l1+b*l2 -> is_derive (fun t:R => a*g1 t+b*g2 t) t l).
 { intros a b g1 g2 l1 l2 l K1 K2 ->. apply (is_derive_plus (fun t => a*g1 t) (fun t => b*g2 t)); now apply (is_derive_scal). }
 assert (K': forall (a b:R) (g1 g2:R->R) (l1 l2 l:R), is_derive g1 t l1 -> is_derive g2 t l2 -> l = a*l1-b*l2 -> is_derive (fun t:R => a*g1 t-b*g2 t) t l).
 { intros a b g1 g2 l1 l2 l K1 K2 ->. apply (is_derive_minus (fun t => a*g1 t) (fun t => b*g2 t)); now apply (is_derive_scal). }
 destruct o; unfold rot at 1.
 - apply (K' c s _ _ _ _ _ d1 d2). unfold champ,rot; ring. - apply (K s c _ _ _ _ _ d1 d2). unfold champ,rot; ring.
 - apply (K' c s _ _ _ _ _ d3 d4). unfold champ,rot,sg; field. - apply (K s c _ _ _ _ _ d3 d4). unfold champ,rot,sg; field.
 - replace (champ mu (rot c s (f t)) p CG) with (champ mu (f t) p CG). exact d5. unfold champ,rot. transitivity (-((c^2+s^2)*(f t p CX*f t p CU+f t p CY*f t p CV)*f t p CG^3)). rewrite E; ring. ring. Qed.
Lemma sol_mir f A B : sol mu f A B -> sol mu (fun t => mir (f (-t))) (-B) (-A).
Proof. intros H t Ht. destruct (H (-t) ltac:(lra)) as [h1 h2]. split. now apply bon_mir. intros p o.
 assert (K: forall (g:R->R) (l l':R), is_derive g (-t) l -> l' = -l -> is_derive (fun t:R => g (-t)) t l'). { intros g l l' K1 ->. auto_derive. now exists l. rewrite (UD g (-t) l K1). ring. }
 assert (K': forall (g:R->R) (l l':R), is_derive g (-t) l -> l' = l -> is_derive (fun t:R => -g (-t)) t l'). { intros g l l' K1 ->. auto_derive. now exists l. rewrite (UD g (-t) l K1). ring. }
 pose proof (h2 p CX) as d1. pose proof (h2 p CY) as d2. pose proof (h2 p CU) as d3. pose proof (h2 p CV) as d4. pose proof (h2 p CG) as d5. destruct o; unfold mir at 1.
 - apply (K (fun t => f t p CX) _ _ d1). unfold champ,mir. ring. - apply (K' (fun t => f t p CY) _ _ d2). unfold champ,mir. ring.
 - apply (K' (fun t => f t p CU) _ _ d3). unfold champ,mir,sg. field. - apply (K (fun t => f t p CV) _ _ d4). unfold champ,mir,sg. field.
 - apply (K (fun t => f t p CG) _ _ d5). unfold champ,mir. ring. Qed.
Section Arcs.
Variables (T d:R)(f:R->etat). Hypotheses (T0:0<T)(d0:0<d)(Hf:sol mu f (-d) (T+d)).
Hypothesis H0 : mir (f 0) = f 0.
Hypothesis HT : forall k, phi (f T) k = 0.
Definition psi (t:R) := if Rle_dec t 0 then mir (f (-t)) else f t.
Lemma sol_psi : sol mu psi (-(T+d)) (T+d).
Proof. unfold psi. apply (colle_sol mu (fun t => mir (f (-t))) f 0 (-(T+d)) (T+d) d); try lra. eapply sol_inc; [| |apply (sol_mir f (-d) (T+d) Hf)]; lra. eapply sol_inc; [| |exact Hf]; lra. now rewrite Ropp_0. Qed.
Lemma psi_p t : 0<=t -> psi t = f t. Proof. intro H. unfold psi. destruct (Rle_dec t 0); auto. replace t with 0 by lra. now rewrite Ropp_0. Qed.
Lemma psi_m t : t<=0 -> psi t = mir (f (-t)). Proof. intro H. unfold psi. destruct (Rle_dec t 0); auto. lra. Qed.
(* rotation qui ferme le motif *)
Definition ex := f T A3 CX*f T A3 CG. Definition ey := f T A3 CY*f T A3 CG.
Lemma bT : bon (f T). Proof. apply Hf. lra. Qed.
Lemma e1' : ex^2+ey^2 = 1. Proof. destruct (proj1 bT A3) as [_ h]. rewrite <- h. unfold ex,ey. ring. Qed.
Lemma droite p : f T p CX*ey-f T p CY*ex = 0 /\ f T p CU*ex+f T p CV*ey = 0.
Proof. pose proof (HT I1) as h1. pose proof (HT I2) as h2. pose proof (HT I3) as h3. unfold phi,rv in h1,h2,h3. destruct bT as [Bp [s1 [s2 [s3' s4]]]].
 assert (a3: f T A3 CX*ey-f T A3 CY*ex = 0 /\ f T A3 CU*ex+f T A3 CV*ey = 0). { split. unfold ex,ey; ring. transitivity (f T A3 CG*(f T A3 CX*f T A3 CU+f T A3 CY*f T A3 CV)). unfold ex,ey; ring. rewrite h2. ring. }
 assert (a2: f T A2 CX*ey-f T A2 CY*ex = 0 /\ f T A2 CU*ex+f T A2 CV*ey = 0).
 { split. transitivity (-f T A3 CG*(f T A3 CX*f T A2 CY-f T A3 CY*f T A2 CX)). unfold ex,ey; ring. rewrite h1. ring.
   destruct (Bp A2) as [g0 g1]. set (X := f T A2 CX) in *. set (Y := f T A2 CY) in *. set (U := f T A2 CU) in *. set (V := f T A2 CV) in *. set (G := f T A2 CG) in *. set (a := f T A3 CX) in *. set (b := f T A3 CY) in *. set (g := f T A3 CG) in *. unfold ex,ey. fold a b g.
   assert (k1: X*(U*a+V*b) = 0). { transitivity (a*(X*U+Y*V)-V*(a*Y-b*X)). ring. rewrite h1,h3. ring. } assert (k2: Y*(U*a+V*b) = 0). { transitivity (b*(X*U+Y*V)+U*(a*Y-b*X)). ring. rewrite h1,h3. ring. }
   transitivity (g*(G^2*(X^2+Y^2))*(U*a+V*b)). rewrite g1. ring. transitivity (g*G^2*(X*(X*(U*a+V*b))+Y*(Y*(U*a+V*b)))). ring. rewrite k1,k2. ring. }
 destruct p; auto. rewrite s1,s2,s3',s4. split; lra. Qed.
Definition ca := ex^2-ey^2. Definition sa := 2*ex*ey.
Lemma cs1 : ca^2+sa^2 = 1. Proof. unfold ca,sa. transitivity ((ex^2+ey^2)^2). ring. rewrite e1'. ring. Qed.
Lemma ferme : rot ca sa (psi (-T)) = psi T.
Proof. rewrite psi_m,psi_p,Ropp_involutive by lra. apply etat_ext. intros p o. destruct (droite p) as [k1 k2]. pose proof e1' as E. unfold rot,mir,ca,sa. destruct o; auto.
 - transitivity ((ex^2+ey^2)*f T p CX-2*ey*(f T p CX*ey-f T p CY*ex)). ring. rewrite E,k1. ring.
 - transitivity ((ex^2+ey^2)*f T p CY+2*ex*(f T p CX*ey-f T p CY*ex)). ring. rewrite E,k1. ring.
 - transitivity ((ex^2+ey^2)*f T p CU-2*ex*(f T p CU*ex+f T p CV*ey)). ring. rewrite E,k2. ring.
 - transitivity ((ex^2+ey^2)*f T p CV-2*ey*(f T p CU*ex+f T p CV*ey)). ring. rewrite E,k2. ring. Qed.
Lemma angle : exists a, cos a = ca /\ sin a = sa.
Proof. pose proof cs1 as E. assert (B: -1<=ca<=1) by nra. destruct (Rle_or_lt 0 sa) as [h|h].
 - exists (acos ca). split. now apply cos_acos. rewrite sin_acos by auto. replace (1-ca²) with (sa²) by (unfold Rsqr; lra). apply sqrt_Rsqr; auto.
 - exists (-acos ca). split. rewrite cos_neg. now apply cos_acos. rewrite sin_neg,sin_acos by auto. replace (1-ca²) with ((-sa)²) by (unfold Rsqr; lra). rewrite sqrt_Rsqr; lra. Qed.
Section Angle.
Variable al:R. Hypotheses (Hc:cos al = ca)(Hs:sin al = sa).
Definition Rn (n:Z) := rot (cos (IZR n*al)) (sin (IZR n*al)).
Lemma cs2 x : cos x^2+sin x^2 = 1. Proof. pose proof (sin2_cos2 x) as H. unfold Rsqr in H. lra. Qed.
Lemma Rn_S n y : Rn (n+1) y = Rn n (rot ca sa y).
Proof. unfold Rn. rewrite rot_rot,plus_IZR,Rmult_plus_distr_r,Rmult_1_l,cos_plus,sin_plus,Hc,Hs. f_equal; ring. Qed.
Lemma Rn_0 y : Rn 0 y = y. Proof. unfold Rn. rewrite Rmult_0_l,cos_0,sin_0. apply rot_1. Qed.
Definition Fn (n:Z) (t:R) := Rn n (psi (t-IZR n*(2*T))).
Lemma sol_Fn n : sol mu (Fn n) (IZR n*(2*T)-(T+d)) (IZR n*(2*T)+(T+d)).
Proof. unfold Fn,Rn. apply (sol_rot _ _ (fun t => psi (t-IZR n*(2*T)))). apply cs2. eapply sol_inc; [| |apply (sol_dec mu psi _ _ (IZR n*(2*T)) sol_psi)]; lra. Qed.
Lemma raccord n : Fn (n+1) (IZR n*(2*T)+T) = Fn n (IZR n*(2*T)+T).
Proof. unfold Fn. rewrite Rn_S,plus_IZR. replace (IZR n*(2*T)+T-(IZR n+1)*(2*T)) with (-T) by ring. replace (IZR n*(2*T)+T-IZR n*(2*T)) with T by ring. now rewrite ferme. Qed.
Definition Qg (t:R) : etat := Fn (Int_part ((t+T)/(2*T))) t.
Lemma ip t : exists n, Int_part ((t+T)/(2*T)) = n /\ IZR n*(2*T)-T<=t<IZR n*(2*T)+T.
Proof. exists (Int_part ((t+T)/(2*T))). split; auto. destruct (base_Int_part ((t+T)/(2*T))) as [h1 h2]. set (n := IZR (Int_part ((t+T)/(2*T)))) in *. set (r := (t+T)/(2*T)) in *. assert (E: t = r*(2*T)-T) by (unfold r; field; lra).
 assert (n*(2*T)<=r*(2*T)) by (apply Rmult_le_compat_r; lra). assert (r*(2*T)<(n+1)*(2*T)) by (apply Rmult_lt_compat_r; lra). lra. Qed.
Lemma ip_u t n : IZR n*(2*T)-T<=t<IZR n*(2*T)+T -> Int_part ((t+T)/(2*T)) = n.
Proof. intro H. destruct (ip t) as [m [-> K]]. assert (IZR m<IZR n+1) by (apply Rmult_lt_reg_r with (2*T); lra). assert (IZR n<IZR m+1) by (apply Rmult_lt_reg_r with (2*T); lra). rewrite <- plus_IZR in *. apply lt_IZR in H0,H1 || (apply lt_IZR in H1; apply lt_IZR in H2). lia. Qed.
Lemma Qg_n n t : IZR n*(2*T)-T<=t<=IZR n*(2*T)+T -> Qg t = Fn n t.
Proof. intro H. destruct (Req_dec t (IZR n*(2*T)+T)) as [->|N]. - unfold Qg. rewrite (ip_u _ (n+1)). apply raccord. rewrite plus_IZR. lra. - unfold Qg. rewrite (ip_u _ n); auto. lra. Qed.
Theorem sol_Qg A B : sol mu Qg A B.
Proof. intros t _. destruct (ip t) as [n [_ Hn]]. destruct (Req_dec t (IZR n*(2*T)-T)) as [E|N].
 - (* jonction *) set (m := (n-1)%Z). assert (Em: IZR n = IZR m+1) by (unfold m; rewrite minus_IZR; ring). assert (Et: t = IZR m*(2*T)+T) by (rewrite E,Em; ring).
   assert (K: sol mu (fun z => if Rle_dec z t then Fn m z else Fn n z) (t-Rmin T d) (t+Rmin T d)).
   { pose proof (Rmin_l T d). pose proof (Rmin_r T d). assert (0<Rmin T d) by (apply Rmin_pos; auto). apply (colle_sol mu (Fn m) (Fn n) t _ _ (Rmin T d)); try lra. eapply sol_inc; [| |apply (sol_Fn m)]; lra. eapply sol_inc; [| |apply (sol_Fn n)]; rewrite Em; lra.
     rewrite Et. replace n with (m+1)%Z by (unfold m; ring). symmetry. apply raccord. }
   assert (P0: 0<Rmin T d) by (apply Rmin_pos; auto). destruct (K t ltac:(lra)) as [k1 k2]. destruct (Rle_dec t t) as [_|]; [|lra]. assert (Eq: Qg t = Fn m t) by (apply Qg_n; lra). rewrite Eq. split; auto. intros p c. apply is_derive_ext_loc with (fun z => (if Rle_dec z t then Fn m z else Fn n z) p c); auto.
   exists (mkposreal _ P0). intros z Hz. apply Rabs_lt_between' in Hz. simpl in Hz. pose proof (Rmin_l T d). destruct (Rle_dec z t). rewrite (Qg_n m); auto. lra. rewrite (Qg_n n); auto. rewrite Em. lra.
 - assert (Eq: Qg t = Fn n t) by (apply Qg_n; lra). destruct (sol_Fn n t ltac:(lra)) as [k1 k2]. rewrite Eq. split; auto. intros p c. apply is_derive_ext_loc with (fun z => Fn n z p c); auto.
   assert (P0: 0<Rmin (t-(IZR n*(2*T)-T)) (IZR n*(2*T)+T-t)) by (apply Rmin_pos; lra). exists (mkposreal _ P0). intros z Hz. apply Rabs_lt_between' in Hz. simpl in Hz. pose proof (Rmin_l (t-(IZR n*(2*T)-T)) (IZR n*(2*T)+T-t)). pose proof (Rmin_r (t-(IZR n*(2*T)-T)) (IZR n*(2*T)+T-t)). rewrite (Qg_n n); auto. lra. Qed.
(* periodicite a une rotation pres *)
Lemma Qg_per t : Qg (t+2*T) = rot (cos al) (sin al) (Qg t).
Proof. destruct (ip t) as [n [_ Hn]]. rewrite (Qg_n n t),(Qg_n (n+1) (t+2*T)) by (rewrite ?plus_IZR; lra). unfold Fn. rewrite plus_IZR. replace (t+2*T-(IZR n+1)*(2*T)) with (t-IZR n*(2*T)) by ring. unfold Rn. rewrite rot_rot,plus_IZR,Rmult_plus_distr_r,Rmult_1_l,cos_plus,sin_plus. f_equal; ring. Qed.
Lemma Qg_0 t : 0<=t<=T -> Qg t = f t. Proof. intro H. rewrite (Qg_n 0) by lra. unfold Fn. rewrite Rn_0. replace (t-0*(2*T)) with t by ring. apply psi_p; lra. Qed.
Lemma Qg_1 t k : T<=t<=2*T -> typ k (Qg t) <-> typ k (f (2*T-t)).
Proof. intro H. rewrite (Qg_n 1) by lra. unfold Fn,Rn. rewrite typ_rot by apply cs2. rewrite psi_m by lra. rewrite typ_mir. replace (-(t-1*(2*T))) with (2*T-t) by ring. tauto. Qed.
End Angle.
End Arcs.
End S.
