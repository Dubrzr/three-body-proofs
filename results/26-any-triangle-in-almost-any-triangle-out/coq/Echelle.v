(* Changer d'echelle et tourner : on ramene la taille de l'attraction et l'energie aux valeurs voulues, et l'arrivee a la direction voulue. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep Fam26 Exact. Open Scope R_scope.
Section Ech.
Variables L T k s : R. Hypotheses (HL : 0<L) (HT : 0<T) (Hk : k^2+s^2 = 1).
Definition ra (f g:R->R) t := L*(k*f (t/T)-s*g (t/T)). Definition rb (f g:R->R) t := L*(s*f (t/T)+k*g (t/T)).
Definition va (f g:R->R) t := L/T*(k*f (t/T)-s*g (t/T)). Definition vb (f g:R->R) t := L/T*(s*f (t/T)+k*g (t/T)).
Lemma nrot x y : nr (L*(k*x-s*y)) (L*(s*x+k*y)) = L*nr x y.
Proof. unfold nr. replace ((L*(k*x-s*y))^2+(L*(s*x+k*y))^2) with (L^2*((k^2+s^2)*(x^2+y^2))) by ring. rewrite Hk,Rmult_1_l. rewrite sqrt_mult. rewrite sqrt_pow2; lra. nra. nra. Qed.
Lemma dera (f g f' g':R->R) t : is_derive f (t/T) (f' (t/T)) -> is_derive g (t/T) (g' (t/T)) -> is_derive (ra f g) t (va f' g' t) /\ is_derive (rb f g) t (vb f' g' t).
Proof. intros F G. assert (D: is_derive (fun t => t/T) t (/T)) by (evar_last; [auto_derive; auto|field; lra]).
 pose proof (is_derive_comp f (fun t => t/T) t _ _ F D) as F1. pose proof (is_derive_comp g (fun t => t/T) t _ _ G D) as G1. unfold ra,rb,va,vb. split.
 - evar_last. apply is_derive_scal. apply (is_derive_minus (fun x => k*f (x/T)) (fun x => s*g (x/T))); apply is_derive_scal; eassumption. unfold minus,plus,opp,scal; cbn; unfold mult; cbn. field. lra.
 - evar_last. apply is_derive_scal. apply (is_derive_plus (fun x => s*f (x/T)) (fun x => k*g (x/T))); apply is_derive_scal; eassumption. unfold minus,plus,opp,scal; cbn; unfold mult; cbn. field. lra. Qed.
Lemma dervb (f g:R->R) t f' g' : is_derive f (t/T) f' -> is_derive g (t/T) g' -> is_derive (va f g) t (L/T^2*(k*f'-s*g')) /\ is_derive (vb f g) t (L/T^2*(s*f'+k*g')).
Proof. intros F G. assert (D: is_derive (fun t => t/T) t (/T)) by (evar_last; [auto_derive; auto|field; lra]).
 pose proof (is_derive_comp f (fun t => t/T) t _ _ F D) as F1. pose proof (is_derive_comp g (fun t => t/T) t _ _ G D) as G1. unfold va,vb. split.
 - evar_last. apply is_derive_scal. apply (is_derive_minus (fun x => k*f (x/T)) (fun x => s*g (x/T))); apply is_derive_scal; eassumption. unfold minus,plus,opp,scal; cbn; unfold mult; cbn. field. lra.
 - evar_last. apply is_derive_scal. apply (is_derive_plus (fun x => s*f (x/T)) (fun x => k*g (x/T))); apply is_derive_scal; eassumption. unfold minus,plus,opp,scal; cbn; unfold mult; cbn. field. lra. Qed.
Lemma tenda (f g f' g':R->R) sg l1 l2 : (sg=1\/sg=-1) -> Tend f f' sg l1 -> Tend g g' sg l2 -> Tend (ra f g) (va f' g') sg (L/T*(k*l1-s*l2)) /\ Tend (rb f g) (vb f' g') sg (L/T*(s*l1+k*l2)).
Proof. intros Hs F G. assert (c0: 0<L/T) by now apply Rdiv_lt_0_compat. assert (k1: Rabs k<=1) by (apply Rabs_le; nra). assert (s1: Rabs s<=1) by (apply Rabs_le; nra).
 assert (H: forall h, 0<h -> exists T1, 0<T1 /\ forall t, T1<=t -> (Rabs (f' (sg*t/T)-l1)<=h /\ Rabs (f (sg*t/T)/(sg*t/T)-l1)<=h) /\ (Rabs (g' (sg*t/T)-l2)<=h /\ Rabs (g (sg*t/T)/(sg*t/T)-l2)<=h)).
 { intros h Hh. destruct (F h Hh) as [T1 H1]. destruct (G h Hh) as [T2 H2]. set (T3 := Rmax 1 (Rmax T1 T2)). pose proof (Rmax_l 1 (Rmax T1 T2)). pose proof (Rmax_r 1 (Rmax T1 T2)). pose proof (Rmax_l T1 T2). pose proof (Rmax_r T1 T2). fold T3 in H,H0. exists (T3*T). split. apply Rmult_lt_0_compat; lra. intros t Ht.
   assert (E: T3<=t/T). { apply Rmult_le_reg_r with T; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r; lra. } replace (sg*t/T) with (sg*(t/T)) by (field; lra). split; [apply H1|apply H2]; lra. }
 assert (Cb: forall a b x y h, 0<h -> Rabs a<=1 -> Rabs b<=1 -> Rabs x<=h/(2*(L/T)) -> Rabs y<=h/(2*(L/T)) -> Rabs (L/T*(a*x+b*y))<=h).
 { intros a b x y h Hh Ha Hb Hx Hy. rewrite Rabs_mult,(Rabs_right (L/T)) by lra. replace h with (L/T*(1*(h/(2*(L/T)))+1*(h/(2*(L/T))))) by (field; lra). apply Rmult_le_compat_l. lra. apply ab2; now apply abm. }
 assert (ns: Rabs (-s)<=1) by now rewrite Rabs_Ropp. assert (Sz: forall t, 0<t -> sg*t<>0) by (intros t Ht; destruct Hs as [->| ->]; lra).
 split; intros h Hh; destruct (H (h/(2*(L/T))) ltac:(apply Rdiv_lt_0_compat; lra)) as [T1 [T0 H1]]; exists T1; intros t Ht; destruct (H1 t Ht) as [[A1 A2] [A3 A4]]; assert (S0 := Sz t ltac:(lra)); split.
 - unfold va. match goal with |- Rabs ?x<=_ => replace x with (L/T*(k*(f' (sg*t/T)-l1)+-s*(g' (sg*t/T)-l2))) by ring end. now apply Cb.
 - unfold ra. match goal with |- Rabs ?x<=_ => replace x with (L/T*(k*(f (sg*t/T)/(sg*t/T)-l1)+-s*(g (sg*t/T)/(sg*t/T)-l2))) by (field; repeat split; lra) end. now apply Cb.
 - unfold vb. match goal with |- Rabs ?x<=_ => replace x with (L/T*(s*(f' (sg*t/T)-l1)+k*(g' (sg*t/T)-l2))) by ring end. now apply Cb.
 - unfold rb. match goal with |- Rabs ?x<=_ => replace x with (L/T*(s*(f (sg*t/T)/(sg*t/T)-l1)+k*(g (sg*t/T)/(sg*t/T)-l2))) by (field; repeat split; lra) end. now apply Cb. Qed.
Theorem glob_ech m1 m2 m3 eps E a1 a2 b1 b2 w1 w2 u1 u2 : 0<m1 -> 0<m2 -> 0<m3 -> Glob m1 m2 m3 eps E a1 a2 b1 b2 w1 w2 u1 u2 ->
 Glob m1 m2 m3 (eps*(L^3/T^2)) (E*(L/T)^2) (ra a1 a2) (rb a1 a2) (ra b1 b2) (rb b1 b2) (va w1 w2) (vb w1 w2) (va u1 u2) (vb u1 u2).
Proof. intros M1 M2 M3 H t. destruct (H (t/T)) as [[N1 [N2 N3]] [[D1 [D2 [D3 D4]]] [[F1 [F2 [F3 F4]]] En]]].
 assert (n1: nr (ra a1 a2 t) (rb a1 a2 t) = L*nr (a1 (t/T)) (a2 (t/T))) by apply nrot. assert (n2: nr (ra b1 b2 t) (rb b1 b2 t) = L*nr (b1 (t/T)) (b2 (t/T))) by apply nrot.
 assert (n3: nr (ra a1 a2 t-ra b1 b2 t) (rb a1 a2 t-rb b1 b2 t) = L*nr (a1 (t/T)-b1 (t/T)) (a2 (t/T)-b2 (t/T))). { rewrite <- nrot. f_equal; unfold ra,rb; ring. }
 rewrite n1,n2,n3. split. repeat split; now apply Rmult_lt_0_compat. split. { destruct (dera a1 a2 w1 w2 t D1 D2). destruct (dera b1 b2 u1 u2 t D3 D4). auto. }
 set (r1 := nr (a1 (t/T)) (a2 (t/T))) in *. set (r2 := nr (b1 (t/T)) (b2 (t/T))) in *. set (r3 := nr (a1 (t/T)-b1 (t/T)) (a2 (t/T)-b2 (t/T))) in *. split.
 - destruct (dervb w1 w2 t _ _ F1 F2) as [G1 G2]. destruct (dervb u1 u2 t _ _ F3 F4) as [G3 G4]. assert (Ev: forall (g:R->R) s (l l':R), l = l' -> is_derive g s l -> is_derive g s l') by (intros; subst; auto).
   split; [|split; [|split]]; [eapply Ev; [|exact G1]|eapply Ev; [|exact G2]|eapply Ev; [|exact G3]|eapply Ev; [|exact G4]]; unfold ra,rb; field; repeat split; lra.
 - rewrite <- En. unfold va,vb. unfold kin. set (w1_ := w1 (t/T)). set (w2_ := w2 (t/T)). set (u1_ := u1 (t/T)). set (u2_ := u2 (t/T)). 
   match goal with |- ?A-?B = (?C-?D)*?s2 => assert (Q1: A = (k^2+s^2)*C*s2) by (field; lra); assert (Q2: B = D*s2) by (field; repeat split; lra) end. rewrite Q1,Q2,Hk. ring. Qed.
End Ech.
(* l'energie et la taille de l'attraction que l'on veut *)
Theorem glob_norm m1 m2 m3 eps E a1 a2 b1 b2 w1 w2 u1 u2 g E' k s : 0<m1 -> 0<m2 -> 0<m3 -> 0<eps -> 0<E -> 0<g -> 0<E' -> k^2+s^2 = 1 -> Glob m1 m2 m3 eps E a1 a2 b1 b2 w1 w2 u1 u2 ->
 exists A1 A2 B1 B2 W1 W2 U1 U2, Glob m1 m2 m3 g E' A1 A2 B1 B2 W1 W2 U1 U2 /\
 forall sg wl1 wl2 ul1 ul2, (sg=1\/sg=-1) -> Tend a1 w1 sg (sqrt E*wl1) -> Tend a2 w2 sg (sqrt E*wl2) -> Tend b1 u1 sg (sqrt E*ul1) -> Tend b2 u2 sg (sqrt E*ul2) ->
  Tend A1 W1 sg (sqrt E'*(k*wl1-s*wl2)) /\ Tend A2 W2 sg (sqrt E'*(s*wl1+k*wl2)) /\ Tend B1 U1 sg (sqrt E'*(k*ul1-s*ul2)) /\ Tend B2 U2 sg (sqrt E'*(s*ul1+k*ul2)).
Proof. intros M1 M2 M3 He HE Hg HE' Hk H. set (e := sqrt E). set (e' := sqrt E'). assert (e0: 0<e) by now apply sqrt_lt_R0. assert (e0': 0<e') by now apply sqrt_lt_R0. assert (ee: e*e = E) by (apply sqrt_sqrt; lra). assert (ee': e'*e' = E') by (apply sqrt_sqrt; lra).
 set (S := e'/e). assert (S0: 0<S) by now apply Rdiv_lt_0_compat. set (L := g/(eps*S^2)). assert (S2: 0<S^2) by now apply pow_lt. assert (eS: 0<eps*S^2) by now apply Rmult_lt_0_compat. assert (L0: 0<L) by now apply Rdiv_lt_0_compat. set (T := L/S). assert (T0: 0<T) by now apply Rdiv_lt_0_compat.
 assert (LT: L/T = S) by (unfold T; field; split; lra). pose proof (glob_ech L T k s L0 T0 Hk m1 m2 m3 eps E _ _ _ _ _ _ _ _ M1 M2 M3 H) as G.
 replace (eps*(L^3/T^2)) with g in G by (unfold T; replace (eps*(L^3/(L/S)^2)) with (L*(eps*S^2)) by (field; split; lra); unfold L; field; split; lra). replace (E*(L/T)^2) with E' in G by (rewrite LT; unfold S; rewrite <- ee,<- ee'; field; lra).
 do 8 eexists. split. exact G. intros sg wl1 wl2 ul1 ul2 Hs T1 T2 T3 T4. destruct (tenda L T k s L0 T0 Hk _ _ _ _ sg _ _ Hs T1 T2) as [X1 X2]. destruct (tenda L T k s L0 T0 Hk _ _ _ _ sg _ _ Hs T3 T4) as [X3 X4]. rewrite LT in *.
 assert (Ti: forall g g' s l l', l = l' -> Tend g g' s l -> Tend g g' s l') by (intros g1 g1' s1 l l' ->; auto).
 split; [|split; [|split]]; (eapply Ti; [|eassumption]); unfold S; fold e; field; lra. Qed.
