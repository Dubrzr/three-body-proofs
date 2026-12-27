(* Un carre de departs : le chemin du rebond au passage, ses images par les symetries, et de quoi remplir l'interieur.
   Si tout le long du chemin le troisieme corps s'echappe vers le bas en laissant la paire liee, alors toute vitesse d'arrivee et toute vitesse de depart se correspondent. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Conti Mouv Asy Fin25 Contf Damier. Open Scope R_scope.
Lemma cab (U:UniformSpace) (f:U->R) x : continuous f x -> continuous (fun y => Rabs (f y)) x. Proof. intro C. apply (continuous_comp f Rabs x C). apply continuous_Rabs. Qed.
Definition mn (x y:R) := (x+y-Rabs (x-y))/2. Definition mx (x y:R) := (x+y+Rabs (x-y))/2.
Lemma mn1 x y : x<=y -> mn x y = x. Proof. intro H. unfold mn. rewrite Rabs_left1 by lra. field. Qed.
Lemma mn2 x y : y<=x -> mn x y = y. Proof. intro H. unfold mn. rewrite Rabs_right by lra. field. Qed.
Lemma mx1 x y : x<=y -> mx x y = y. Proof. intro H. unfold mx. rewrite Rabs_left1 by lra. field. Qed.
Lemma mx2 x y : y<=x -> mx x y = x. Proof. intro H. unfold mx. rewrite Rabs_right by lra. field. Qed.
Lemma cdi2 (U:UniformSpace) (f:U->R) c x : continuous f x -> continuous (fun y => f y/c) x. Proof. intro C. unfold Rdiv. apply cmu; auto. apply cco. Qed.
Lemma cmn (U:UniformSpace) (f g:U->R) x : continuous f x -> continuous g x -> continuous (fun y => mn (f y) (g y)) x.
Proof. intros C D. unfold mn. apply cdi2. apply cmo. now apply cpl. now apply cab,cmo. Qed.
Lemma cmx (U:UniformSpace) (f g:U->R) x : continuous f x -> continuous g x -> continuous (fun y => mx (f y) (g y)) x.
Proof. intros C D. unfold mx. apply cdi2. apply cpl. now apply cpl. now apply cab,cmo. Qed.
Definition sg_ (x:R) := if Rle_dec 0 x then 1 else -1.
Lemma sg_p x : 0<=x -> sg_ x = 1. Proof. intro H. unfold sg_. destruct (Rle_dec 0 x); lra. Qed.
Lemma sg_n x : x<0 -> sg_ x = -1. Proof. intro H. unfold sg_. destruct (Rle_dec 0 x); lra. Qed.
Lemma sg_2 x : sg_ x*sg_ x = 1. Proof. unfold sg_. destruct (Rle_dec 0 x); ring. Qed.
Lemma csg (U:UniformSpace) (s f:U->R) x : continuous s x -> continuous f x -> (s x = 0 -> f x = 0) -> continuous (fun y => sg_ (s y)*f y) x.
Proof. intros Cs C Z. destruct (Rtotal_order (s x) 0) as [H|[H|H]].
 - apply (continuous_ext_loc _ (fun y => -1*f y) x). generalize (fermU U s x 0 Cs H). apply filter_imp. intros y Hy. now rewrite sg_n. apply cmu; auto. apply cco.
 - apply filterlim_locally. intros [d d0]. generalize (presU U f x d d0 C). apply filter_imp. intros y Hy. change (Rabs (sg_ (s y)*f y-sg_ (s x)*f x)<d). rewrite (Z H) in *. replace (sg_ (s y)*f y-sg_ (s x)*0) with (sg_ (s y)*f y) by ring. rewrite Rminus_0_r in Hy. unfold sg_. destruct (Rle_dec 0 (s y)). now rewrite Rmult_1_l. replace (-1*f y) with (-f y) by ring. now rewrite Rabs_Ropp.
 - apply (continuous_ext_loc _ (fun y => 1*f y) x). generalize (ouvU U s x 0 Cs H). apply filter_imp. intros y Hy. now rewrite sg_p by lra. apply cmu; auto. apply cco. Qed.
Definition cl x := mx (-1) (mn 1 x).
Lemma cl_b x : -1<=cl x<=1. Proof. unfold cl. destruct (Rle_dec 1 x). rewrite mn1 by lra. rewrite mx1; lra. rewrite mn2 by lra. destruct (Rle_dec (-1) x). rewrite mx1; lra. rewrite mx2; lra. Qed.
Lemma cl_i x : -1<=x<=1 -> cl x = x. Proof. intro H. unfold cl. rewrite mn2 by lra. rewrite mx1; lra. Qed.
Lemma cclamp (U:UniformSpace) (f:U->R) x : continuous f x -> continuous (fun y => cl (f y)) x. Proof. intro C. unfold cl. apply cmx. apply cco. apply cmn; auto. apply cco. Qed.
(* racine carree et moyenne *)
Lemma sqc l x y : 0<=l<=1 -> 0<=x -> 0<=y -> l*sqrt x+(1-l)*sqrt y<=sqrt (l*x+(1-l)*y).
Proof. intros H X Y. pose proof (sqrt_pos x) as a. pose proof (sqrt_pos y) as b. assert (A: 0<=l*sqrt x) by (apply Rmult_le_pos; lra). assert (B: 0<=(1-l)*sqrt y) by (apply Rmult_le_pos; lra). rewrite <- (sqrt_square (l*sqrt x+(1-l)*sqrt y)) by lra. apply sqrt_le_1_alt.
 pose proof (sqrt_sqrt x X) as Ex. pose proof (sqrt_sqrt y Y) as Ey. set (s := sqrt x) in *. set (t := sqrt y) in *. rewrite <- Ex,<- Ey. assert (0<=l*(1-l)*((s-t)*(s-t))) by (apply Rmult_le_pos; [apply Rmult_le_pos; lra|apply Rle_0_sqr]). lra. Qed.
Section C.
Variables m eps : R. Hypotheses (Hm : 0<m<=1) (Hp_ : 0<eps<=1/128).
Definition en_ := 1/2+m*eps.
Lemma En : 1/2<en_<=1. Proof. unfold en_. nra. Qed.
Lemma mm1 : 0<1. Proof. lra. Qed.
Notation Inv := (Mouv.Inv en_ 1).
Definition V (p g:R) := sqrt (1-p^2+m*g).
Definition K (g w:R) := (g-2*eps+w^2/(2+m))/8.
Definition Etat (s p g w:R) : vec := fun i => match i with 0%nat => /(1+V p g) | 1%nat => p | 2%nat => s*sqrt (/K g w^2-/(1+V p g)^2) | 3%nat => w | 4%nat => 1+V p g | 5%nat => K g w | 6%nat => m | _ => 0 end.
Definition bon (p g w:R) := 0<=1-p^2+m*g /\ 0<K g w<=1+V p g.
Lemma V0 p g : 0<=V p g. Proof. apply sqrt_pos. Qed.
Lemma z2 p g w : bon p g w -> 0<=/K g w^2-/(1+V p g)^2.
Proof. intros [_ [K0 K1]]. pose proof (V0 p g). assert (/(1+V p g)^2<=/K g w^2); [|lra]. apply Rinv_le_contravar. now apply pow_lt. apply pow_incr. lra. Qed.
Lemma Etat_I s p g w : s*s = 1 -> bon p g w -> Inv (Etat s p g w).
Proof. intros S B. pose proof (z2 p g w B) as Z. destruct B as [B1 [K0 K1]]. pose proof (V0 p g) as v0. pose proof (sqrt_sqrt _ B1) as V2. pose proof (sqrt_sqrt _ Z) as Z2. unfold Mouv.Inv,nrj. cbn [Etat]. fold (V p g) in V2. set (v := V p g) in *. set (k := K g w) in *. assert (i0: 0</(1+v)) by (apply Rinv_0_lt_compat; lra).
 split. apply Rinv_l; lra. split; auto. split; auto. split. set (z := sqrt (/k^2-/(1+v)^2)) in *. replace (k^2*((/(1+v))^2+(s*z)^2)) with (k^2*((/(1+v))^2+(s*s)*(z*z))) by ring. rewrite S,Z2. field. lra. split; auto.
 replace (p^2+(1+v-1)^2) with (p^2+v*v) by ring. rewrite V2. unfold k,K,en_. field. lra. Qed.
Lemma ext_om x y : Inv x -> Inv y -> (forall i, (i<8)%nat -> x i = y i) -> om x = om y /\ om_ x = om_ y.
Proof. assert (A: forall x y, Inv x -> Inv y -> (forall i, (i<8)%nat -> x i = y i) -> om x = om y).
 { intros a b J1 J2 E. apply (om_e en_ 1 En mm1); auto. intro t. apply (colle en_ 1 En mm1 a (mv b)); auto. intros s i Hi. now apply (mv_d en_ 1 En mm1). intros i Hi. rewrite (mv_0 en_ 1 En mm1 b J2) by auto. now rewrite E. lia. }
 intros J1 J2 E. split. now apply A. unfold om_. f_equal. apply A. now apply rev_I. now apply rev_I. apply (c8 (fun i => rev x i = rev y i)); cbn [rev]; now rewrite E by lia. Qed.
(* le chemin *)
Variables gB p1 g1 w1 gP : R.
Hypotheses (HB : 5/2<=gB<=16) (HP : -1<gP<=0) (Hp1 : 0<=p1) (Hg1 : -1<=g1<=1) (HV : p1^2<1+m*g1) (Hw : 0<w1) (HK : g1+w1^2/(2+m)<8*(1+sqrt (1-p1^2+m*g1))+2*eps) (Hk : 5<=g1+w1^2/(2+m)) (HL : 5/2<=g1+9/5*w1).
Lemma mb : 2<2+m<=3. Proof. lra. Qed.
(* la quantite qui mesure a quelle profondeur on est dans le domaine *)
Definition F (p g w:R) := 8*(1+V p g)+2*eps-g-w^2/(2+m).
Lemma F_K p g w : F p g w = 8*(1+V p g-K g w). Proof. unfold F,K. field. lra. Qed.
Lemma conv l p g w p' g' w' : 0<=l<=1 -> 0<=1-p^2+m*g -> 0<=1-p'^2+m*g' -> 0<=1-(l*p+(1-l)*p')^2+m*(l*g+(1-l)*g') /\ l*F p g w+(1-l)*F p' g' w'<=F (l*p+(1-l)*p') (l*g+(1-l)*g') (l*w+(1-l)*w').
Proof. intros Hl H H'. assert (Q: forall x y, (l*x+(1-l)*y)^2<=l*x^2+(1-l)*y^2). { intros x y. assert (0<=l*(1-l)*(x-y)^2) by (apply Rmult_le_pos; [apply Rmult_le_pos; lra|apply pow2_ge_0]). lra. }
 assert (A: l*(1-p^2+m*g)+(1-l)*(1-p'^2+m*g')<=1-(l*p+(1-l)*p')^2+m*(l*g+(1-l)*g')) by (pose proof (Q p p'); lra). assert (A0: 0<=l*(1-p^2+m*g)) by (apply Rmult_le_pos; lra). assert (A1: 0<=(1-l)*(1-p'^2+m*g')) by (apply Rmult_le_pos; lra). split. lra.
 unfold F. pose proof (sqc l _ _ Hl H H') as S. pose proof (sqrt_le_1_alt _ _ A) as S'. fold (V p g) (V p' g') in S. fold (V (l*p+(1-l)*p') (l*g+(1-l)*g')) in S'. pose proof (Q w w') as W. assert (D: 0</(2+m)) by (apply Rinv_0_lt_compat; lra). apply Rmult_le_compat_r with (r := /(2+m)) in W; [|lra]. unfold Rdiv. lra. Qed.
(* borne inferieure pour K *)
Lemma Kpos g w : 0<=w -> 5/2<=g+9/5*w -> 0<K g w.
Proof. intros H H'. unfold K. assert (A: 9/5*w-243/100<=w^2/(2+m)). { apply Rmult_le_reg_r with (2+m). lra. replace (w^2/(2+m)*(2+m)) with (w^2) by (field; lra). pose proof (pow2_ge_0 (w-9/10*(2+m))). assert (0<=(2+m)*(1-m)) by (apply Rmult_le_pos; lra). nra. } lra. Qed.
Lemma K_op g w : K g (-w) = K g w. Proof. unfold K. replace ((-w)^2) with (w^2) by ring. reflexivity. Qed.
Lemma V_op p g : V (-p) g = V p g. Proof. unfold V. replace ((-p)^2) with (p^2) by ring. reflexivity. Qed.
(* premiere partie : du rebond au point N *)
Definition gA s := gB+(g1-gB)*s.
Lemma part1 s : 0<=s<=1 -> 0<1-(p1*s)^2+m*gA s /\ 0<F (p1*s) (gA s) (w1*s) /\ 5/2<=gA s+9/5*(w1*s).
Proof. intro Hs. unfold gA. assert (B1: 0<1-0^2+m*gB) by nra. assert (B2: 0<F 0 gB 0). { unfold F. assert (1<=V 0 gB) by (unfold V; rewrite <- sqrt_1 at 1; apply sqrt_le_1_alt; nra). replace (0^2/(2+m)) with 0 by (field; lra). lra. }
 assert (N2: 0<F p1 g1 w1) by (unfold F,V; lra). destruct (conv s p1 g1 w1 0 gB 0 Hs ltac:(lra) ltac:(lra)) as [_ C2]. replace (p1*s) with (s*p1+(1-s)*0) by ring. replace (w1*s) with (s*w1+(1-s)*0) by ring. replace (gB+(g1-gB)*s) with (s*g1+(1-s)*gB) by ring.
 split. { replace ((s*p1+(1-s)*0)^2) with (s*s*p1^2) by ring. assert (s*s*p1^2<=s*p1^2) by (apply Rmult_le_compat_r; [apply pow2_ge_0|nra]). destruct (Req_dec s 1) as [->|]. lra. assert (0<(1-s)*(1+m*gB)) by (apply Rmult_lt_0_compat; lra). assert (0<=s*(1-p1^2+m*g1)) by (apply Rmult_le_pos; lra). lra. }
 split. { destruct (Req_dec s 1) as [->|]. eapply Rlt_le_trans; [|exact C2]. lra. assert (0<(1-s)*F 0 gB 0) by (apply Rmult_lt_0_compat; lra). assert (0<=s*F p1 g1 w1) by (apply Rmult_le_pos; lra). lra. }
 assert (s*(5/2)<=s*(g1+9/5*w1)) by (apply Rmult_le_compat_l; lra). assert ((1-s)*(5/2)<=(1-s)*gB) by (apply Rmult_le_compat_l; lra). lra. Qed.
(* deuxieme partie : du point N au passage *)
Definition Z1 := sqrt (/K g1 w1^2-/(1+V p1 g1)^2).
Definition gC t := gP+(g1-gP)*t.
Definition k2 t := /sqrt ((/(1+V (p1*t) (gC t)))^2+(Z1*t)^2).
Definition w2 t := sqrt ((2+m)*(8*k2 t+2*eps-gC t)).
Lemma VN : 0<1-p1^2+m*g1. Proof. lra. Qed.
Lemma bonN : bon p1 g1 w1.
Proof. split. lra. pose proof (Kpos g1 w1 ltac:(lra) HL). assert (0<F p1 g1 w1) by (unfold F,V; lra). rewrite F_K in H0. lra. Qed.
Lemma Z1b : 0<=Z1 /\ Z1*Z1 = /K g1 w1^2-/(1+V p1 g1)^2 /\ Z1*Z1<=3.
Proof. pose proof (z2 _ _ _ bonN) as Z. split. apply sqrt_pos. unfold Z1. rewrite sqrt_sqrt by exact Z. split; auto. pose proof (V0 p1 g1). assert (0</(1+V p1 g1)^2) by (apply Rinv_0_lt_compat,pow_lt; lra). assert (Kb: 3/5<=K g1 w1) by (unfold K; lra).
 assert (/K g1 w1^2<=/(3/5)^2) by (apply Rinv_le_contravar; [lra|apply pow_incr; lra]). replace (/(3/5)^2) with (25/9) in H1 by field. lra. Qed.
Lemma part2 t : 0<=t<=1 -> 0<1-(p1*t)^2+m*gC t /\ -1<=gC t<=1 /\ 0<k2 t<=1+V (p1*t) (gC t) /\ 1/2<=k2 t /\ /k2 t^2 = (/(1+V (p1*t) (gC t)))^2+(Z1*t)^2.
Proof. intro Ht. destruct Z1b as [z0 [_ z3]]. unfold gC. assert (P: 0<1+m*gP) by nra. assert (G: -1<=gP+(g1-gP)*t<=1) by nra. assert (A: 0<1-(p1*t)^2+m*(gP+(g1-gP)*t)).
 { replace ((p1*t)^2) with (t*t*p1^2) by ring. assert (t*t*p1^2<=t*p1^2) by (apply Rmult_le_compat_r; [apply pow2_ge_0|nra]). destruct (Req_dec t 1) as [->|]. lra. assert (0<(1-t)*(1+m*gP)) by (apply Rmult_lt_0_compat; lra). assert (0<=t*(1-p1^2+m*g1)) by (apply Rmult_le_pos; lra). lra. }
 split; auto. split; auto. unfold k2,gC. set (v := V (p1*t) (gP+(g1-gP)*t)). assert (v0: 0<=v) by apply V0. set (r := /(1+v)). assert (r0: 0<r) by (apply Rinv_0_lt_compat; lra). assert (r1: r<=1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra).
 set (q := r^2+(Z1*t)^2). assert (q0: r^2<=q) by (unfold q; pose proof (pow2_ge_0 (Z1*t)); lra). assert (r2: 0<r^2) by now apply pow_lt. assert (q4: q<=4). { unfold q. assert (r^2<=1^2) by (apply pow_incr; lra). replace ((Z1*t)^2) with (Z1*Z1*(t*t)) by ring. assert (0<=Z1*Z1) by now apply Rmult_le_pos. assert (t*t<=1) by nra. assert (Z1*Z1*(t*t)<=Z1*Z1*1) by (apply Rmult_le_compat_l; auto). lra. }
 pose proof (sqrt_lt_R0 q ltac:(lra)) as s0. pose proof (sqrt_sqrt q ltac:(lra)) as s2. split. split. now apply Rinv_0_lt_compat. replace (1+v) with (/r) by (unfold r; field; lra). apply Rinv_le_contravar; auto. rewrite <- (sqrt_Rsqr r) by lra. apply sqrt_le_1_alt. unfold Rsqr. lra.
 split. replace (1/2) with (/2) by field. apply Rinv_le_contravar; auto. rewrite <- (sqrt_Rsqr 2) by lra. apply sqrt_le_1_alt. unfold Rsqr. lra. replace ((/sqrt q)^2) with (/(sqrt q*sqrt q)) by (field; lra). rewrite s2. field. lra. Qed.
Lemma part2w t : 0<=t<=1 -> 0<w2 t /\ w2 t*w2 t = (2+m)*(8*k2 t+2*eps-gC t) /\ K (gC t) (w2 t) = k2 t /\ 5/2<=gC t+9/5*w2 t.
Proof. intro Ht. destruct (part2 t Ht) as [_ [G [_ [k5 _]]]]. assert (A: 6<=(2+m)*(8*k2 t+2*eps-gC t)) by nra. assert (B: w2 t*w2 t = (2+m)*(8*k2 t+2*eps-gC t)) by (apply sqrt_sqrt; lra). assert (C: 0<w2 t) by (apply sqrt_lt_R0; lra). split; auto. split; auto. split. unfold K. replace (w2 t^2) with (w2 t*w2 t) by ring. rewrite B. field. lra. nra. Qed.
Lemma w2_1 : w2 1 = w1.
Proof. destruct (part2 1 ltac:(lra)) as [_ [_ [[k0 _] [_ E]]]]. destruct Z1b as [_ [Z2 _]]. pose proof bonN as [_ [K0 _]]. unfold gC in E. replace (gP+(g1-gP)*1) with g1 in E by ring. rewrite Rmult_1_r in E. replace ((Z1*1)^2) with (Z1*Z1) in E by ring. rewrite Z2 in E. assert (E2: /k2 1^2 = /K g1 w1^2). { rewrite E. pose proof (V0 p1 g1). field. split; lra. }
 assert (Ek: k2 1 = K g1 w1). { apply (f_equal Rinv) in E2. rewrite !Rinv_inv in E2. nra. } unfold w2. rewrite Ek. unfold gC. replace ((2+m)*(8*K g1 w1+2*eps-(gP+(g1-gP)*1))) with (w1*w1) by (unfold K; field; lra). apply sqrt_square. lra. Qed.
Lemma gC_1 : gC 1 = g1. Proof. unfold gC. ring. Qed.
End C.
