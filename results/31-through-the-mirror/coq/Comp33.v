(* Le detour complet, quand le motif d'arrivee est la face opposee ou une face voisine : descendre, contourner, remonter. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Topo31 Relie31 Coupe31 Deck31 RotS31 Seg31 Tour31 Cert31 Iso31 Hopf31 Equi31 Ech31 Choc31 Signe31 Forme31 Lagc31 Descente31 Desc31 Pli31 Comp31 Classe31 Lagr33 Choc33 Face33. Open Scope R_scope.
Definition CPG (sg sY:nat->R) (D:Prop) (M:R) := forall dl h r x y, 0<=dl -> 0<=h -> 0<r -> relS x -> relS y -> K1 x = r^2/2 -> K1 y = r^2/2 -> (forall f, (f<3)%nat -> 0<=sg f*nio f x) -> (forall f, (f<3)%nat -> 0<=sY f*nio f y) ->
 aS dl h x y (HCo x+HCo y-ep1*sqrt r+M*(dl/sqrt r+r*sqrt r*(dl*(W2 x+W2 y)+h))) \/ (D /\ aS dl h x (neg y) (HCo x+HCo y-ep1*sqrt r+M*(dl/sqrt r+r*sqrt r*(dl*(W2 x+W2 y)+h)))).
Lemma aS_neg dl h x y c : aS dl h x y c -> aS dl h (neg x) (neg y) c. Proof. apply (aS_isoS neg). apply iso_neg. Qed.
Theorem compG sY (D:Prop) (F G:vec->vec) : isoS F -> isoS G -> (forall z, relS z -> exS (G (F z)) z) -> (forall c z, 0<c -> relS z -> exS (G (echS c z)) (echS c (G z))) -> (forall z e, ns e (F z) = ns e z) ->
 (forall k z, (k<3)%nat -> nio k (F z) = (sY k*s0_ k)*nio k z) -> (forall k z, (k<3)%nat -> nio k (G z) = (sY k*s0_ k)*nio k z) -> CL sY D -> exists M, 0<=M /\ CPG s0_ sY D M.
Proof. intros IF IG GF GE NF HF HG [Mc [M0 K]]. set (mE := sqrt (1/200)). assert (mE0: 0<mE) by (apply sqrt_lt_R0; lra). assert (mE2: mE^2 = 1/200) by (unfold mE; rewrite pow2_sqrt; lra). assert (i0: 0</mE) by now apply Rinv_0_lt_compat. assert (m3: 0<mE^3) by now apply pow_lt.
 exists (2400+2+Mc*(/mE+mE^3)). assert (Mp: 0<=Mc*(/mE+mE^3)) by (apply Rmult_le_pos; lra). split. lra. intros dl h r x y d0 h0 r0 Rx Ry Kx Ky Px Py.
 assert (sr: 0<sqrt r) by now apply sqrt_lt_R0. assert (sr2: sqrt r*sqrt r = r) by (apply sqrt_sqrt; lra). assert (ir: 0</r) by now apply Rinv_0_lt_compat.
 assert (Rgy: relS (F y)) by now apply (proj1 IF). set (x1 := echS (/r) x). set (y1 := echS (/r) (F y)). assert (R1: relS x1) by now apply echS_relS. assert (R2: relS y1) by now apply echS_relS.
 destruct (Us_n _ _ (NF y)) as [Ug [Wg Kg]].
 assert (k1: K1 x1 = 1/2) by (unfold x1; rewrite K1_ech,Kx; field; lra). assert (k2: K1 y1 = 1/2) by (unfold y1; rewrite K1_ech,Kg,Ky; field; lra).
 assert (ssr: 0<=sqrt (/r)) by apply sqrt_pos.
 assert (mf_: forall z, (forall f, (f<3)%nat -> 0<=s0_ f*nio f z) -> mf (echS (/r) z)). { intros z Pz. destruct (echS_nio (/r) z ltac:(lra)) as [a [b c]]. unfold mf. rewrite a,b,c. pose proof (Pz 0%nat ltac:(lia)) as p0. pose proof (Pz 1%nat ltac:(lia)) as p1. pose proof (Pz 2%nat ltac:(lia)) as p2. cbn [s0_ nio] in p0,p1,p2. split; [|split]; [|apply Rmult_le_pos; lra|]; (assert (Z: forall u, u<=0 -> sqrt (/r)*u<=0) by (intros u Hu; assert (0<=sqrt (/r)*-u) by (apply Rmult_le_pos; lra); lra); apply Z; lra). }
 assert (s02: forall k, s0_ k*s0_ k = 1) by (intros [|[|k]]; cbn [s0_]; ring).
 assert (F1: mf x1) by now apply mf_. assert (F2: mf y1). { apply mf_. intros f Hf. rewrite HF by auto. replace (s0_ f*(sY f*s0_ f*nio f y)) with ((s0_ f*s0_ f)*(sY f*nio f y)) by ring. rewrite s02,Rmult_1_l. auto. }
 set (d1 := dl/r). set (h1 := h*r). assert (d10: 0<=d1) by (apply Rmult_le_pos; lra). assert (h10: 0<=h1) by (apply Rmult_le_pos; lra).
 destruct (descente x1 d1 h1 R1 k1 F1 d10 h10) as [E1 [RE1 [p1 [q1 [n1 [i1 C1]]]]]]. destruct (descente y1 d1 h1 R2 k2 F2 d10 h10) as [E2 [RE2 [p2 [q2 [n2 [i2 C2]]]]]].
 assert (r1: rh E1 = mE) by (apply Rsqr_inj; try lra; unfold Rsqr; lra). assert (r2: rh E2 = mE) by (apply Rsqr_inj; try lra; unfold Rsqr; lra).
 assert (N1: forall k, (k<3)%nat -> nio k E1 = mE*s0_ k) by (intros [|[|[|k]]] Hk; [| | |lia]; cbn [nio s0_]; lra). assert (N2: forall k, (k<3)%nat -> nio k E2 = mE*s0_ k) by (intros [|[|[|k]]] Hk; [| | |lia]; cbn [nio s0_]; lra).
 assert (RG2: relS (G E2)) by now apply (proj1 IG). assert (L1: Lg mE s0_ E1) by now split. assert (L2: Lg mE sY (G E2)). { split; auto. intros k Hk. rewrite HG,N2 by auto. replace (sY k*s0_ k*(mE*s0_ k)) with (mE*sY k*(s0_ k*s0_ k)) by ring. rewrite s02. ring. }
 assert (Xi: xi E1 E1 = xi E2 E2). { destruct (xi_n E1 RE1) as [X1 _]. destruct (xi_n E2 RE2) as [X2 _]. assert (S: xi E1 E1^2 = xi E2 E2^2). { rewrite <- !Hopf31.nio. rewrite n1,i1,n2,i2,r1,r2. reflexivity. } apply Rsqr_inj; try lra. unfold Rsqr. lra. }
 assert (XE: 12/100<=xi E1 E1). { destruct (xi_n E1 RE1) as [X0 _]. assert (X2: xi E1 E1^2 = 3/200) by (rewrite <- Hopf31.nio; rewrite n1,i1; lra). apply Rnot_lt_le. intro N. assert (xi E1 E1*xi E1 E1<12/100*(12/100)) by (apply Rmult_le_0_lt_compat; lra). lra. }
 (* la remontee, vue de l'autre cote *)
 apply (aS_rev 1 1 1 o1_ o1_ o1_ _ _ _ _ _ d10 (proj1 RE2)) in C2. apply (aS_isoS G d1 h1) in C2; auto.
 assert (Gy: exS (G y1) (echS (/r) y)). { eapply exS_t. unfold y1. now apply GE. apply echS_ext. now apply GF. }
 assert (Id: forall z, relS z -> exS (echS r (echS (/r) z)) z). { intros z Rz. eapply exS_t. apply echS_echS; auto. replace (r*/r) with 1 by (field; lra). apply echS_1. }
 assert (Fin: forall E3 y3, relS y3 -> aS d1 h1 E1 E3 (kap*(4*xi E1 E1)+Mc*(d1/mE+h1*mE^3)) -> aS d1 h1 E3 (echS (/r) y3) (4*sqrt (Us y1/2)-2*xi E2 E2+400*d1*(3+W2 y1)+h1) -> aS dl h x y3 (HCo x+HCo y-ep1*sqrt r+(2400+2+Mc*(/mE+mE^3))*(dl/sqrt r+r*sqrt r*(dl*(W2 x+W2 y)+h)))).
 { intros E3 y3 Ry3 C3 C5. assert (C4: aS d1 h1 x1 (echS (/r) y3) (4*sqrt (Us x1/2)-2*xi E1 E1+400*d1*(3+W2 x1)+h1+(kap*(4*xi E1 E1)+Mc*(d1/mE+h1*mE^3)+(4*sqrt (Us y1/2)-2*xi E2 E2+400*d1*(3+W2 y1)+h1)))).
   { apply (aS_tr 1 1 1 d1 h1 _ E1 _ _ _ C1). apply (aS_tr 1 1 1 d1 h1 _ E3 _ _ _ C3). exact C5. }
   apply (aS_ech r) in C4; auto. 2: now apply echS_relS. replace (r*d1) with dl in C4 by (unfold d1; field; lra). replace (h1/r) with h in C4 by (unfold h1; field; lra).
   eapply aS_ext; [now apply Id|now apply Id|]. eapply aS_le; [|exact C4]. rewrite <- Xi. unfold x1,y1. rewrite !Us_ech,!W2_ech by auto. rewrite Ug,Wg. unfold HCo. rewrite Kx,Ky.
   assert (Sq: forall u, 0<u -> sqrt r*(4*sqrt (/ /r*u/2)) = 4*sqrt (u*(r^2/2))). { intros u Hu. replace (/ /r*u/2) with (r*(u/2)) by (field; lra). replace (u*(r^2/2)) with (r*(r*(u/2))) by field. rewrite (sqrt_mult r (r*(u/2))); [ring|lra|]. apply Rmult_le_pos; lra. }
   destruct (Us0 x Rx) as [ux [_ wx]]. destruct (Us0 y Ry) as [uy [_ wy]]. rewrite <- (Sq _ ux),<- (Sq _ uy). set (a := 4*sqrt (/ /r*Us x/2)). set (b := 4*sqrt (/ /r*Us y/2)). set (X := xi E1 E1) in *. set (V := W2 x+W2 y).
   replace (/(/r)^2*W2 x) with (r^2*W2 x) by (field; lra). replace (/(/r)^2*W2 y) with (r^2*W2 y) by (field; lra).
   assert (D1: sqrt r*d1 = dl/sqrt r). { unfold d1. rewrite <- sr2 at 2. field. lra. } assert (D2: sqrt r*(d1*r^2) = r*sqrt r*dl) by (unfold d1; field; lra). assert (D3: sqrt r*h1 = r*sqrt r*h) by (unfold h1; ring).
   set (P := dl/sqrt r) in *. set (Qq := r*sqrt r*dl) in *. set (Hh := r*sqrt r*h) in *. assert (P0: 0<=P) by (apply Rmult_le_pos; [auto|left; now apply Rinv_0_lt_compat]). assert (rs: 0<=r*sqrt r) by (apply Rmult_le_pos; lra). assert (Q0: 0<=Qq) by (apply Rmult_le_pos; auto). assert (H0: 0<=Hh) by (apply Rmult_le_pos; auto). assert (V0: 0<=V) by (unfold V; lra). assert (QV: 0<=Qq*V) by (apply Rmult_le_pos; auto).
   replace (sqrt r*(a-2*X+400*d1*(3+r^2*W2 x)+h1+(kap*(4*X)+Mc*(d1/mE+h1*mE^3)+(b-2*X+400*d1*(3+r^2*W2 y)+h1)))) with (sqrt r*a+sqrt r*b-sqrt r*((4-4*kap)*X)+2400*(sqrt r*d1)+400*(sqrt r*(d1*r^2))*V+2*(sqrt r*h1)+Mc*((sqrt r*d1)*/mE+(sqrt r*h1)*mE^3)) by (unfold V; field; lra).
   rewrite D1,D2,D3. replace (r*sqrt r*(dl*V+h)) with (Qq*V+Hh) by (unfold Qq,Hh; ring).
   assert (Z1: ep1*sqrt r<=sqrt r*((4-4*kap)*X)). { rewrite Rmult_comm. apply Rmult_le_compat_l. lra. unfold ep1,kap. lra. }
   assert (Z2: Mc*(P*/mE+Hh*mE^3)<=Mc*(/mE+mE^3)*(P+(Qq*V+Hh))). { rewrite Rmult_assoc. apply Rmult_le_compat_l; auto. assert (0<=/mE*(Qq*V+Hh)) by (apply Rmult_le_pos; lra). assert (0<=mE^3*(P+Qq*V)) by (apply Rmult_le_pos; lra). lra. }
   replace ((2400+2+Mc*(/mE+mE^3))*(P+(Qq*V+Hh))) with (2402*(P+(Qq*V+Hh))+Mc*(/mE+mE^3)*(P+(Qq*V+Hh))) by ring. lra. }
 destruct (K d1 h1 mE E1 (G E2) d10 h10 mE0 L1 L2) as [C3|[HD C3]].
 - left. apply (Fin (G E2) y Ry C3). eapply aS_ext; [apply exS_r|exact Gy|exact C2].
 - right. split; auto. apply (Fin (neg (G E2)) (neg y)); auto. now apply neg_relS. eapply aS_ext; [apply exS_r| |apply aS_neg; exact C2]. eapply exS_t. apply neg_ext. exact Gy. apply exS_s. now apply neg_ech. Qed.
(* les deux cas : la face opposee, les faces voisines *)
Definition ao (z:vec) : vec := mi (gm 0 1 z).
Lemma iso_ao : isoS ao. Proof. apply (isoS_c mi (gm 0 1)). apply iso_mi. apply iso_gm; [lia|ring]. Qed.
Lemma ao_an z : relS z -> exS (ao (an z)) z.
Proof. intro R. unfold ao,an. destruct iso_mi as [_ [_ [_ [Me _]]]]. eapply exS_t. apply Me. apply gm_inv; [lia|ring]. apply mi_mi. Qed.
Lemma ao_nio k z : (k<3)%nat -> nio k (ao z) = -nio k z.
Proof. intro Hk. unfold ao. destruct (mi_nio (gm 0 1 z)) as [a [b c]]. destruct (gm_nio 0 z ltac:(lia)) as [a' [b' c']]. destruct k as [|[|[|k]]]; [| | |lia]; cbn [nio]; rewrite ?a,?b,?c,?a',?b',?c'; ring. Qed.
Lemma mi_echS c z : 0<c -> relS z -> exS (mi (echS c z)) (echS c (mi z)).
Proof. intros Hc R. apply relS_w. apply mi_relS. now apply echS_relS. apply echS_relS; auto. now apply mi_relS. unfold exw. destruct (mi_w (echS c z)) as [-> [-> [-> ->]]]. destruct (echS_w c (mi z)) as [-> [-> [-> ->]]]. destruct (echS_w c z) as [-> [-> [-> ->]]]. destruct (mi_w z) as [-> [-> [-> ->]]]. repeat split; ring. Qed.
Lemma s0s k : s0_ k*s0_ k = 1. Proof. destruct k as [|[|k]]; cbn [s0_]; ring. Qed.
Theorem comp0a : exists M, 0<=M /\ CPG s0_ (fun k => -s0_ k) False M.
Proof. apply (compG _ _ an ao). apply iso_an. apply iso_ao. apply ao_an.
 - intros c z Hc R. unfold ao. destruct iso_mi as [_ [_ [_ [Me _]]]]. eapply exS_t. apply Me. apply exS_s. apply echS_gm; auto. ring. apply mi_echS; auto. apply gm_relS; auto. ring.
 - intros z e. unfold an. rewrite gm_ns by lia. apply mi_n.
 - intros k z Hk. rewrite an_nio by auto. replace (-s0_ k*s0_ k) with (-(s0_ k*s0_ k)) by ring. rewrite s0s. ring.
 - intros k z Hk. rewrite ao_nio by auto. replace (-s0_ k*s0_ k) with (-(s0_ k*s0_ k)) by ring. rewrite s0s. ring.
 - exact CLa. Qed.
Lemma flip_s f k s : flip f s k = (if Nat.eqb f k then -1 else 1)*s k. Proof. unfold flip. destruct (Nat.eqb f k); ring. Qed.
Theorem comp0v f : (f<3)%nat -> exists M, 0<=M /\ CPG s0_ (flip f s0_) True M.
Proof. intro Hf. apply (compG _ _ (ref f) (ref f)); try apply ref_iso. apply ref_ref.
 - intros c z Hc R. apply relS_w. apply (proj1 (ref_iso f)). now apply echS_relS. apply echS_relS; auto. now apply (proj1 (ref_iso f)). unfold exw. destruct (ref_w f (echS c z) Hf) as [-> [-> [-> ->]]]. destruct (echS_w c (ref f z)) as [-> [-> [-> ->]]]. destruct (ref_w f z Hf) as [-> [-> [-> ->]]]. destruct (echS_w c z) as [-> [-> [-> ->]]]. destruct f as [|[|[|f]]]; [| | |lia]; repeat split; ring.
 - intros z e. apply ref_n.
 - intros k z Hk. rewrite ref_nio by auto. rewrite flip_s. replace ((if Nat.eqb f k then -1 else 1)*s0_ k*s0_ k) with ((if Nat.eqb f k then -1 else 1)*(s0_ k*s0_ k)) by ring. rewrite s0s. destruct (Nat.eqb f k); ring.
 - intros k z Hk. rewrite ref_nio by auto. rewrite flip_s. replace ((if Nat.eqb f k then -1 else 1)*s0_ k*s0_ k) with ((if Nat.eqb f k then -1 else 1)*(s0_ k*s0_ k)) by ring. rewrite s0s. destruct (Nat.eqb f k); ring.
 - now apply CLv. Qed.
(* tous les motifs de depart, par les reflexions *)
Lemma CPG_ext sg sg' sY sY' D M : (forall f, (f<3)%nat -> sg f = sg' f) -> (forall f, (f<3)%nat -> sY f = sY' f) -> CPG sg sY D M -> CPG sg' sY' D M.
Proof. intros H H' K dl h r x y d0 h0 r0 Rx Ry Kx Ky Px Py. apply K; auto. intros f Hf. rewrite H by auto. auto. intros f Hf. rewrite H' by auto. auto. Qed.
Lemma CPG_flip f sg sY D M : (f<3)%nat -> CPG sg sY D M -> CPG (flip f sg) (flip f sY) D M.
Proof. intros Hf K dl h r x y d0 h0 r0 Rx Ry Kx Ky Px Py. pose proof (ref_iso f) as I. destruct (Us_n (ref f x) x (ref_n f x)) as [Ux [Wx Kx']]. destruct (Us_n (ref f y) y (ref_n f y)) as [Uy [Wy Ky']].
 assert (E: HCo (ref f x) = HCo x /\ HCo (ref f y) = HCo y) by (unfold HCo; now rewrite Ux,Uy,Kx',Ky'). destruct E as [E1 E2].
 assert (Q := K dl h r (ref f x) (ref f y) d0 h0 r0 (proj1 I x Rx) (proj1 I y Ry) ltac:(now rewrite Kx') ltac:(now rewrite Ky')). rewrite E1,E2,Wx,Wy in Q.
 destruct Q as [Q|[HD Q]].
 - intros k Hk. rewrite ref_nio by auto. specialize (Px k Hk). unfold flip in Px. destruct (Nat.eqb f k); lra.
 - intros k Hk. rewrite ref_nio by auto. specialize (Py k Hk). unfold flip in Py. destruct (Nat.eqb f k); lra.
 - left. apply (aS_isoS (ref f)) in Q; auto. eapply aS_ext; [| |exact Q]; now apply ref_ref.
 - right. split; auto. apply (aS_isoS (ref f)) in Q; auto. eapply aS_ext; [| |exact Q]. now apply ref_ref. eapply exS_t. apply neg_ref; auto. now apply (proj1 I). apply neg_ext. now apply ref_ref. Qed.
Lemma touts (H:nat->nat->Prop) (P:(nat->R)->Prop) : (forall s s', (forall f, (f<3)%nat -> s f = s' f) -> P s -> P s') -> (forall f s, (f<3)%nat -> P s -> P (flip f s)) -> P s0_ -> forall sg, (forall f, (f<3)%nat -> pm (sg f)) -> P sg.
Proof. intros Ex Fl P0 sg Hs. pose proof (Hs 0%nat ltac:(lia)) as h0. pose proof (Hs 1%nat ltac:(lia)) as h1. pose proof (Hs 2%nat ltac:(lia)) as h2.
 assert (Bx: forall f, pm (sg f) -> exists b:bool, (if b then -s0_ f else s0_ f) = sg f). { intros f [E|E]; rewrite E; destruct f as [|[|f]]; cbn [s0_]; first [exists true; ring|exists false; ring]. }
 destruct (Bx _ h0) as [b0 e0]. destruct (Bx _ h1) as [b1 e1]. destruct (Bx _ h2) as [b2 e2].
 apply (Ex ((if b2 then flip 2 else fun u => u) ((if b1 then flip 1 else fun u => u) ((if b0 then flip 0 else fun u => u) s0_)))).
 - intros [|[|[|f]]] Hf; try lia; [rewrite <- e0|rewrite <- e1|rewrite <- e2]; destruct b0,b1,b2; reflexivity.
 - destruct b0,b1,b2; repeat (first [exact P0|apply Fl; [lia|]]). Qed.
Theorem compa : exists M, 0<=M /\ forall sg, (forall f, (f<3)%nat -> pm (sg f)) -> CPG sg (fun k => -sg k) False M.
Proof. destruct comp0a as [M [M0 K]]. exists M. split; auto. apply (touts (fun _ _ => True) (fun s => CPG s (fun k => -s k) False M)); auto.
 - intros s s' E. apply CPG_ext; auto. intros f Hf. now rewrite E.
 - intros f s Hf Q. apply (CPG_flip f) in Q; auto. eapply CPG_ext; [| |exact Q]; intros k Hk; auto. unfold flip. destruct (Nat.eqb f k); ring. Qed.
Theorem compv f : (f<3)%nat -> exists M, 0<=M /\ forall sg, (forall f, (f<3)%nat -> pm (sg f)) -> CPG sg (flip f sg) True M.
Proof. intro Hf. destruct (comp0v f Hf) as [M [M0 K]]. exists M. split; auto. apply (touts (fun _ _ => True) (fun s => CPG s (flip f s) True M)); auto.
 - intros s s' E. apply CPG_ext; auto. intros g Hg. unfold flip. rewrite E by auto. reflexivity.
 - intros g s Hg Q. apply (CPG_flip g) in Q; auto. eapply CPG_ext; [| |exact Q]; intros k Hk; auto. unfold flip. destruct (Nat.eqb f k),(Nat.eqb g k); ring. Qed.
