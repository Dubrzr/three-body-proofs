(* Le detour complet : descendre, contourner, remonter.  Il coute moins que d'aller au choc et d'en revenir. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Topo31 Relie31 Coupe31 Deck31 RotS31 Seg31 Tour31 Cert31 Iso31 Hopf31 Equi31 Ech31 Choc31 Signe31 Forme31 Lagc31 Descente31 Desc31 Pli31. Open Scope R_scope.
Definition HCo (x:vec) := 4*sqrt (Us x*K1 x).
Lemma o1_ : 0<1. Proof. lra. Qed.
Lemma echS_echS a b z : 0<a -> 0<b -> relS z -> exS (echS a (echS b z)) (echS (a*b) z).
Proof. intros Ha Hb Rz. apply relS_w. apply echS_relS; auto. now apply echS_relS. apply echS_relS; auto. now apply Rmult_lt_0_compat. unfold exw. destruct (echS_w a (echS b z)) as [-> [-> [-> ->]]]. destruct (echS_w b z) as [-> [-> [-> ->]]]. destruct (echS_w (a*b) z) as [-> [-> [-> ->]]]. rewrite (sqrt_mult a b) by lra. rewrite sqrt_mult by apply sqrt_pos. repeat split; ring. Qed.
Lemma echS_gm c e s z : 0<c -> (e<3)%nat -> s*s = 1 -> relS z -> exS (echS c (gm e s z)) (gm e s (echS c z)).
Proof. intros Hc He s2 Rz. apply relS_w. apply echS_relS; auto. now apply gm_relS. apply gm_relS; auto. now apply echS_relS. unfold exw. destruct (echS_w c (gm e s z)) as [-> [-> [-> ->]]]. destruct (gm_w e s z He) as [-> [-> [-> ->]]]. destruct (gm_w e s (echS c z) He) as [-> [-> [-> ->]]]. destruct (echS_w c z) as [-> [-> [-> ->]]]. destruct e as [|[|e]]; repeat split; ring. Qed.
Lemma ns_pos e z : (e<3)%nat -> relS z -> 0<ns e z. Proof. intros He [Rz _]. now destruct (Rz e He) as [_ [_ H]]. Qed.
Lemma Us_ech c z : 0<c -> relS z -> Us (echS c z) = /c*Us z. Proof. intros Hc Rz. unfold Us,t3. rewrite !echS_n by (auto; lia). pose proof (ns_pos 0 z ltac:(lia) Rz). pose proof (ns_pos 1 z ltac:(lia) Rz). pose proof (ns_pos 2 z ltac:(lia) Rz). field. repeat split; lra. Qed.
Lemma W2_ech c z : 0<c -> relS z -> W2 (echS c z) = /c^2*W2 z. Proof. intros Hc Rz. unfold W2,t3. rewrite !echS_n by (auto; lia). pose proof (ns_pos 0 z ltac:(lia) Rz). pose proof (ns_pos 1 z ltac:(lia) Rz). pose proof (ns_pos 2 z ltac:(lia) Rz). field. repeat split; lra. Qed.
Lemma K1_ech c z : K1 (echS c z) = c^2*K1 z. Proof. rewrite !K1_e. unfold echS. field. Qed.
Lemma Us_n x y : (forall e, ns e x = ns e y) -> Us x = Us y /\ W2 x = W2 y /\ K1 x = K1 y. Proof. intro H. unfold Us,W2,t3. rewrite !K1_ns,!H. auto. Qed.
Lemma Us0 z : relS z -> 0<Us z /\ 0<K1 z /\ 0<W2 z.
Proof. intro Rz. pose proof (ns_pos 0 z ltac:(lia) Rz) as a. pose proof (ns_pos 1 z ltac:(lia) Rz) as b. pose proof (ns_pos 2 z ltac:(lia) Rz) as c. assert (I: forall u, 0<u -> 0</u) by (intros; now apply Rinv_0_lt_compat). assert (P: forall u, 0<u -> 0<u^2) by (intros; now apply pow_lt). unfold Us,W2,t3. rewrite K1_ns. pose proof (I _ a). pose proof (I _ b). pose proof (I _ c). pose proof (I _ (P _ a)). pose proof (I _ (P _ b)). pose proof (I _ (P _ c)). pose proof (P _ a). pose proof (P _ b). pose proof (P _ c). lra. Qed.
Definition ep1 := 2/10000.
Definition eps (e k:nat) := if Nat.eqb (e+k) 2 then 1 else -1.
Definition CP (e:nat) (sg:nat->R) (M:R) := forall dl h r x y, 0<=dl -> 0<=h -> 0<r -> relS x -> relS y -> K1 x = r^2/2 -> K1 y = r^2/2 -> (forall f, (f<3)%nat -> 0<=sg f*nio f x) -> (forall f, (f<3)%nat -> 0<=eps e f*sg f*nio f y) ->
 atteintS 1 1 1 dl h x y (HCo x+HCo y-ep1*sqrt r+M*(dl/sqrt r+r*sqrt r*(dl*(W2 x+W2 y)+h))).
Definition s0_ (f:nat) := match f with 1%nat => 1 | _ => -1 end.
Theorem comp0 e : (e<3)%nat -> exists M, 0<=M /\ CP e s0_ M.
Proof. intro He. destruct (choc_L e He) as [Mc [M0 K]]. set (mE := sqrt (1/200)). assert (mE0: 0<mE) by (apply sqrt_lt_R0; lra). assert (mE2: mE^2 = 1/200) by (unfold mE; rewrite pow2_sqrt; lra). assert (i0: 0</mE) by now apply Rinv_0_lt_compat. assert (m3: 0<mE^3) by now apply pow_lt.
 exists (2400+2+Mc*(/mE+mE^3)). assert (Mp: 0<=Mc*(/mE+mE^3)) by (apply Rmult_le_pos; lra). split. lra. intros dl h r x y d0 h0 r0 Rx Ry Kx Ky Px Py.
 assert (sr: 0<sqrt r) by now apply sqrt_lt_R0. assert (sr2: sqrt r*sqrt r = r) by (apply sqrt_sqrt; lra). assert (ir: 0</r) by now apply Rinv_0_lt_compat.
 set (x1 := echS (/r) x). set (y1 := echS (/r) (gm e 1 y)). assert (Rgy: relS (gm e 1 y)) by (apply gm_relS; auto; ring). assert (R1: relS x1) by now apply echS_relS. assert (R2: relS y1) by now apply echS_relS.
 assert (Ng: forall f, ns f (gm e 1 y) = ns f y) by (intro f; now apply gm_ns). destruct (Us_n _ _ Ng) as [Ug [Wg Kg]].
 assert (k1: K1 x1 = 1/2) by (unfold x1; rewrite K1_ech,Kx; field; lra). assert (k2: K1 y1 = 1/2) by (unfold y1; rewrite K1_ech,Kg,Ky; field; lra).
 assert (ssr: 0<=sqrt (/r)) by apply sqrt_pos.
 assert (F1: mf x1). { destruct (echS_nio (/r) x ltac:(lra)) as [a [b c]]. unfold mf,x1. rewrite a,b,c. pose proof (Px 0%nat ltac:(lia)) as p0. pose proof (Px 1%nat ltac:(lia)) as p1. pose proof (Px 2%nat ltac:(lia)) as p2. cbn [s0_ nio] in p0,p1,p2. split; [|split]; [|apply Rmult_le_pos; lra|]; (assert (Z: forall u, u<=0 -> sqrt (/r)*u<=0) by (intros u Hu; assert (0<=sqrt (/r)*-u) by (apply Rmult_le_pos; lra); lra); apply Z; lra). }
 assert (F2: mf y1). { destruct (echS_nio (/r) (gm e 1 y) ltac:(lra)) as [a [b c]]. unfold mf,y1. rewrite a,b,c. destruct (gm_nio e y He) as [-> [-> ->]]. pose proof (Py 0%nat ltac:(lia)) as p0. pose proof (Py 1%nat ltac:(lia)) as p1. pose proof (Py 2%nat ltac:(lia)) as p2. assert (Z: forall u, u<=0 -> sqrt (/r)*u<=0) by (intros u Hu; assert (0<=sqrt (/r)*-u) by (apply Rmult_le_pos; lra); lra).
   destruct e as [|[|[|e]]]; [| | |lia]; unfold eps in p0,p1,p2; cbn [Nat.eqb Nat.add s0_ nio] in p0,p1,p2; (split; [|split]; [apply Z; lra|apply Rmult_le_pos; lra|apply Z; lra]). }
 set (d1 := dl/r). set (h1 := h*r). assert (d10: 0<=d1) by (apply Rmult_le_pos; lra). assert (h10: 0<=h1) by (apply Rmult_le_pos; lra).
 destruct (descente x1 d1 h1 R1 k1 F1 d10 h10) as [E1 [RE1 [p1 [q1 [n1 [i1 C1]]]]]]. destruct (descente y1 d1 h1 R2 k2 F2 d10 h10) as [E2 [RE2 [p2 [q2 [n2 [i2 C2]]]]]].
 assert (r1: rh E1 = mE) by (apply Rsqr_inj; try lra; unfold Rsqr; lra). assert (r2: rh E2 = mE) by (apply Rsqr_inj; try lra; unfold Rsqr; lra).
 destruct (hopf E2 E1 RE2 RE1) as [psi Ep]. lra. lra. lra.
 pose proof (K d1 h1 1 psi mE E1 d10 h10 (or_introl eq_refl) RE1 mE0 ltac:(lra) r1 ltac:(lra)) as C3.
 assert (Xi: xi E1 E1 = xi E2 E2). { rewrite (xi_ext E2 E2 (rotS psi E1) (rotS psi E1) (proj2 Ep) (proj2 Ep)). now rewrite rotS_xi. } assert (XE: 12/100<=xi E1 E1). { destruct (xi_n E1 RE1) as [X0 _]. assert (X2: xi E1 E1^2 = 3/200) by (rewrite <- Hopf31.nio; rewrite n1,i1; lra). apply Rnot_lt_le. intro N. assert (xi E1 E1*xi E1 E1<12/100*(12/100)) by (apply Rmult_le_0_lt_compat; lra). lra. }
 apply (aS_rev 1 1 1 o1_ o1_ o1_ _ _ _ _ _ d10 (proj1 RE2)) in C2. apply (aS_isoS (gm e 1) d1 h1) in C2. 2:{ apply iso_gm; auto. ring. }
 assert (C4: atteintS 1 1 1 d1 h1 x1 (echS (/r) y) (4*sqrt (Us x1/2)-2*xi E1 E1+400*d1*(3+W2 x1)+h1+(kap*(4*xi E1 E1)+Mc*(d1/mE+h1*mE^3)+(4*sqrt (Us y1/2)-2*xi E2 E2+400*d1*(3+W2 y1)+h1)))).
 { apply (aS_tr 1 1 1 d1 h1 _ E1 _ _ _ C1). apply (aS_tr 1 1 1 d1 h1 _ (gm e 1 (rotS psi E1)) _ _ _ C3). eapply aS_ext; [| |exact C2]. apply gm_ext; auto. eapply exS_t. apply exS_s. apply echS_gm; auto. ring. unfold y1. apply echS_ext. apply gm_inv; auto. ring. }
 apply (aS_ech r) in C4; auto. 2: now apply echS_relS. replace (r*d1) with dl in C4 by (unfold d1; field; lra). replace (h1/r) with h in C4 by (unfold h1; field; lra).
 assert (Id: forall z, relS z -> exS (echS r (echS (/r) z)) z). { intros z Rz. eapply exS_t. apply echS_echS; auto. replace (r*/r) with 1 by (field; lra). apply echS_1. }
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
 replace ((2400+2+Mc*(/mE+mE^3))*(P+(Qq*V+Hh))) with (2402*(P+(Qq*V+Hh))+Mc*(/mE+mE^3)*(P+(Qq*V+Hh))) by ring. lra. Qed.
(* toutes les faces, par les reflexions *)
Lemma ref_ref f z : relS z -> exS (ref f (ref f z)) z.
Proof. intro Rz. apply relS_w; auto. apply (proj1 (ref_iso f)). now apply (proj1 (ref_iso f)). unfold exw. destruct f as [|[|f]]; cbn [ref].
 - destruct (gm_w 1 1 (mi (gm 1 1 (mi z))) ltac:(lia)) as [-> [-> [-> ->]]]. destruct (mi_w (gm 1 1 (mi z))) as [-> [-> [-> ->]]]. destruct (gm_w 1 1 (mi z) ltac:(lia)) as [-> [-> [-> ->]]]. destruct (mi_w z) as [-> [-> [-> ->]]]. repeat split; ring.
 - destruct (gm_w 2 1 (mi (gm 2 1 (mi z))) ltac:(lia)) as [-> [-> [-> ->]]]. destruct (mi_w (gm 2 1 (mi z))) as [-> [-> [-> ->]]]. destruct (gm_w 2 1 (mi z) ltac:(lia)) as [-> [-> [-> ->]]]. destruct (mi_w z) as [-> [-> [-> ->]]]. repeat split; ring.
 - destruct (mi_w (mi z)) as [-> [-> [-> ->]]]. destruct (mi_w z) as [-> [-> [-> ->]]]. repeat split; ring. Qed.
Lemma CP_ext e sg sg' M : (forall f, (f<3)%nat -> sg f = sg' f) -> CP e sg M -> CP e sg' M.
Proof. intros H K dl h r x y d0 h0 r0 Rx Ry Kx Ky Px Py. apply K; auto. intros f Hf. rewrite H by auto. auto. intros f Hf. rewrite H by auto. auto. Qed.
Definition flip (f:nat) (sg:nat->R) (k:nat) := if Nat.eqb f k then -sg k else sg k.
Lemma CP_flip e f sg M : (f<3)%nat -> CP e sg M -> CP e (flip f sg) M.
Proof. intros Hf K dl h r x y d0 h0 r0 Rx Ry Kx Ky Px Py. pose proof (ref_iso f) as I. destruct (Us_n (ref f x) x (ref_n f x)) as [Ux [Wx Kx']]. destruct (Us_n (ref f y) y (ref_n f y)) as [Uy [Wy Ky']].
 assert (Q: atteintS 1 1 1 dl h (ref f x) (ref f y) (HCo x+HCo y-ep1*sqrt r+M*(dl/sqrt r+r*sqrt r*(dl*(W2 x+W2 y)+h)))).
 { assert (E: HCo (ref f x) = HCo x /\ HCo (ref f y) = HCo y) by (unfold HCo; now rewrite Ux,Uy,Kx',Ky'). destruct E as [<- <-]. rewrite <- Wx,<- Wy. apply K; auto.
   - now apply (proj1 I). - now apply (proj1 I). - now rewrite Kx'. - now rewrite Ky'.
   - intros k Hk. rewrite ref_nio by auto. specialize (Px k Hk). unfold flip in Px. destruct (Nat.eqb f k); lra.
   - intros k Hk. rewrite ref_nio by auto. specialize (Py k Hk). unfold flip in Py. destruct (Nat.eqb f k); lra. }
 apply (aS_isoS (ref f)) in Q; auto. eapply aS_ext; [| |exact Q]; now apply ref_ref. Qed.
Theorem comp e : (e<3)%nat -> exists M, 0<=M /\ forall sg, (forall f, (f<3)%nat -> pm (sg f)) -> CP e sg M.
Proof. intro He. destruct (comp0 e He) as [M [M0 K]]. exists M. split; auto. intros sg H. pose proof (H 0%nat ltac:(lia)) as h0. pose proof (H 1%nat ltac:(lia)) as h1. pose proof (H 2%nat ltac:(lia)) as h2.
 assert (A: forall sg', CP e sg' M -> CP e (flip 0 sg') M) by (intros; apply CP_flip; auto; lia). assert (B: forall sg', CP e sg' M -> CP e (flip 1 sg') M) by (intros; apply CP_flip; auto; lia). assert (C: forall sg', CP e sg' M -> CP e (flip 2 sg') M) by (intros; apply CP_flip; auto; lia).
 assert (T: forall b0 b1 b2:bool, CP e (fun k => let s := s0_ in (if b2 then flip 2 else fun u => u) ((if b1 then flip 1 else fun u => u) ((if b0 then flip 0 else fun u => u) s)) k) M).
 { intros b0 b1 b2. cbv zeta. destruct b0,b1,b2; repeat (first [exact K|apply C|apply B|apply A]). }
 assert (W: exists b0 b1 b2:bool, forall f, (f<3)%nat -> (if b2 then flip 2 else fun u => u) ((if b1 then flip 1 else fun u => u) ((if b0 then flip 0 else fun u => u) s0_)) f = sg f).
 { assert (Bx: forall f, pm (sg f) -> exists b:bool, (if b then -s0_ f else s0_ f) = sg f). { intros f [E|E]; rewrite E; destruct f as [|[|f]]; cbn [s0_]; first [exists true; ring|exists false; ring]. }
   destruct (Bx _ h0) as [b0 e0]. destruct (Bx _ h1) as [b1 e1]. destruct (Bx _ h2) as [b2 e2]. exists b0,b1,b2. intros [|[|[|f]]] Hf; try lia; [rewrite <- e0|rewrite <- e1|rewrite <- e2]; destruct b0,b1,b2; reflexivity. }
 destruct W as [b0 [b1 [b2 W]]]. exact (CP_ext e _ sg M W (T b0 b1 b2)). Qed.
