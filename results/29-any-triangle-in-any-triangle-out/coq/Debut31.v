(* Les vitesses de depart et d'arrivee : pour n grand, jusqu'au temps n/2, le chemin minimal de la classe suit le mouvement libre qui arrive avec la vitesse -XA ; de meme a la fin. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Flot30 Conv30 Etat30 Rot30 Donnee30 Taille30 Triple30 Choix30 Coer30 Spin31 Exis31 Conc31 Rel31 Coupe31 Deck31 Traverse31 Topo31 Lisse31 Relie31 Tour31 Cert31 Iso31 Hopf31 Forme31 Desc31 Pli31 Choc31 Comp31 Mini31 Suite31 Evene31. Open Scope R_scope.
Lemma cs_K x y : (Q1 x y)^2<=4*K1 x*K1 y.
Proof. destruct (Req_dec (K1 y) 0) as [Z|N].
 - assert (Y: forall i, (i<4)%nat -> y i = 0). { rewrite K1_e in Z. pose proof (pow2_ge_0 (y 0%nat)). pose proof (pow2_ge_0 (y 1%nat)). pose proof (pow2_ge_0 (y 2%nat)). pose proof (pow2_ge_0 (y 3%nat)). pose proof (pow2_ge_0 (y 0%nat-y 2%nat)). pose proof (pow2_ge_0 (y 1%nat-y 3%nat)). assert (V: forall a, a^2 = 0 -> a = 0) by (intros a Ha; apply Rsqr_0_uniq; unfold Rsqr; lra). apply q4; apply V; lra. }
   rewrite Z,Q1_e,!Y by lia. right. field.
 - pose proof (Kq0 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 y) as y0. pose proof (Kq0 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 (fun i => x i+-(Q1 x y/(2*K1 y))*y i)) as k. rewrite (Kq_lin 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 x y (-(Q1 x y/(2*K1 y))) _ (fun i Hi => eq_refl)) in k. replace (K1 x+-(Q1 x y/(2*K1 y))*Q1 x y+(-(Q1 x y/(2*K1 y)))^2*K1 y) with (K1 x-Q1 x y^2/(4*K1 y)) in k by (field; lra). assert (k2: Q1 x y^2/(4*K1 y)<=K1 x) by lra. apply (Rmult_le_compat_r (4*K1 y)) in k2; [|lra]. replace (Q1 x y^2/(4*K1 y)*(4*K1 y)) with (Q1 x y^2) in k2 by (field; lra). lra. Qed.
(* un multiple negatif de l^2 et un multiple positif de l'^2 ne se compensent pas quand l et l' sont dans un meme demi-plan *)
Lemma pas_compense a b c' d c s : 0<a*c'+b*d -> 0<=c -> 0<=s -> s^2*(a*c'+b*d)^4<=((a^2+b^2)^2)*((c*(a^2-b^2)+s*(c'^2-d^2))^2+(c*(2*a*b)+s*(2*c'*d))^2).
Proof. intros P Hc Hs. set (p := a*c'+b*d) in *. set (k := a*d-b*c'). set (N := a^2+b^2). replace (N^2*((c*(a^2-b^2)+s*(c'^2-d^2))^2+(c*(2*a*b)+s*(2*c'*d))^2)) with ((c*N^2+s*(p^2-k^2))^2+4*s^2*(p^2*k^2)) by (unfold N,p,k; ring).
 assert (N2: 0<=c*N^2) by (apply Rmult_le_pos; [auto|apply pow2_ge_0]). assert (p2: 0<=p^2) by apply pow2_ge_0. assert (k2: 0<=k^2) by apply pow2_ge_0. assert (s2: 0<=s^2) by apply pow2_ge_0. replace (p^4) with (p^2*p^2) by ring. destruct (Rle_dec (k^2) (p^2)) as [L|L].
 - assert (Q: (s*(p^2-k^2))^2<=(c*N^2+s*(p^2-k^2))^2) by (apply pow_incr; split; [apply Rmult_le_pos; lra|lra]). replace ((s*(p^2-k^2))^2) with (s^2*(p^2-k^2)^2) in Q by ring. assert (s^2*(p^2*p^2)<=s^2*((p^2-k^2)^2+4*(p^2*k^2))); [|lra]. apply Rmult_le_compat_l; auto. replace ((p^2-k^2)^2+4*(p^2*k^2)) with ((p^2+k^2)*(p^2+k^2)) by ring. apply Rmult_le_compat; lra.
 - pose proof (pow2_ge_0 (c*N^2+s*(p^2-k^2))). assert (pk: p^2*p^2<=p^2*k^2) by (apply Rmult_le_compat_l; lra). assert (s^2*(p^2*p^2)<=s^2*(p^2*k^2)) by (apply Rmult_le_compat_l; auto). assert (0<=s^2*(p^2*k^2)) by (apply Rmult_le_pos; [auto|now apply Rmult_le_pos]). lra. Qed.
Section Z.
Variables XA XB : vec. Variable ep : R. Hypotheses (RA : relS XA) (RB : relS XB) (ep2 : ep*ep = 1) (epa : 0<ep*aire XA XB) (EK : K1 XB = K1 XA).
Notation Dd := (Dd XA XB). Notation r0 := (r0 XA XB ep). Notation coupe := (coupe XA XB ep). Notation nD := (nD XA XB).
Variable ref : vec. Hypotheses (Rf : relS ref) (Ef : ext4 ref r0).
Notation bon := (bon XA XB ref). Notation Gz := (Gz ref). Notation Can := (Can ref). Notation Ev := (Ev XA XB ep).
Lemma KD : 0<K1 Dd /\ Q1 Dd XA = K1 Dd /\ Q1 Dd XB = K1 Dd.
Proof. assert (P: 0<K1 Dd). { destruct (Kq0 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 Dd) as [L|E]; auto. exfalso. symmetry in E. pose proof (cs_K Dd Dd) as c. assert (Y: forall i, (i<4)%nat -> Dd i = 0). { rewrite K1_e in E. pose proof (pow2_ge_0 (Dd 0%nat)). pose proof (pow2_ge_0 (Dd 1%nat)). pose proof (pow2_ge_0 (Dd 2%nat)). pose proof (pow2_ge_0 (Dd 3%nat)). pose proof (pow2_ge_0 (Dd 0%nat-Dd 2%nat)). pose proof (pow2_ge_0 (Dd 1%nat-Dd 3%nat)). assert (V: forall a, a^2 = 0 -> a = 0) by (intros a Ha; apply Rsqr_0_uniq; unfold Rsqr; lra). apply q4; apply V; lra. } unfold aire in epa. rewrite !Y in epa by lia. lra. }
 split; auto. assert (E: K1 Dd = K1 XA+Q1 XA XB+K1 XB) by (unfold Coupe31.Dd; rewrite !K1_e,Q1_e; field). assert (E1: Q1 Dd XA = 2*K1 XA+Q1 XA XB) by (unfold Coupe31.Dd; rewrite !K1_e,!Q1_e; field). assert (E2: Q1 Dd XB = 2*K1 XB+Q1 XA XB) by (unfold Coupe31.Dd; rewrite !K1_e,!Q1_e; field). split; lra. Qed.
(* les evenements sont loin du mouvement libre *)
Lemma loinEv x : relS x -> 0<Q1 Dd x -> (forall e, (e<3)%nat -> 0<dt e ref x) -> exists dE, 0<dE /\ forall q s, Ev q -> 0<=s -> dE*s^2<=K1 (fun i => q i-s*x i).
Proof. intros Rx Hq Hd. destruct KD as [K0 _]. set (g := fun e => dt e ref x^4/ns e ref^2/6). assert (g0: forall e, (e<3)%nat -> 0<g e). { intros e He. unfold g. pose proof (Hd e He). pose proof (proj2 (proj2 (proj1 Rf e He))) as n. apply Rdiv_lt_0_compat; [|lra]. apply Rdiv_lt_0_compat; now apply pow_lt. }
 destruct (min3 g) as [gm [gm1 [gm2 _]]]. assert (gm0: 0<gm) by (now apply gm2). set (d0 := Q1 Dd x^2/(4*K1 Dd)). assert (d00: 0<d0) by (apply Rdiv_lt_0_compat; [now apply pow_lt|lra]). exists (Rmin gm d0). split. now apply Rmin_glb_lt. pose proof (Rmin_l gm d0) as l1_. pose proof (Rmin_r gm d0) as l2_.
 intros q s [Hev|[e [He [c [c0 [e1 e2]]]]]] Hs; pose proof (pow2_ge_0 s) as ss2.
 - apply Rle_trans with (d0*s^2). apply Rmult_le_compat_r; auto. pose proof (cs_K Dd (fun i => q i-s*x i)) as c. assert (E: Q1 Dd (fun i => q i-s*x i) = Q1 Dd q-s*Q1 Dd x) by (rewrite !Q1_e; field). rewrite E in c. assert (L: (s*Q1 Dd x)^2<=(Q1 Dd q-s*Q1 Dd x)^2). { replace ((Q1 Dd q-s*Q1 Dd x)^2) with ((s*Q1 Dd x-Q1 Dd q)^2) by ring. apply pow_incr. split. apply Rmult_le_pos; lra. lra. }
   apply (Rmult_le_reg_l (4*K1 Dd)). lra. replace (4*K1 Dd*(d0*s^2)) with ((s*Q1 Dd x)^2) by (unfold d0; field; lra). lra.
 - apply Rle_trans with (g e*s^2). apply Rmult_le_compat_r; auto. apply Rle_trans with gm; auto. pose proof (Kq_n 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 e (fun i => q i-s*x i) He) as k. assert (k': ns e (fun i => q i-s*x i)^2<=6*K1 (fun i => q i-s*x i)). { eapply Rle_trans; [exact k|]. right. unfold Base30.Ms. destruct e as [|[|[|e]]]; try lia; cbn [mu]; field. } clear k.
   replace (ns e (fun i => q i-s*x i)^2) with (ns e (fun i => q i-s*x i)*ns e (fun i => q i-s*x i)) in k' by ring. rewrite ns2 in k'. assert (E1: s1 e (fun i => q i-s*x i) = s1 e q-s*s1 e x /\ s2 e (fun i => q i-s*x i) = s2 e q-s*s2 e x) by (destruct e as [|[|e]]; cbn [s1 s2]; split; ring). destruct E1 as [-> ->] in k'. rewrite e1,e2 in k'.
   destruct (proj1 Rf e He) as [f1 [f2 f3]]. destruct (proj1 Rx e He) as [x1 [x2 _]]. pose proof (l_n ref e (proj1 Rf) He) as Ln. destruct (s_ext e _ _ Ef) as [r1 [r2 _]]. rewrite r1 in f1. rewrite r2 in f2. rewrite <- f1,<- f2,<- x1,<- x2 in k'.
   pose proof (pas_compense (l1 e ref) (l2 e ref) (l1 e x) (l2 e x) c s (Hd e He) c0 Hs) as pc. replace (l1 e ref^2+l2 e ref^2) with (ns e ref) in pc by lra. change (l1 e ref*l1 e x+l2 e ref*l2 e x) with (dt e ref x) in pc.
   set (Z := (c*(l1 e ref^2-l2 e ref^2)+s*(l1 e x^2-l2 e x^2))^2+(c*(2*l1 e ref*l2 e ref)+s*(2*l1 e x*l2 e x))^2) in pc. assert (kz: Z<=6*K1 (fun i => q i-s*x i)) by (eapply Rle_trans; [|exact k']; right; unfold Z; ring). assert (nn: 0<ns e ref^2) by now apply pow_lt. apply (Rmult_le_reg_l (6*ns e ref^2)). lra. replace (6*ns e ref^2*(g e*s^2)) with (s^2*dt e ref x^4) by (unfold g; field; lra). eapply Rle_trans; [exact pc|]. replace (6*ns e ref^2*K1 (fun i => q i-s*x i)) with (ns e ref^2*(6*K1 (fun i => q i-s*x i))) by ring. apply Rmult_le_compat_l; lra. Qed.
Variables (z x1 x2:nat) (sz:R). Hypotheses (Hz : (z<3)%nat) (H1 : (x1<3)%nat) (H2 : (x2<3)%nat) (n1 : z<>x1) (n2 : z<>x2) (n3 : x1<>x2) (Bz : bon z sz) (D1 : 0<nD x1<=nD z) (D2 : 0<nD x2<=nD z).
Hypotheses (CA : forall e, (e<3)%nat -> 0<dt e ref XA) (CX : 0<xi ref XA) (CB : forall e, (e<3)%nat -> 0<dt e ref XB).
Variable Y : vec. Hypotheses (RY : relS Y) (EY : ext4 Y XB) (Y1 : 0<dt x1 ref Y) (Y2 : 0<dt x2 ref Y) (NY : ~Gz z sz Y).
Theorem debutS : forall eta, 0<eta -> exists n0, 1<=n0 /\ forall n dl f A B T S, n0<=n -> 0<dl<=1 -> MiS (K1 XA) (echS n XA) (echS n Y) dl f A B T S -> n/2<=T /\
 (forall t, 0<=t<=n/2 -> (forall e, (e<3)%nat -> Rabs (s1 e (f t)-(n-t)*s1 e XA)<=eta*n /\ Rabs (s2 e (f t)-(n-t)*s2 e XA)<=eta*n) /\ forall i, (i<4)%nat -> Rabs (vt (f t) i+XA i)<=eta) /\
 (forall t, 0<=t<=n/2 -> (forall e, (e<3)%nat -> Rabs (s1 e (f (T-t))-(n-t)*s1 e Y)<=eta*n /\ Rabs (s2 e (f (T-t))-(n-t)*s2 e Y)<=eta*n) /\ forall i, (i<4)%nat -> Rabs (vt (f (T-t)) i-Y i)<=eta).
Proof. intros eta e0. destruct KD as [K0 [KA KB]]. assert (EKY: K1 Y = K1 XA) by (rewrite <- EK; now apply Kq_ext). destruct (loinEv XA RA ltac:(lra) CA) as [dA [dA0 LA]]. destruct (loinEv XB RB ltac:(lra) CB) as [dB [dB0 LB]].
 destruct (essaiS 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 XA Y RA RY EKY) as [C0 [C00 Es]].
 assert (LY: forall q s, Ev q -> 0<=s -> dB*s^2<=K1 (fun i => q i-s*Y i)). { intros q s E Hs. rewrite (Kq_ext 1 1 1 _ (fun i => q i-s*XB i)). now apply LB. intros i Hi. now rewrite EY. }
 destruct (suite 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 XA Ev C0 dA (proj1 RA) C00 dA0 LA eta e0) as [na [na1 Sa]]. destruct (suite 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 Y Ev C0 dB (proj1 RY) C00 dB0 LY eta e0) as [nb [nb1 Sb]].
 exists (Rmax na nb). pose proof (Rmax_l na nb) as m1. pose proof (Rmax_r na nb) as m2. split. lra. intros n dl f A B T S Hn Hd H. assert (n0: 1<=n) by lra. pose proof (mr _ _ _ dl f A B T S H) as mr. pose proof (mA _ _ _ dl f A B T S H) as A0. pose proof (miT _ _ _ _ _ _ _ _ _ H) as T0. pose proof (miM _ _ _ _ _ _ _ _ _ H) as Hm.
 pose proof (miC _ _ _ _ _ _ _ _ _ H _ (Es n dl n0 ltac:(lra))) as Cu.
 destruct (evenement XA XB ep RA ep2 epa ref Rf Ef z x1 x2 sz Hz H1 H2 n1 n2 n3 Bz D1 D2 CA CX Y EY EK Y1 Y2 NY n dl f A B T S ltac:(lra) ltac:(lra) H) as [t1 [t3 [Ht [Ht3 [E1 [E3 Ca]]]]]].
 pose proof (proj2 (Us0 XA RA)) as [h0 _].
 assert (Wp: forall t, 0<=t<=T -> 0<W1 dl (f t)) by (intros t Hu; apply (Wp_ _ _ _ dl f A B T S ltac:(lra) H); auto).
 (* les deux gains sont positifs *)
 assert (P1: 0<=(S t1+Q1 (f t1) XA)-(S 0+Q1 (f 0) XA)). { assert (Q: Q1 (f t1) (fun i => -XA i)-Q1 (f 0) (fun i => -XA i)<=S t1-S 0). { apply (calV (K1 XA) _ _ dl f A B T S ltac:(lra) H); try lra. right. rewrite !K1_e. field. } assert (Dv: forall q, Q1 q (fun i => -XA i) = -Q1 q XA) by (intro; rewrite !Q1_e; field). rewrite !Dv in Q. lra. }
 assert (P2: 0<=(S T-Q1 (f T) XB)-(S t3-Q1 (f t3) XB)). { assert (Q: Q1 (f T) XB-Q1 (f t3) XB<=S T-S t3) by (apply (calV (K1 XA) _ _ dl f A B T S ltac:(lra) H); lra). lra. }
 destruct (Sa n dl f A B S t1 ltac:(lra) Hd Hm A0 ltac:(lra)) as [Ta Pa]; auto.
 - intros i Hi. rewrite (proj1 (miX _ _ _ _ _ _ _ _ _ H)) by auto. now apply echS_10.
 - intros t Hu. apply (eE _ _ _ dl f A B T S H). lra.
 - intros t Hu. apply (dS_ _ _ _ dl f A B T S H). lra.
 - intros t Hu. apply (proj1 (proj1 (miR _ _ _ _ _ _ _ _ _ H t ltac:(lra)))).
 - lra.
 - destruct (Sb n dl (fun t => Donnee30.rv (f (T-t))) (T-B) (T-A) (fun t => -S (T-t)) (T-t3) ltac:(lra) Hd) as [Tb Pb].
   + apply (mv_rev 1 1 1 dl f A B T); auto.
   + lra.
   + lra.
   + intros i Hi. rewrite rv_10 by auto. replace (T-0) with T by ring. rewrite (proj1 (miY _ _ _ _ _ _ _ _ _ H)) by auto. now apply echS_10.
   + intros t Hu. cbv beta. rewrite (Kq_ext 1 1 1 _ (fun i => -vt (f (T-t)) i)) by (intros i Hi; now apply rv_v). assert (Kn: K1 (fun i => -vt (f (T-t)) i) = K1 (vt (f (T-t)))) by (rewrite !K1_e; field). rewrite Kn,(eE _ _ _ dl f A B T S H) by lra. rewrite EKY. rewrite (W_ext 1 1 1 dl (Donnee30.rv (f (T-t))) (f (T-t)) (ext10_4 _ _ (rv_10 _))). reflexivity.
   + intros t Hu. cbv beta. rewrite (Kq_ext 1 1 1 _ (fun i => -vt (f (T-t)) i)) by (intros i Hi; now apply rv_v). assert (Kn: K1 (fun i => -vt (f (T-t)) i) = K1 (vt (f (T-t)))) by (rewrite !K1_e; field). rewrite Kn. assert (Dt_: is_derive (fun t => T-t) t (-1)) by (auto_derive; auto; ring). evar_last. apply (is_derive_opp (V:=R_NormedModule)). exact (is_derive_comp S (fun t => T-t) t _ _ (dS_ _ _ _ dl f A B T S H (T-t) ltac:(lra)) Dt_). unfold opp,scal; simpl. unfold mult; simpl. ring.
   + intros t Hu. cbv beta. apply (rel_ext (f (T-t))). intros i Hi. symmetry. now apply rv_10. apply (proj1 (proj1 (miR _ _ _ _ _ _ _ _ _ H (T-t) ltac:(lra)))).
   + cbv beta. replace (T-(T-t3)) with t3 by ring. destruct E3 as [E3|[e [He [c [c0 [e1 e2]]]]]]. { left. rewrite (Q1_sy Dd (Donnee30.rv (f t3))),(Q1_x4 (Donnee30.rv (f t3)) (f t3) Dd (ext10_4 _ _ (rv_10 (f t3)))),(Q1_sy (f t3) Dd). exact E3. } right. exists e. split; auto. exists c. split; auto.
   + cbv beta. replace (T-(T-t3)) with t3 by ring. replace (T-0) with T by ring. rewrite !(Q1_x4 (Donnee30.rv _) _ Y (ext10_4 _ _ (rv_10 _))). assert (QY: forall q, Q1 q Y = Q1 q XB) by (intro q; rewrite (Q1_sy q Y),(Q1_sy q XB); now apply Q1_x4). rewrite !QY. lra.
   + split; [lra|split; [exact Pa|]]. intros t Hu. destruct (Pb t Hu) as [pa pb]. cbv beta in pa,pb. split.
     * intros e He. destruct (s_ext e (Donnee30.rv (f (T-t))) (f (T-t)) (ext10_4 _ _ (rv_10 _))) as [a [b _]]. rewrite <- a,<- b. now apply pa.
     * intros i Hi. pose proof (pb i Hi) as b. rewrite rv_v in b by auto. replace (vt (f (T-t)) i-Y i) with (-(-vt (f (T-t)) i+Y i)) by ring. now rewrite Rabs_Ropp. Qed.
End Z.
