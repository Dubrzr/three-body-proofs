(* Les vitesses de depart et d'arrivee : version generale. Il suffit que tout chemin minimal rencontre deux « evenements » entre lesquels il ne gagne rien. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Flot30 Conv30 Etat30 Rot30 Donnee30 Taille30 Triple30 Choix30 Coer30 Spin31 Exis31 Conc31 Rel31 Coupe31 Deck31 Traverse31 Topo31 Lisse31 Relie31 Tour31 Cert31 Iso31 Hopf31 Forme31 Desc31 Pli31 Choc31 Comp31 Mini31 Suite31 Evene31 Debut31. Open Scope R_scope.
Section Z.
Variables XA XB : vec. Variable ep : R. Hypotheses (RA : relS XA) (RB : relS XB) (ep2 : ep*ep = 1) (epa : 0<ep*aire XA XB) (EK : K1 XB = K1 XA).
Notation Dd := (Dd XA XB). Notation coupe := (coupe XA XB ep). Notation Ev := (Ev XA XB ep).
Variable ref : vec. Hypotheses (Rf : relS ref) (Ef : ext4 ref (r0 XA XB ep)).
Hypotheses (CA : forall e, (e<3)%nat -> 0<dt e ref XA) (CB : forall e, (e<3)%nat -> 0<dt e ref XB).
Variable Y : vec. Hypotheses (RY : relS Y) (EY : ext4 Y XB).
Hypothesis EVT : forall n dl f A B T S, 0<n -> 0<dl -> MiS (K1 XA) (echS n XA) (echS n Y) dl f A B T S -> exists t1 t3, 0<=t1<=t3 /\ t3<=T /\ Ev (f t1) /\ Ev (f t3) /\ 4*n*K1 XA+((S t1+Q1 (f t1) XA)-(S 0+Q1 (f 0) XA))+((S T-Q1 (f T) XB)-(S t3-Q1 (f t3) XB))<=S T-S 0.
Theorem debutG : forall eta, 0<eta -> exists n0, 1<=n0 /\ forall n dl f A B T S, n0<=n -> 0<dl<=1 -> MiS (K1 XA) (echS n XA) (echS n Y) dl f A B T S -> n/2<=T /\
 (forall t, 0<=t<=n/2 -> (forall e, (e<3)%nat -> Rabs (s1 e (f t)-(n-t)*s1 e XA)<=eta*n /\ Rabs (s2 e (f t)-(n-t)*s2 e XA)<=eta*n) /\ forall i, (i<4)%nat -> Rabs (vt (f t) i+XA i)<=eta) /\
 (forall t, 0<=t<=n/2 -> (forall e, (e<3)%nat -> Rabs (s1 e (f (T-t))-(n-t)*s1 e Y)<=eta*n /\ Rabs (s2 e (f (T-t))-(n-t)*s2 e Y)<=eta*n) /\ forall i, (i<4)%nat -> Rabs (vt (f (T-t)) i-Y i)<=eta).
Proof. intros eta e0. destruct (KD XA XB ep epa EK) as [K0 [KA KB]]. assert (EKY: K1 Y = K1 XA) by (rewrite <- EK; now apply Kq_ext). destruct (loinEv XA XB ep epa EK ref Rf Ef XA RA ltac:(lra) CA) as [dA [dA0 LA]]. destruct (loinEv XA XB ep epa EK ref Rf Ef XB RB ltac:(lra) CB) as [dB [dB0 LB]].
 destruct (essaiS 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 XA Y RA RY EKY) as [C0 [C00 Es]].
 assert (LY: forall q s, Ev q -> 0<=s -> dB*s^2<=K1 (fun i => q i-s*Y i)). { intros q s E Hs. rewrite (Kq_ext 1 1 1 _ (fun i => q i-s*XB i)). now apply LB. intros i Hi. now rewrite EY. }
 destruct (suite 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 XA Ev C0 dA (proj1 RA) C00 dA0 LA eta e0) as [na [na1 Sa]]. destruct (suite 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 Y Ev C0 dB (proj1 RY) C00 dB0 LY eta e0) as [nb [nb1 Sb]].
 exists (Rmax na nb). pose proof (Rmax_l na nb) as m1. pose proof (Rmax_r na nb) as m2. split. lra. intros n dl f A B T S Hn Hd H. assert (n0: 1<=n) by lra. pose proof (mr _ _ _ dl f A B T S H) as mr. pose proof (mA _ _ _ dl f A B T S H) as A0. pose proof (miT _ _ _ _ _ _ _ _ _ H) as T0. pose proof (miM _ _ _ _ _ _ _ _ _ H) as Hm.
 pose proof (miC _ _ _ _ _ _ _ _ _ H _ (Es n dl n0 ltac:(lra))) as Cu.
 destruct (EVT n dl f A B T S ltac:(lra) ltac:(lra) H) as [t1 [t3 [Ht [Ht3 [E1 [E3 Ca]]]]]].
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
