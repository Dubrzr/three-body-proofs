(* Le carre entier : toute vitesse d'arrivee et toute vitesse de depart se correspondent. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Conti Mouv Asy Fin25 Contf Damier Depart25. Open Scope R_scope.
Section C.
Variables m eps : R. Hypotheses (Hm : 0<m<=1) (Hp_ : 0<eps<=1/128).
Notation e := (en_ m eps). Notation Inv := (Mouv.Inv e 1). Notation V := (V m). Notation K := (K m eps). Notation F := (F m eps). Notation Etat := (Etat m eps).
Let He := En m eps Hm Hp_.
Variables gB p1 g1 w1 gP : R.
Hypotheses (HB : 5/2<=gB<=16) (HP : -1<gP<=0) (Hp1 : 0<=p1) (Hg1 : -1<=g1<=1) (HV : p1^2<1+m*g1) (Hw : 0<w1) (HK : g1+w1^2/(2+m)<8*(1+sqrt (1-p1^2+m*g1))+2*eps) (Hk : 5<=g1+w1^2/(2+m)) (HL : 5/2<=g1+9/5*w1).
Notation gA := (gA gB g1). Notation gC := (gC g1 gP). Notation k2 := (k2 m eps p1 g1 w1 gP). Notation w2 := (w2 m eps p1 g1 w1 gP).
Variable W : R.
Hypotheses (C1 : forall s, 0<=s<=1 -> om (Etat 1 (p1*s) (gA s) (-(w1*s))) < -W) (C2 : forall t, 0<=t<=1 -> om (Etat 1 (p1*t) (gC t) (-w2 t)) < -W).
(* le chemin, en un seul parametre b de [0,1] *)
Definition tent b := mn (2*b) (2-2*b). Definition t1 b := mn 1 (2*b). Definition t2 b := mn 1 (2-2*b).
Definition AP b := p1*tent b. Definition AG b := gA (t1 b)+gC (t2 b)-g1. Definition AW b := w1*t1 b+w2 (t2 b)-w1.
Lemma A1 b : b<=1/2 -> AP b = p1*(2*b) /\ AG b = gA (2*b) /\ AW b = w1*(2*b).
Proof. intro H. unfold AP,AG,AW,tent,t1,t2. rewrite (mn1 (2*b)),(mn2 1 (2*b)),(mn1 1) by lra. rewrite gC_1. rewrite (w2_1 m eps Hm Hp_ p1 g1 w1 gP HP Hg1 HV Hw HK Hk HL). split; [|split]; ring. Qed.
Lemma A2 b : 1/2<=b -> AP b = p1*(2-2*b) /\ AG b = gC (2-2*b) /\ AW b = w2 (2-2*b).
Proof. intro H. unfold AP,AG,AW,tent,t1,t2. rewrite (mn2 (2*b)),(mn1 1 (2*b)),(mn2 1) by lra. split; [|split]; unfold Depart25.gA; ring. Qed.
Definition y b := Etat 1 (AP b) (AG b) (-AW b).
Lemma chemin b : 0<=b<=1 -> om (y b) < -W.
Proof. intro H. unfold y. destruct (Rle_dec b (1/2)) as [G|G]. destruct (A1 b G) as [-> [-> ->]]. apply C1. lra. destruct (A2 b ltac:(lra)) as [-> [-> ->]]. apply C2. lra. Qed.
Lemma dedans b : 0<=b<=1 -> 0<=1-AP b^2+m*AG b /\ 0<=F (AP b) (AG b) (AW b) /\ 0<=AW b /\ 5/2<=AG b+9/5*AW b.
Proof. intro H. destruct (Rle_dec b (1/2)) as [G|G]. destruct (A1 b G) as [-> [-> ->]]. destruct (part1 m eps Hm Hp_ gB p1 g1 w1 gP HB HP HV HK HL (2*b) ltac:(lra)) as [Q1 [Q2 Q3]]. assert (0<=w1*(2*b)) by (apply Rmult_le_pos; lra). lra.
 destruct (A2 b ltac:(lra)) as [-> [-> ->]]. destruct (part2 m eps Hm Hp_ p1 g1 w1 gP HP Hg1 HV Hw HK Hk HL (2-2*b) ltac:(lra)) as [Q1 [_ [Q2 _]]]. destruct (part2w m eps Hm Hp_ gB p1 g1 w1 gP HB HP Hg1 HV Hw HK Hk HL (2-2*b) ltac:(lra)) as [Q3 [_ [Q4 Q5]]]. rewrite F_K by auto. rewrite Q4. lra. Qed.
(* l'arc du plan de la paire, qui passe de l'autre cote *)
Definition vM := 4*m+sqrt (16*m^2+8*m+1+2*m*eps). Definition gM := 8*(1+vM)+2*eps.
Lemma vM_ : 1<=vM /\ vM*vM = 1+m*gM.
Proof. unfold vM. assert (Q: 1<=16*m^2+8*m+1+2*m*eps) by nra. pose proof (sqrt_sqrt _ (Rle_trans _ _ _ Rle_0_1 Q)) as S. assert (S1: 1<=sqrt (16*m^2+8*m+1+2*m*eps)) by (rewrite <- sqrt_1 at 1; now apply sqrt_le_1_alt). split. lra. unfold gM,vM. set (s := sqrt (16*m^2+8*m+1+2*m*eps)) in *. replace ((4*m+s)*(4*m+s)) with (16*m^2+8*m*s+s*s) by ring. rewrite S. ring. Qed.
Lemma VM : V 0 gM = vM. Proof. unfold Depart25.V. destruct vM_ as [A B]. replace (1-0^2+m*gM) with (vM*vM) by lra. apply sqrt_square. lra. Qed.
Definition CG b := gM-(gM-gP)*b. Definition CW b := sqrt ((2+m)*F 0 (CG b) 0).
Lemma arc b : 0<=b<=1 -> 0<=1-0^2+m*CG b /\ F 0 (CG b) (CW b) = 0 /\ 0<=CW b /\ 5/2<=CG b+9/5*CW b.
Proof. intro H. destruct vM_ as [M1 M2]. assert (P1: 0<=1-0^2+m*gP) by nra. assert (P2: 0<=1-0^2+m*gM) by nra. destruct (conv m eps Hm b 0 gP 0 0 gM 0 H P1 P2) as [Q1 Q2]. replace (b*0+(1-b)*0) with 0 in Q1,Q2 by ring. replace (b*gP+(1-b)*gM) with (CG b) in Q1,Q2 by (unfold CG; ring).
 assert (F1: F 0 gM 0 = 0) by (unfold Depart25.F; fold V; rewrite VM; unfold gM; field; lra). assert (F2: 0<F 0 gP 0) by (unfold Depart25.F; pose proof (V0 m 0 gP); replace (0^2/(2+m)) with 0 by (field; lra); lra). rewrite F1 in Q2. assert (A: 0<=F 0 (CG b) 0) by (assert (0<=b*F 0 gP 0) by (apply Rmult_le_pos; lra); lra).
 assert (B: CW b*CW b = (2+m)*F 0 (CG b) 0) by (apply sqrt_sqrt; apply Rmult_le_pos; lra). assert (C0: 0<=CW b) by apply sqrt_pos. split; auto. split. { unfold Depart25.F in *. replace (CW b^2) with (CW b*CW b) by ring. rewrite B. field. lra. } split; auto.
 destruct (Rle_dec (5/2) (CG b)) as [G|G]. lra. assert (Gp: gP<=CG b) by (unfold CG; assert (gP<=gM) by (unfold gM; lra); nra). assert (11<=(2+m)*F 0 (CG b) 0). { unfold Depart25.F. pose proof (V0 m 0 (CG b)). replace (0^2/(2+m)) with 0 by (field; lra). nra. } assert (33/10<=CW b) by nra. lra. Qed.
Lemma fin_arc : AP 1 = 0 /\ AG 1 = CG 1 /\ AW 1 = CW 1.
Proof. destruct (A2 1 ltac:(lra)) as [-> [-> ->]]. replace (2-2*1) with 0 by ring. unfold CG,Depart25.gC. split. ring. split. ring. unfold CW,CG,Depart25.w2,Depart25.gC. f_equal. replace (gM-(gM-gP)*1) with gP by ring. replace (gP+(g1-gP)*0) with gP by ring. f_equal. unfold Depart25.F. fold V. assert (E: k2 0 = 1+V 0 gP).
 { unfold Depart25.k2,Depart25.gC. replace (gP+(g1-gP)*0) with gP by ring. rewrite !Rmult_0_r. pose proof (V0 m 0 gP). assert (0</(1+V 0 gP)) by (apply Rinv_0_lt_compat; lra). replace ((/(1+V 0 gP))^2+0^2) with (Rsqr (/(1+V 0 gP))) by (unfold Rsqr; ring). rewrite sqrt_Rsqr by lra. apply Rinv_inv. } rewrite E. field. lra. Qed.
Lemma debut_arc : AW 0 = 0 /\ CW 0 = 0 /\ tent 0 = 0.
Proof. destruct (A1 0 ltac:(lra)) as [_ [_ ->]]. split. ring. split. unfold CW,CG. replace (gM-(gM-gP)*0) with gM by ring. unfold Depart25.F. fold V. rewrite VM. unfold gM. replace ((2+m)*(8*(1+vM)+2*eps-(8*(1+vM)+2*eps)-0^2/(2+m))) with 0 by (field; lra). apply sqrt_0. unfold tent. rewrite mn1; lra. Qed.
(* le carre *)
Definition P_ a b := -(a*(sg_ b*AP (Rabs b))).
Definition G_ a b := Rabs a*AG (Rabs b)+(1-Rabs a)*CG (Rabs b).
Definition W_ a b := sg_ b*(Rabs a*AW (Rabs b)+(1-Rabs a)*CW (Rabs b)).
Definition S_ a b := Etat (sg_ a) (P_ a b) (G_ a b) (W_ a b).
Lemma F_op p g w s : F p g (sg_ s*w) = F p g w /\ K g (sg_ s*w) = K g w.
Proof. assert (E: (sg_ s*w)^2 = w^2) by (replace ((sg_ s*w)^2) with ((sg_ s*sg_ s)*w^2) by ring; rewrite sg_2; ring). unfold Depart25.F,Depart25.K. now rewrite E. Qed.
Lemma bon_ a b : -1<=a<=1 -> -1<=b<=1 -> bon m eps (P_ a b) (G_ a b) (W_ a b) /\ Rabs a*F (AP (Rabs b)) (AG (Rabs b)) (AW (Rabs b))<=F (P_ a b) (G_ a b) (W_ a b).
Proof. intros Ha Hb. set (l := Rabs a). set (c := Rabs b). assert (Hl: 0<=l<=1) by (unfold l; split; [apply Rabs_pos|apply Rabs_le; lra]). assert (Hc: 0<=c<=1) by (unfold c; split; [apply Rabs_pos|apply Rabs_le; lra]).
 destruct (dedans c Hc) as [D1 [D2 [D3 D4]]]. destruct (arc c Hc) as [E1 [E2 [E3 E4]]]. destruct (conv m eps Hm l _ _ (AW c) _ _ (CW c) Hl D1 E1) as [Q1 Q2]. assert (EP: P_ a b^2 = (l*AP c+(1-l)*0)^2).
 { unfold P_. fold c. replace ((-(a*(sg_ b*AP c)))^2) with ((sg_ b*sg_ b)*(a^2*AP c^2)) by ring. rewrite sg_2,<- (pow2_abs a). fold l. ring. }
 assert (EV: V (P_ a b) (G_ a b) = V (l*AP c+(1-l)*0) (G_ a b)) by (unfold Depart25.V; now rewrite EP). assert (EF: F (P_ a b) (G_ a b) (W_ a b) = F (l*AP c+(1-l)*0) (l*AG c+(1-l)*CG c) (l*AW c+(1-l)*CW c)). { unfold W_. rewrite (proj1 (F_op _ _ _ b)). fold l c. unfold Depart25.F. fold V. rewrite EV. reflexivity. }
 rewrite E2 in Q2. rewrite <- EF in Q2. assert (Q3: l*F (AP c) (AG c) (AW c)<=F (P_ a b) (G_ a b) (W_ a b)) by lra. clear Q2. rename Q3 into Q2. fold l. split; [|exact Q2]. split. rewrite EP. exact Q1. assert (F0: 0<=F (P_ a b) (G_ a b) (W_ a b)) by (eapply Rle_trans; [|exact Q2]; now apply Rmult_le_pos). rewrite F_K in F0 by auto. split; [|lra].
 unfold W_. rewrite (proj2 (F_op 0 _ _ b)). fold l c. apply Kpos; auto. assert (0<=l*AW c) by (apply Rmult_le_pos; lra). assert (0<=(1-l)*CW c) by (apply Rmult_le_pos; lra). lra. unfold G_. fold l c. assert (l*(5/2)<=l*(AG c+9/5*AW c)) by (apply Rmult_le_compat_l; lra). assert ((1-l)*(5/2)<=(1-l)*(CG c+9/5*CW c)) by (apply Rmult_le_compat_l; lra). lra. Qed.
Lemma S_I a b : -1<=a<=1 -> -1<=b<=1 -> Inv (S_ a b).
Proof. intros Ha Hb. apply Etat_I; auto. apply sg_2. now apply bon_. Qed.
(* au milieu, le troisieme corps est dans le plan de la paire *)
Lemma z_0 b : -1<=b<=1 -> /K (G_ 0 b) (W_ 0 b)^2-/(1+V (P_ 0 b) (G_ 0 b))^2 = 0.
Proof. intro Hb. set (c := Rabs b). assert (Hc: 0<=c<=1) by (unfold c; split; [apply Rabs_pos|apply Rabs_le; lra]). destruct (arc c Hc) as [E1 [E2 _]]. assert (EG: G_ 0 b = CG c) by (unfold G_; rewrite Rabs_R0; fold c; ring). assert (EP: P_ 0 b = 0) by (unfold P_; ring). assert (EW: W_ 0 b = sg_ b*CW c) by (unfold W_; rewrite Rabs_R0; fold c; ring).
 rewrite EG,EP,EW,(proj2 (F_op 0 _ _ b)). rewrite F_K in E2 by auto. replace (K (CG c) (CW c)) with (1+V 0 (CG c)) by lra. ring. Qed.
(* le bord *)
Lemma bord_d b : 0<=b<=1 -> W < om_ (S_ 1 b) /\ W < om (S_ (-1) b).
Proof. intro Hb. pose proof (chemin b Hb) as Q. assert (B1: Rabs b = b) by (apply Rabs_right; lra). assert (R1: Rabs 1 = 1) by (apply Rabs_right; lra). assert (R2: Rabs (-1) = 1) by (rewrite Rabs_left; lra). assert (Iy: Inv (y b)). { apply Etat_I; auto. ring. destruct (bon_ 1 b ltac:(lra) ltac:(lra)) as [B _]. unfold bon in *. unfold P_,G_,W_ in B. rewrite R1,B1,sg_p in B by lra. replace (-(1*(1*AP b))) with (-AP b) in B by ring. rewrite V_op in B. replace (1*AG b+(1-1)*CG b) with (AG b) in B by ring. replace (1*(1*AW b+(1-1)*CW b)) with (AW b) in B by ring. replace ((-AP b)^2) with (AP b^2) in B by ring. rewrite K_op. exact B. }
 split.
 - destruct (ext_om m eps Hm Hp_ (S_ 1 b) (rev (y b))) as [_ E]. apply S_I; lra. now apply rev_I. unfold S_,y. replace (P_ 1 b) with (-AP b) by (unfold P_; rewrite B1,sg_p by lra; ring). replace (G_ 1 b) with (AG b) by (unfold G_; rewrite B1,R1; ring). replace (W_ 1 b) with (AW b) by (unfold W_; rewrite B1,R1,sg_p by lra; ring). rewrite sg_p by lra. apply c8; cbn [rev Depart25.Etat]; rewrite ?V_op,?K_op; try reflexivity; ring.
   rewrite E. destruct (om_rev e 1 He mm1 (y b) Iy) as [_ ->]. lra.
 - destruct (ext_om m eps Hm Hp_ (S_ (-1) b) (mir (y b))) as [E _]. apply S_I; lra. now apply mir_I. unfold S_,y. replace (P_ (-1) b) with (AP b) by (unfold P_; rewrite B1,sg_p by lra; ring). replace (G_ (-1) b) with (AG b) by (unfold G_; rewrite B1,R2; ring). replace (W_ (-1) b) with (AW b) by (unfold W_; rewrite B1,R2,sg_p by lra; ring). rewrite sg_n by lra. apply c8; cbn [mir Depart25.Etat]; rewrite ?K_op; try reflexivity; ring.
   rewrite E. destruct (om_mir e 1 He mm1 (y b) Iy) as [-> _]. lra. Qed.
Lemma bord_g b : -1<=b<0 -> om (S_ 1 b) < -W /\ om_ (S_ (-1) b) < -W.
Proof. intro Hb. set (c := -b). assert (Hc: 0<c<=1) by (unfold c; lra). destruct (bord_d c ltac:(lra)) as [Q1 Q2]. assert (B1: Rabs b = c) by (unfold c; apply Rabs_left; lra). assert (B2: Rabs c = c) by (apply Rabs_right; lra).
 assert (E: forall a, -1<=a<=1 -> om (S_ a b) = om (rev (S_ a c)) /\ om_ (S_ a b) = om_ (rev (S_ a c))). { intros a Ha. apply (ext_om m eps Hm Hp_). apply S_I; lra. apply rev_I,S_I; lra. unfold S_. replace (P_ a b) with (-P_ a c) by (unfold P_; rewrite B1,B2,(sg_n b),(sg_p c) by lra; ring). replace (G_ a b) with (G_ a c) by (unfold G_; now rewrite B1,B2). replace (W_ a b) with (-W_ a c) by (unfold W_; rewrite B1,B2,(sg_n b),(sg_p c) by lra; ring).
   apply c8; cbn [rev Depart25.Etat]; rewrite ?V_op,?K_op; try reflexivity; ring. }
 destruct (E 1 ltac:(lra)) as [-> _]. destruct (E (-1) ltac:(lra)) as [_ ->]. destruct (om_rev e 1 He mm1 (S_ 1 c) (S_I 1 c ltac:(lra) ltac:(lra))) as [-> _]. destruct (om_rev e 1 He mm1 (S_ (-1) c) (S_I (-1) c ltac:(lra) ltac:(lra))) as [_ ->]. lra. Qed.
Lemma coin_h a : -1<=a<=1 -> W < om_ (S_ a 1) /\ W < om (S_ a 1).
Proof. intro Ha. destruct (bord_d 1 ltac:(lra)) as [Q1 Q2]. assert (R1: Rabs 1 = 1) by (apply Rabs_right; lra). destruct fin_arc as [F1 [F2 F3]].
 assert (E: forall a, -1<=a<=1 -> om (S_ a 1) = om (S_ 0 1) /\ om_ (S_ a 1) = om_ (S_ 0 1)). { clear a Ha. intros a Ha. apply (ext_om m eps Hm Hp_); try (apply S_I; lra). assert (EP: P_ a 1 = P_ 0 1) by (unfold P_; rewrite R1,F1; ring). assert (EG: G_ a 1 = G_ 0 1) by (unfold G_; rewrite R1,F2; ring). assert (EW: W_ a 1 = W_ 0 1) by (unfold W_; rewrite R1,F3; ring).
   unfold S_. rewrite EP,EG,EW. apply c8; cbn [Depart25.Etat]; auto. fold V K. rewrite (z_0 1) by lra. rewrite sqrt_0. ring. }
 destruct (E a Ha) as [-> ->]. destruct (E 1 ltac:(lra)) as [_ E1]. destruct (E (-1) ltac:(lra)) as [E2 _]. rewrite E1 in Q1. rewrite E2 in Q2. lra. Qed.
Lemma coin_b a : -1<=a<=1 -> om_ (S_ a (-1)) < -W /\ om (S_ a (-1)) < -W.
Proof. intro Ha. destruct (bord_g (-1) ltac:(lra)) as [Q1 Q2]. assert (R1: Rabs (-1) = 1) by (rewrite Rabs_left; lra). destruct fin_arc as [F1 [F2 F3]].
 assert (E: forall a, -1<=a<=1 -> om (S_ a (-1)) = om (S_ 0 (-1)) /\ om_ (S_ a (-1)) = om_ (S_ 0 (-1))). { clear a Ha. intros a Ha. apply (ext_om m eps Hm Hp_); try (apply S_I; lra). assert (EP: P_ a (-1) = P_ 0 (-1)) by (unfold P_; rewrite R1,F1; ring). assert (EG: G_ a (-1) = G_ 0 (-1)) by (unfold G_; rewrite R1,F2; ring). assert (EW: W_ a (-1) = W_ 0 (-1)) by (unfold W_; rewrite R1,F3; ring).
   unfold S_. rewrite EP,EG,EW. apply c8; cbn [Depart25.Etat]; auto. fold V K. rewrite (z_0 (-1)) by lra. rewrite sqrt_0. ring. }
 destruct (E a Ha) as [-> ->]. destruct (E 1 ltac:(lra)) as [E1 _]. destruct (E (-1) ltac:(lra)) as [_ E2]. rewrite E1 in Q1. rewrite E2 in Q2. lra. Qed.
(* continuite *)
Definition X_ (q:U2) : vec := S_ (cl (fst q)) (cl (snd q)).
Lemma X_I q : Inv (X_ q). Proof. apply S_I; apply cl_b. Qed.
Lemma c_a (q:U2) : continuous (fun q:U2 => cl (fst q)) q. Proof. apply (cclamp U2 (fun q => fst q)). apply continuous_fst. Qed.
Lemma c_b (q:U2) : continuous (fun q:U2 => cl (snd q)) q. Proof. apply (cclamp U2 (fun q => snd q)). apply continuous_snd. Qed.
Lemma cV (U:UniformSpace) (p g:U->R) x : continuous p x -> continuous g x -> continuous (fun y => V (p y) (g y)) x.
Proof. intros Cp Cg. unfold Depart25.V. apply csq. apply cpl. apply cmo. apply cco. simpl. apply cmu; auto. apply cmu; auto. apply cco. apply cmu; auto. apply cco. Qed.
Lemma c1V (U:UniformSpace) (p g:U->R) x : continuous p x -> continuous g x -> continuous (fun y => /(1+V (p y) (g y))) x.
Proof. intros Cp Cg. apply cinv. apply cpl. apply cco. now apply cV. pose proof (V0 m (p x) (g x)). lra. Qed.
Lemma cgC (U:UniformSpace) (t:U->R) x : continuous t x -> continuous (fun y => gC (t y)) x. Proof. intro C. unfold Depart25.gC. apply cpl. apply cco. apply cmu; auto. apply cco. Qed.
Lemma cgA (U:UniformSpace) (t:U->R) x : continuous t x -> continuous (fun y => gA (t y)) x. Proof. intro C. unfold Depart25.gA. apply cpl. apply cco. apply cmu; auto. apply cco. Qed.
Lemma csqr (U:UniformSpace) (f:U->R) x : continuous f x -> continuous (fun y => f y^2) x. Proof. intro C. simpl. apply cmu; auto. apply cmu; auto. apply cco. Qed.
Lemma cw2 (U:UniformSpace) (t:U->R) x : continuous t x -> 0<=t x<=1 -> continuous (fun y => w2 (t y)) x.
Proof. intros C H. unfold Depart25.w2. apply csq. apply cmu. apply cco. apply cmo; [|now apply cgC]. apply cpl; [|apply cco]. apply cmu. apply cco. unfold Depart25.k2. apply cinv. apply csq. apply cpl. apply csqr. apply (c1V U (fun y => p1*t y) (fun y => gC (t y))). apply cmu; auto. apply cco. now apply cgC. apply csqr. apply cmu; auto. apply cco.
 destruct (part2 m eps Hm Hp_ p1 g1 w1 gP HP Hg1 HV Hw HK Hk HL (t x) H) as [_ [_ [[K0 _] _]]]. unfold Depart25.k2 in K0. fold V in K0. intro E. rewrite E in K0. rewrite Rinv_0 in K0. lra. Qed.
Section Q.
Variable q : U2.
Notation a_ := (fun q:U2 => cl (fst q)). Notation b_ := (fun q:U2 => cl (snd q)). Notation c_ := (fun q:U2 => Rabs (cl (snd q))).
Lemma cc : continuous c_ q. Proof. apply (cab U2 b_). apply c_b. Qed.
Lemma cb1 : 0<=c_ q<=1. Proof. cbv beta. split. apply Rabs_pos. apply Rabs_le. pose proof (cl_b (snd q)). lra. Qed.
Lemma ct1 : continuous (fun q => t1 (c_ q)) q. Proof. unfold t1. apply (cmn U2 (fun _ => 1) (fun q => 2*c_ q)). apply cco. apply cmu. apply cco. exact cc. Qed.
Lemma ct2 : continuous (fun q => t2 (c_ q)) q. Proof. unfold t2. apply (cmn U2 (fun _ => 1) (fun q => 2-2*c_ q)). apply cco. apply cmo. apply cco. apply cmu. apply cco. exact cc. Qed.
Lemma ct : continuous (fun q => tent (c_ q)) q. Proof. unfold tent. apply (cmn U2 (fun q => 2*c_ q) (fun q => 2-2*c_ q)). apply cmu. apply cco. exact cc. apply cmo. apply cco. apply cmu. apply cco. exact cc. Qed.
Lemma t2b : 0<=t2 (c_ q)<=1. Proof. pose proof cb1. cbv beta in *. unfold t2. destruct (Rle_dec (Rabs (cl (snd q))) (1/2)). rewrite mn1; lra. rewrite mn2; lra. Qed.
Lemma cAG : continuous (fun q => AG (c_ q)) q. Proof. unfold AG. apply cmo; [|apply cco]. apply cpl. apply (cgA U2 (fun q => t1 (c_ q))). exact ct1. apply (cgC U2 (fun q => t2 (c_ q))). exact ct2. Qed.
Lemma cAW : continuous (fun q => AW (c_ q)) q. Proof. unfold AW. apply cmo; [|apply cco]. apply cpl. apply cmu. apply cco. exact ct1. apply (cw2 U2 (fun q => t2 (c_ q))). exact ct2. exact t2b. Qed.
Lemma cCG : continuous (fun q => CG (c_ q)) q. Proof. unfold CG. apply cmo. apply cco. apply cmu. apply cco. exact cc. Qed.
Lemma cCW : continuous (fun q => CW (c_ q)) q. Proof. unfold CW. apply csq. apply cmu. apply cco. unfold Depart25.F. apply cmo; [|apply cco]. apply cmo; [|exact cCG]. apply cpl; [|apply cco]. apply cmu. apply cco. apply cpl. apply cco. apply (cV U2 (fun _ => 0) (fun q => CG (c_ q))). apply cco. exact cCG. Qed.
Lemma cP : continuous (fun q => P_ (a_ q) (b_ q)) q.
Proof. unfold P_. apply (continuous_opp (V:=R_NormedModule) (fun q:U2 => cl (fst q)*(sg_ (cl (snd q))*AP (Rabs (cl (snd q))))) q). apply cmu. apply c_a. apply (csg U2 b_ (fun q => AP (c_ q))). apply c_b. unfold AP. apply cmu. apply cco. exact ct. cbv beta. intros ->. rewrite Rabs_R0. unfold AP. destruct debut_arc as [_ [_ ->]]. ring. Qed.
Lemma cla : continuous (fun q => Rabs (a_ q)) q. Proof. apply (cab U2 a_). apply c_a. Qed.
Lemma cG : continuous (fun q => G_ (a_ q) (b_ q)) q. Proof. unfold G_. apply cpl. apply cmu. exact cla. exact cAG. apply cmu. apply cmo. apply cco. exact cla. exact cCG. Qed.
Lemma cW : continuous (fun q => W_ (a_ q) (b_ q)) q.
Proof. unfold W_. apply (csg U2 b_ (fun q => Rabs (a_ q)*AW (c_ q)+(1-Rabs (a_ q))*CW (c_ q))). apply c_b. apply cpl. apply cmu. exact cla. exact cAW. apply cmu. apply cmo. apply cco. exact cla. exact cCW. cbv beta. intros ->. rewrite Rabs_R0. destruct debut_arc as [-> [-> _]]. ring. Qed.
Lemma cK : continuous (fun q => K (G_ (a_ q) (b_ q)) (W_ (a_ q) (b_ q))) q. Proof. unfold Depart25.K. apply cdi2. apply cpl. apply cmo. exact cG. apply cco. apply cdi2. apply csqr. exact cW. Qed.
Theorem cX i : (i<8)%nat -> continuous (fun q => X_ q i) q.
Proof. revert i. apply c8; unfold X_,S_; cbn [Depart25.Etat]; fold V K; try apply cco.
 - apply (c1V U2 (fun q => P_ (a_ q) (b_ q)) (fun q => G_ (a_ q) (b_ q)) q cP cG).
 - exact cP.
 - destruct (bon_ (cl (fst q)) (cl (snd q)) (cl_b _) (cl_b _)) as [[_ [K0 _]] _]. pose proof (V0 m (P_ (cl (fst q)) (cl (snd q))) (G_ (cl (fst q)) (cl (snd q)))) as v0. apply (csg U2 a_ (fun q => sqrt (/K (G_ (a_ q) (b_ q)) (W_ (a_ q) (b_ q))^2-/(1+V (P_ (a_ q) (b_ q)) (G_ (a_ q) (b_ q)))^2))). apply c_a.
   + apply csq. apply cmo; apply cinv. apply csqr. exact cK. apply pow_nonzero. fold K in K0. lra. apply csqr. apply cpl. apply cco. apply (cV U2 (fun q => P_ (a_ q) (b_ q)) (fun q => G_ (a_ q) (b_ q)) q cP cG). apply pow_nonzero. fold V in v0. lra.
   + cbv beta. intros ->. rewrite z_0 by apply cl_b. apply sqrt_0.
 - exact cW. - apply cpl. apply cco. apply (cV U2 (fun q => P_ (a_ q) (b_ q)) (fun q => G_ (a_ q) (b_ q)) q cP cG). - exact cK. Qed.
End Q.
Theorem tout gam bet : 0<=W -> -W<=gam<=W -> -W<=bet<=W -> exists x, Inv x /\ x 6%nat = m /\ om_ x = gam /\ om x = bet.
Proof. intros W0 Hg Hb. set (f := fun a b => om_ (X_ (a,b))-gam). set (g := fun a b => om (X_ (a,b))-bet). assert (Xe: forall a b, -1<=a<=1 -> -1<=b<=1 -> X_ (a,b) = S_ a b) by (intros a b Ha Hb'; unfold X_; cbn [fst snd]; now rewrite !cl_i).
 assert (Cg: forall a b, continuous (fun q:U2 => g (fst q) (snd q)) (a,b)). { intros a b. unfold g. apply cmo; [|apply cco]. apply (continuous_ext (fun q:U2 => om (X_ q))). intros [c d]. reflexivity. apply (om_c e 1 He mm1 U2 X_ (a,b) X_I (cX (a,b))). }
 assert (Cf: forall a b, continuous (fun q:U2 => f (fst q) (snd q)) (a,b)). { intros a b. unfold f. apply cmo; [|apply cco]. apply (continuous_ext (fun q:U2 => om_ (X_ q))). intros [c d]. reflexivity. unfold om_. apply (continuous_opp (V:=R_NormedModule) (fun q:U2 => om (rev (X_ q)))).
   apply (om_c e 1 He mm1 U2 (fun q => rev (X_ q)) (a,b)). intro q. apply rev_I,X_I. assert (Op: forall i, (i<8)%nat -> continuous (fun q => -X_ q i) (a,b)) by (intros i Hi; apply (continuous_opp (V:=R_NormedModule) (fun q:U2 => X_ q i)); now apply cX). apply c8; cbn [rev]. exact (cX (a,b) 0%nat ltac:(lia)). exact (Op 1%nat ltac:(lia)). exact (cX (a,b) 2%nat ltac:(lia)). exact (Op 3%nat ltac:(lia)). exact (cX (a,b) 4%nat ltac:(lia)). exact (cX (a,b) 5%nat ltac:(lia)). exact (cX (a,b) 6%nat ltac:(lia)). exact (Op 7%nat ltac:(lia)). }
 destruct (zero_commun f g Cf Cg) as [a [b [Ha [Hb' [E1 E2]]]]].
 - intros b Hb'. unfold g. rewrite Xe by lra. destruct (Req_dec b 0) as [->|N]. 2: { destruct (bord_g b ltac:(lra)) as [Q _]. lra. }
   assert (E: om (S_ 1 0) = om (y 0)). { destruct (ext_om m eps Hm Hp_ (S_ 1 0) (y 0)) as [E _]; auto. apply S_I; lra. unfold y. destruct (bon_ 1 0 ltac:(lra) ltac:(lra)) as [B _]. apply Etat_I; auto. ring. destruct debut_arc as [D1 [D2 D3]]. unfold P_,G_,W_ in B. rewrite Rabs_R0,(Rabs_right 1),(sg_p 0) in B by lra. unfold AP in *. rewrite D3 in *. rewrite D1,D2 in B. rewrite D1. replace (-(1*(1*(p1*0)))) with (p1*0) in B by ring. replace (1*AG 0+(1-1)*CG 0) with (AG 0) in B by ring. replace (1*(1*0+(1-1)*0)) with (-0) in B by ring. exact B.
     destruct debut_arc as [D1 [D2 D3]]. unfold S_,y. replace (P_ 1 0) with (AP 0) by (unfold P_,AP; rewrite Rabs_R0,D3; ring). replace (G_ 1 0) with (AG 0) by (unfold G_; rewrite Rabs_R0,Rabs_right by lra; ring). replace (W_ 1 0) with (-AW 0) by (unfold W_; rewrite Rabs_R0,D1,D2; ring). rewrite sg_p by lra. reflexivity. }
   rewrite E. pose proof (chemin 0 ltac:(lra)). lra.
 - intros b Hb'. unfold f. rewrite Xe by lra. destruct (bord_d b Hb') as [Q _]. lra.
 - intros b Hb'. unfold f. rewrite Xe by lra. destruct (Req_dec b 0) as [->|N]. 2: { destruct (bord_g b ltac:(lra)) as [_ Q]. lra. }
   pose proof (chemin 0 ltac:(lra)) as Q. assert (E: om_ (S_ (-1) 0) = om (y 0)). { destruct debut_arc as [D1 [D2 D3]]. assert (Iy: Inv (y 0)). { unfold y. destruct (bon_ 1 0 ltac:(lra) ltac:(lra)) as [B _]. apply Etat_I; auto. ring. unfold P_,G_,W_ in B. rewrite Rabs_R0,(Rabs_right 1),(sg_p 0) in B by lra. unfold AP in *. rewrite D3 in *. rewrite D1,D2 in B. rewrite D1. replace (-(1*(1*(p1*0)))) with (p1*0) in B by ring. replace (1*AG 0+(1-1)*CG 0) with (AG 0) in B by ring. replace (1*(1*0+(1-1)*0)) with (-0) in B by ring. exact B. }
     destruct (ext_om m eps Hm Hp_ (S_ (-1) 0) (mir (rev (y 0)))) as [_ E]. apply S_I; lra. now apply mir_I,rev_I. unfold S_,y. replace (P_ (-1) 0) with (AP 0) by (unfold P_,AP; rewrite Rabs_R0,D3; ring). replace (G_ (-1) 0) with (AG 0) by (unfold G_; rewrite Rabs_R0,Rabs_left by lra; ring). replace (W_ (-1) 0) with (-AW 0) by (unfold W_; rewrite Rabs_R0,D1,D2; ring). rewrite sg_n by lra.
       apply c8; cbn [mir rev Depart25.Etat]; try reflexivity; try ring. unfold AP. rewrite D3. ring. 
     rewrite E. destruct (om_mir e 1 He mm1 (rev (y 0)) (rev_I _ _ _ Iy)) as [_ ->]. destruct (om_rev e 1 He mm1 (y 0) Iy) as [_ ->]. ring. }
   rewrite E. lra.
 - intros b Hb'. unfold g. rewrite Xe by lra. destruct (bord_d b Hb') as [_ Q]. lra.
 - intros a Ha. unfold g. rewrite Xe by lra. destruct (coin_h a Ha) as [_ Q]. lra.
 - intros a Ha. unfold f,g. rewrite Xe by lra. destruct (coin_b a Ha) as [Q1 Q2]. lra.
 - exists (X_ (a,b)). split. apply X_I. split. reflexivity. split; apply Rminus_diag_uniq; [exact E1|exact E2]. Qed.
End C.
