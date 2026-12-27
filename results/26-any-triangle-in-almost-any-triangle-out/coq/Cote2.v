(* Un cote du mouvement, vu de la fin : si la fin (u,V) est assez proche de ce qui est predit, on sait dire de quel cote de la forme voulue elle tombe. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep Cote. Open Scope R_scope.
Definition z1c t := (t^2-1)/(1+t^2). Definition z2c t := 2*t/(1+t^2).
Lemma zb t : Rabs (z1c t)<=1 /\ Rabs (z2c t)<=1.
Proof. assert (0<1+t^2) by (pose proof (pow2_ge_0 t); lra). assert (E: z1c t^2+z2c t^2 = 1) by (unfold z1c,z2c; field; lra). split; apply car_le; nra. Qed.
Lemma zl t s : Rabs (z1c t-z1c s)<=2*Rabs (t-s) /\ Rabs (z2c t-z2c s)<=2*Rabs (t-s).
Proof. pose proof (pow2_ge_0 t) as t2. pose proof (pow2_ge_0 s) as s2. assert (D0: 0<(1+t^2)*(1+s^2)) by (apply Rmult_lt_0_compat; lra). assert (G: forall x, Rabs x<=(1+t^2)*(1+s^2) -> Rabs (2*(t-s)*(x/((1+t^2)*(1+s^2))))<=2*Rabs (t-s)).
 { intros x Hx. rewrite Rabs_mult. rewrite Rabs_mult,(Rabs_right 2) by lra. rewrite <- (Rmult_1_r (2*Rabs (t-s))) at 2. apply Rmult_le_compat_l. pose proof (Rabs_pos (t-s)). lra. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/((1+t^2)*(1+s^2)))) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rmult_le_reg_r with ((1+t^2)*(1+s^2)); auto. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 split. - replace (z1c t-z1c s) with (2*(t-s)*((t+s)/((1+t^2)*(1+s^2)))) by (unfold z1c; field; lra). apply G. apply ab_. pose proof (pow2_ge_0 (t-1)). pose proof (pow2_ge_0 (t+1)). pose proof (pow2_ge_0 (s-1)). pose proof (pow2_ge_0 (s+1)). nra.
 - replace (z2c t-z2c s) with (2*(t-s)*((1-t*s)/((1+t^2)*(1+s^2)))) by (unfold z2c; field; lra). apply G. apply ab_. pose proof (pow2_ge_0 (t-s)). pose proof (pow2_ge_0 (t+s)). nra. Qed.
Lemma Zz Mb P1 P2 l : 0<Mb -> Z1 Mb P1 P2 l = z1c (l*p P1 P2/Mb)*P1-z2c (l*p P1 P2/Mb)*P2 /\ Z2 Mb P1 P2 l = z1c (l*p P1 P2/Mb)*P2+z2c (l*p P1 P2/Mb)*P1.
Proof. intro H. set (q := p P1 P2). assert (0<Mb^2+(l*q)^2) by (pose proof (pow2_ge_0 (l*q)); assert (0<Mb^2) by (apply pow_lt; auto); lra). split; unfold Z1,Z2,z1c,z2c; fold q; field; split; lra. Qed.
Lemma Zn' Mb P1 P2 l : 0<Mb -> Z1 Mb P1 P2 l^2+Z2 Mb P1 P2 l^2 = P1^2+P2^2.
Proof. intro H. destruct (Zz Mb P1 P2 l H) as [-> ->]. set (t := l*p P1 P2/Mb). assert (0<1+t^2) by (pose proof (pow2_ge_0 t); lra). unfold z1c,z2c. field. lra. Qed.
Lemma Zm Mb P1 P2 l N : 0<Mb -> Rabs P1<=N -> Rabs P2<=N -> Rabs (Z1 Mb P1 P2 l)<=2*N /\ Rabs (Z2 Mb P1 P2 l)<=2*N.
Proof. intros H H1 H2. destruct (Zz Mb P1 P2 l H) as [-> ->]. destruct (zb (l*p P1 P2/Mb)) as [B1 B2]. replace (2*N) with (1*N+1*N) by ring. split. unfold Rminus. apply ab2. now apply abm. rewrite Rabs_Ropp. now apply abm. apply ab2; now apply abm. Qed.
Theorem Zlip Mb N Lb : 0<Mb -> 0<=N -> 0<=Lb -> exists C, 0<=C /\ forall P1 P2 Q1 Q2 l l' h, 0<=h -> Rabs P1<=N -> Rabs P2<=N -> Rabs Q1<=N -> Rabs Q2<=N -> Rabs l'<=Lb -> Rabs (P1-Q1)<=h -> Rabs (P2-Q2)<=h -> Rabs (l-l')<=h ->
 Rabs (Z1 Mb P1 P2 l-Z1 Mb Q1 Q2 l')<=C*h /\ Rabs (Z2 Mb P1 P2 l-Z2 Mb Q1 Q2 l')<=C*h.
Proof. intros HM HN HL. exists (4*N*(2*N+2*Lb)/Mb+2). assert (iM: 0</Mb) by now apply Rinv_0_lt_compat. assert (c0: 0<=4*N*(2*N+2*Lb)/Mb) by (unfold Rdiv; apply Rmult_le_pos; [apply Rmult_le_pos; lra|lra]). split. lra. intros P1 P2 Q1 Q2 l l' h Hh H1 H2 H3 H4 H5 H6 H7 H8.
 destruct (Zz Mb P1 P2 l HM) as [-> ->]. destruct (Zz Mb Q1 Q2 l' HM) as [-> ->]. set (t := l*p P1 P2/Mb). set (s := l'*p Q1 Q2/Mb).
 assert (Pp: Rabs (p P1 P2)<=2*N). { rewrite Rabs_right by (apply Rle_ge,nr0). eapply Rle_trans. apply nr_s. lra. } assert (Pq: Rabs (p P1 P2-p Q1 Q2)<=2*h). { eapply Rle_trans. apply nr_ec. eapply Rle_trans. apply nr_s. lra. }
 assert (Ts: Rabs (t-s)<=(2*N+2*Lb)*h/Mb). { unfold t,s. replace (l*p P1 P2/Mb-l'*p Q1 Q2/Mb) with (((l-l')*p P1 P2+l'*(p P1 P2-p Q1 Q2))*/Mb) by (field; lra). rewrite Rabs_mult,(Rabs_right (/Mb)) by lra. unfold Rdiv. apply Rmult_le_compat_r. lra. replace ((2*N+2*Lb)*h) with (h*(2*N)+Lb*(2*h)) by ring. apply ab2; now apply abm. }
 destruct (zl t s) as [L1 L2]. destruct (zb s) as [B1 B2]. set (T := (2*N+2*Lb)*h/Mb) in *. assert (E: (4*N*(2*N+2*Lb)/Mb+2)*h = 2*T*N+1*h+(2*T*N+1*h)) by (unfold T; field; lra). rewrite E. split.
 - replace (z1c t*P1-z2c t*P2-(z1c s*Q1-z2c s*Q2)) with ((z1c t-z1c s)*P1+z1c s*(P1-Q1)+(-(z2c t-z2c s)*P2+-z2c s*(P2-Q2))) by ring. repeat apply ab2; apply abm; auto; try rewrite Rabs_Ropp; auto; lra.
 - replace (z1c t*P2+z2c t*P1-(z1c s*Q2+z2c s*Q1)) with ((z1c t-z1c s)*P2+z1c s*(P2-Q2)+((z2c t-z2c s)*P1+z2c s*(P1-Q1))) by ring. repeat apply ab2; apply abm; auto; lra. Qed.
Section Bord.
Variables Mb kP kV P1 P2 b1 b2 lc : R. Hypotheses (HM : 0<Mb) (HkP : 0<kP) (HkV : 0<kV) (HP : 0<P1^2+P2^2) (Hb : 0<b1^2+b2^2).
Notation a1 := (Z1 Mb P1 P2 lc). Notation a2 := (Z2 Mb P1 P2 lc).
Definition ecart u1 u2 V1 V2 := V1^2+V2^2-(b1^2+b2^2)*(kP*(u1^2+u2^2)+kV*(V1^2+V2^2)).
Theorem bord : exists k0 C, 0<k0 /\ 0<C /\ forall k, 0<k<=k0 -> exists de, 0<de /\ forall X1 X2 y1 y2 l u1 u2 V1 V2 h, Rabs (X1-P1)<=de -> Rabs (X2-P2)<=de -> Rabs (y1-b1)<=de -> Rabs (y2-b2)<=de -> kP*(X1^2+X2^2)+kV*(y1^2+y2^2) = 1 ->
 0<=h<=de -> Rabs (u1-Z1 Mb X1 X2 l)<=h -> Rabs (u2-Z2 Mb X1 X2 l)<=h -> Rabs (V1-y1)<=h -> Rabs (V2-y2)<=h -> Rabs (l-lc)<=3/2*k ->
 0<re_ a1 a2 b1 b2 u1 u2 V1 V2 /\ (Rabs (l-(lc-k))<=k/2 -> 0<im_ a1 a2 b1 b2 u1 u2 V1 V2) /\ (Rabs (l-(lc+k))<=k/2 -> im_ a1 a2 b1 b2 u1 u2 V1 V2<0) /\ Rabs (ecart u1 u2 V1 V2-((y1^2+y2^2)-(b1^2+b2^2)))<=C*h.
Proof. destruct (face Mb P1 P2 b1 b2 lc HM HP Hb) as [k1 [k10 F]]. set (N := 2*(Rabs P1+Rabs P2+Rabs b1+Rabs b2+2)). pose proof (Rabs_pos P1) as p1_. pose proof (Rabs_pos P2) as p2_. pose proof (Rabs_pos b1) as b1_. pose proof (Rabs_pos b2) as b2_. assert (N4: 4<=N) by (unfold N; lra). assert (N3: 0<16*N^3) by (assert (0<N^3) by (apply pow_lt; lra); lra).
 destruct (Zlip Mb N (Rabs lc+1) HM ltac:(lra) ltac:(pose proof (Rabs_pos lc); lra)) as [CZ [CZ0 ZL]]. set (A := (P1^2+P2^2)*(b1^2+b2^2)). assert (A0: 0<A) by now apply Rmult_lt_0_compat.
 set (Bq := b1^2+b2^2) in *. set (C := 4*N+Bq*(4*N*kP+4*N*kV)+1). assert (C0: 0<C). { unfold C. assert (0<=4*N*kP) by (apply Rmult_le_pos; lra). assert (0<=4*N*kV) by (apply Rmult_le_pos; lra). assert (0<=Bq*(4*N*kP+4*N*kV)) by (apply Rmult_le_pos; lra). lra. }
 set (kz := A/(4*(16*N^3)*(CZ+1)*2)). assert (kz0: 0<kz) by (apply Rdiv_lt_0_compat; auto; repeat apply Rmult_lt_0_compat; lra). exists (Rmin k1 (Rmin (1/2) kz)),C. split. repeat apply Rmin_glb_lt; lra. split; auto. intros k [Hk0 Hk].
 pose proof (Rmin_l k1 (Rmin (1/2) kz)) as m1. pose proof (Rmin_r k1 (Rmin (1/2) kz)) as m2. pose proof (Rmin_l (1/2) kz) as m3. pose proof (Rmin_r (1/2) kz) as m4. destruct (F k ltac:(lra)) as [mu [mu0 Fk]].
 set (d1 := mu/(2*(16*N^3)*(CZ+3))). assert (d10: 0<d1) by (apply Rdiv_lt_0_compat; auto; repeat apply Rmult_lt_0_compat; lra). set (d2 := A/(4*(16*N^3)*(CZ+3))). assert (d20: 0<d2) by (apply Rdiv_lt_0_compat; auto; repeat apply Rmult_lt_0_compat; lra).
 exists (Rmin (1/2) (Rmin d1 d2)). split. repeat apply Rmin_glb_lt; lra. intros X1 X2 y1 y2 l u1 u2 V1 V2 h H1 H2 H3 H4 E H5 H6 H7 H8 H9 H10. pose proof (Rmin_l (1/2) (Rmin d1 d2)) as n1. pose proof (Rmin_r (1/2) (Rmin d1 d2)) as n2. pose proof (Rmin_l d1 d2) as n3. pose proof (Rmin_r d1 d2) as n4. set (de := Rmin (1/2) (Rmin d1 d2)) in *.
 assert (Bd: forall x x' b, Rabs (x-x')<=b -> b<=1/2 -> Rabs x<=Rabs x'+1/2). { intros x x' b Hx Hb'. replace x with (x'+(x-x')) by ring. eapply Rle_trans. apply Rabs_triang. lra. }
 set (N' := N/2-1). assert (NX1: Rabs X1<=N') by (pose proof (Bd _ _ _ H1 n1); unfold N',N; lra). assert (NX2: Rabs X2<=N') by (pose proof (Bd _ _ _ H2 n1); unfold N',N; lra). assert (NP1: Rabs P1<=N') by (unfold N',N; lra). assert (NP2: Rabs P2<=N') by (unfold N',N; lra). assert (Nb1: Rabs b1<=N) by (unfold N; lra). assert (Nb2: Rabs b2<=N) by (unfold N; lra).
 assert (Ny1: Rabs y1<=N-1) by (pose proof (Bd _ _ _ H3 n1); unfold N; lra). assert (Ny2: Rabs y2<=N-1) by (pose proof (Bd _ _ _ H4 n1); unfold N; lra). destruct (Zm Mb X1 X2 l N' HM NX1 NX2) as [Nz1 Nz2]. replace (2*N') with (N-2) in * by (unfold N'; field). assert (hh: h<=1/2) by lra.
 assert (Nu1: Rabs u1<=N) by (pose proof (Bd _ _ _ H6 hh); lra). assert (Nu2: Rabs u2<=N) by (pose proof (Bd _ _ _ H7 hh); lra). assert (NV1: Rabs V1<=N) by (pose proof (Bd _ _ _ H8 hh); lra). assert (NV2: Rabs V2<=N) by (pose proof (Bd _ _ _ H9 hh); lra).
 destruct (Zm Mb P1 P2 lc N' HM NP1 NP2) as [Na1 Na2]. destruct (Zm Mb P1 P2 l N' HM NP1 NP2) as [Nc1 Nc2]. replace (2*N') with (N-2) in * by (unfold N'; field). assert (Hl: Rabs l<=Rabs lc+1). { replace l with (lc+(l-lc)) by ring. eapply Rle_trans. apply Rabs_triang. lra. }
 assert (NN: N'<=N) by (unfold N'; lra). destruct (ZL X1 X2 P1 P2 l l de ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) Hl H1 H2 ltac:(rewrite Rminus_diag_eq,Rabs_R0 by auto; lra)) as [D1 D2].
 assert (Sm: forall d a b c, Rabs (a-b)<=h -> Rabs (b-c)<=d -> Rabs (a-c)<=d+de). { intros d a b c Ha Hb'. replace (a-c) with ((a-b)+(b-c)) by ring. eapply Rle_trans. apply Rabs_triang. lra. }
 assert (CZd: 0<=CZ*de) by (apply Rmult_le_pos; lra). set (e1 := (CZ+3)*de). assert (Ee: CZ*de+de<=e1 /\ de+de<=e1 /\ 0<=e1) by (unfold e1; lra).
 assert (G1: Rabs (im_ a1 a2 b1 b2 u1 u2 V1 V2-im_ a1 a2 b1 b2 (Z1 Mb P1 P2 l) (Z2 Mb P1 P2 l) b1 b2)<=16*N^3*e1).
 { apply lip_; auto; try lra. pose proof (Sm _ _ _ _ H6 D1). lra. pose proof (Sm _ _ _ _ H7 D2). lra. pose proof (Sm _ _ _ _ H8 H3). lra. pose proof (Sm _ _ _ _ H9 H4). lra. }
 assert (Mu: 16*N^3*e1<=mu/2). { apply Rle_trans with (16*N^3*((CZ+3)*d1)). apply Rmult_le_compat_l. lra. unfold e1. apply Rmult_le_compat_l; lra. right. unfold d1. field. split; lra. }
 set (h2 := 3/2*k). destruct (ZL P1 P2 P1 P2 l lc h2 ltac:(unfold h2; lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(pose proof (Rabs_pos lc); lra) ltac:(rewrite Rminus_diag_eq,Rabs_R0 by auto; unfold h2; lra) ltac:(rewrite Rminus_diag_eq,Rabs_R0 by auto; unfold h2; lra) H10) as [D3 D4].
 assert (G2: Rabs (re_ a1 a2 b1 b2 (Z1 Mb P1 P2 l) (Z2 Mb P1 P2 l) b1 b2-re_ a1 a2 b1 b2 a1 a2 b1 b2)<=16*N^3*(CZ*h2)).
 { assert (0<=CZ*h2) by (apply Rmult_le_pos; unfold h2; lra). apply lip_; auto; try lra; rewrite Rminus_diag_eq,Rabs_R0 by auto; lra. }
 assert (G3: Rabs (re_ a1 a2 b1 b2 u1 u2 V1 V2-re_ a1 a2 b1 b2 (Z1 Mb P1 P2 l) (Z2 Mb P1 P2 l) b1 b2)<=16*N^3*e1).
 { apply lip_; auto; try lra. pose proof (Sm _ _ _ _ H6 D1). lra. pose proof (Sm _ _ _ _ H7 D2). lra. pose proof (Sm _ _ _ _ H8 H3). lra. pose proof (Sm _ _ _ _ H9 H4). lra. }
 assert (M2: 16*N^3*e1<=A/4). { apply Rle_trans with (16*N^3*((CZ+3)*d2)). apply Rmult_le_compat_l. lra. unfold e1. apply Rmult_le_compat_l; lra. right. unfold d2. field. split; lra. }
 assert (M3: 16*N^3*(CZ*h2)<=A/4). { apply Rle_trans with (16*N^3*((CZ+1)*(2*kz))). apply Rmult_le_compat_l. lra. apply Rmult_le_compat; unfold h2; lra. right. unfold kz. field. split; lra. }
 split; [|split; [|split]].
 - rewrite re_b in G2. rewrite (Zn' Mb P1 P2 lc HM) in G2. fold Bq A in G2. apply ab_ in G2. apply ab_ in G3. lra.
 - intro Hq. destruct (Fk l) as [Q _]. specialize (Q Hq). apply ab_ in G1. lra. - intro Hq. destruct (Fk l) as [_ Q]. specialize (Q Hq). apply ab_ in G1. lra.
 - assert (Pz: kP*(Z1 Mb X1 X2 l^2+Z2 Mb X1 X2 l^2)+kV*(y1^2+y2^2) = 1) by (rewrite (Zn' Mb X1 X2 l HM); auto).
   assert (Sq: forall x x', Rabs x<=N -> Rabs x'<=N -> Rabs (x-x')<=h -> Rabs (x^2-x'^2)<=2*N*h). { intros x x' Hx Hx' Hd. replace (x^2-x'^2) with ((x-x')*(x+x')) by ring. replace (2*N*h) with (h*(N+N)) by ring. apply abm; auto. now apply ab2. }
   assert (Q1: Rabs ((V1^2+V2^2)-(y1^2+y2^2))<=4*N*h). { replace ((V1^2+V2^2)-(y1^2+y2^2)) with ((V1^2-y1^2)+(V2^2-y2^2)) by ring. replace (4*N*h) with (2*N*h+2*N*h) by ring. apply ab2; apply Sq; auto; lra. }
   assert (Q2: Rabs ((u1^2+u2^2)-(Z1 Mb X1 X2 l^2+Z2 Mb X1 X2 l^2))<=4*N*h). { replace ((u1^2+u2^2)-(Z1 Mb X1 X2 l^2+Z2 Mb X1 X2 l^2)) with ((u1^2-Z1 Mb X1 X2 l^2)+(u2^2-Z2 Mb X1 X2 l^2)) by ring. replace (4*N*h) with (2*N*h+2*N*h) by ring. apply ab2; apply Sq; auto; lra. }
   unfold ecart. fold Bq. replace (V1^2+V2^2-Bq*(kP*(u1^2+u2^2)+kV*(V1^2+V2^2))-(y1^2+y2^2-Bq)) with (((V1^2+V2^2)-(y1^2+y2^2))+-Bq*(kP*((u1^2+u2^2)-(Z1 Mb X1 X2 l^2+Z2 Mb X1 X2 l^2))+kV*((V1^2+V2^2)-(y1^2+y2^2)))-Bq*(kP*(Z1 Mb X1 X2 l^2+Z2 Mb X1 X2 l^2)+kV*(y1^2+y2^2)-1)) by ring. rewrite Pz. replace (Bq*(1-1)) with 0 by ring. rewrite Rminus_0_r.
   apply Rle_trans with (4*N*h+Bq*(kP*(4*N*h)+kV*(4*N*h))). apply ab2; auto. apply abm. rewrite Rabs_Ropp,Rabs_right; lra. apply ab2; apply abm; auto; rewrite Rabs_right; lra. unfold C. nra. Qed.
End Bord.
