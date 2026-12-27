(* Un cote (avenir ou passe) : u est la vitesse finale d'un corps de la paire par rapport a l'autre, V celle du troisieme corps par rapport au centre de masse.
   On compare (u,V) a une forme voulue (a,b), ou a = Z(P,l0) est la sortie ideale et b la vitesse ideale du troisieme corps. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep. Open Scope R_scope.
Section C.
Variables a1 a2 b1 b2 : R.
Definition re_ u1 u2 V1 V2 := (u1*V1+u2*V2)*(a1*b1+a2*b2)+(u2*V1-u1*V2)*(a2*b1-a1*b2).
Definition im_ u1 u2 V1 V2 := (u2*V1-u1*V2)*(a1*b1+a2*b2)-(u1*V1+u2*V2)*(a2*b1-a1*b2).
Variable N : R. Hypothesis HN : 0<=N.
Lemma pr2 x y x' y' h : 0<=h -> Rabs x<=N -> Rabs y<=N -> Rabs x'<=N -> Rabs y'<=N -> Rabs (x-x')<=h -> Rabs (y-y')<=h -> Rabs (x*y-x'*y')<=2*N*h.
Proof. intros Hh H1 H2 H3 H4 H5 H6. replace (x*y-x'*y') with ((x-x')*y+x'*(y-y')) by ring. replace (2*N*h) with (h*N+N*h) by ring. apply ab2; now apply abm. Qed.
Hypotheses (A1 : Rabs a1<=N) (A2 : Rabs a2<=N) (B1 : Rabs b1<=N) (B2 : Rabs b2<=N).
Lemma cst_ : Rabs (a1*b1+a2*b2)<=2*N^2 /\ Rabs (a2*b1-a1*b2)<=2*N^2.
Proof. split. replace (2*N^2) with (N*N+N*N) by ring. apply ab2; now apply abm. replace (2*N^2) with (N*N+N*N) by ring. unfold Rminus. apply ab2; [now apply abm|]. rewrite Rabs_Ropp. now apply abm. Qed.
Lemma lip_ u1 u2 V1 V2 z1 z2 y1 y2 h : 0<=h -> Rabs u1<=N -> Rabs u2<=N -> Rabs V1<=N -> Rabs V2<=N -> Rabs z1<=N -> Rabs z2<=N -> Rabs y1<=N -> Rabs y2<=N ->
 Rabs (u1-z1)<=h -> Rabs (u2-z2)<=h -> Rabs (V1-y1)<=h -> Rabs (V2-y2)<=h -> Rabs (im_ u1 u2 V1 V2-im_ z1 z2 y1 y2)<=16*N^3*h /\ Rabs (re_ u1 u2 V1 V2-re_ z1 z2 y1 y2)<=16*N^3*h.
Proof. intros Hh U1 U2 W1 W2 Z1 Z2 Y1 Y2 D1 D2 D3 D4. destruct cst_ as [K1 K2]. set (r := a1*b1+a2*b2) in *. set (i := a2*b1-a1*b2) in *.
 pose proof (pr2 _ _ _ _ h Hh U1 W1 Z1 Y1 D1 D3) as P1. pose proof (pr2 _ _ _ _ h Hh U2 W2 Z2 Y2 D2 D4) as P2. pose proof (pr2 _ _ _ _ h Hh U2 W1 Z2 Y1 D2 D3) as P3. pose proof (pr2 _ _ _ _ h Hh U1 W2 Z1 Y2 D1 D4) as P4.
 assert (S1: Rabs ((u1*V1+u2*V2)-(z1*y1+z2*y2))<=4*N*h). { replace ((u1*V1+u2*V2)-(z1*y1+z2*y2)) with ((u1*V1-z1*y1)+(u2*V2-z2*y2)) by ring. replace (4*N*h) with (2*N*h+2*N*h) by ring. now apply ab2. }
 assert (S2: Rabs ((u2*V1-u1*V2)-(z2*y1-z1*y2))<=4*N*h). { replace ((u2*V1-u1*V2)-(z2*y1-z1*y2)) with ((u2*V1-z2*y1)+-(u1*V2-z1*y2)) by ring. replace (4*N*h) with (2*N*h+2*N*h) by ring. apply ab2; auto. now rewrite Rabs_Ropp. }
 unfold im_,re_. fold r i. replace (16*N^3*h) with (4*N*h*(2*N^2)+4*N*h*(2*N^2)) by ring. split.
 - replace ((u2*V1-u1*V2)*r-(u1*V1+u2*V2)*i-((z2*y1-z1*y2)*r-(z1*y1+z2*y2)*i)) with (((u2*V1-u1*V2)-(z2*y1-z1*y2))*r+-((u1*V1+u2*V2)-(z1*y1+z2*y2))*i) by ring. apply ab2; apply abm; auto. now rewrite Rabs_Ropp.
 - replace ((u1*V1+u2*V2)*r+(u2*V1-u1*V2)*i-((z1*y1+z2*y2)*r+(z2*y1-z1*y2)*i)) with (((u1*V1+u2*V2)-(z1*y1+z2*y2))*r+((u2*V1-u1*V2)-(z2*y1-z1*y2))*i) by ring. apply ab2; apply abm; auto. Qed.
Lemma im_b z1 z2 : im_ z1 z2 b1 b2 = (b1^2+b2^2)*(z2*a1-z1*a2). Proof. unfold im_. ring. Qed.
Lemma re_b : re_ a1 a2 b1 b2 = (a1^2+a2^2)*(b1^2+b2^2). Proof. unfold re_. ring. Qed.
(* une forme qui a les bons nombres est la bonne, a une rotation et un agrandissement pres *)
Theorem forme kP kV E u1 u2 V1 V2 : 0<kP -> 0<E -> 0<b1^2+b2^2 -> kP*(a1^2+a2^2)+kV*(b1^2+b2^2) = 1 -> kP*(u1^2+u2^2)+kV*(V1^2+V2^2) = E -> V1^2+V2^2 = (b1^2+b2^2)*E -> im_ u1 u2 V1 V2 = 0 -> 0<re_ u1 u2 V1 V2 ->
 exists c s, c^2+s^2 = 1 /\ (u1 = sqrt E*(c*a1-s*a2) /\ u2 = sqrt E*(s*a1+c*a2)) /\ (V1 = sqrt E*(c*b1-s*b2) /\ V2 = sqrt E*(s*b1+c*b2)).
Proof. intros Hk HE Hb N1 E1 E2 I0 R0. set (e := sqrt E). assert (e0: 0<e) by now apply sqrt_lt_R0. assert (ee: e*e = E) by (apply sqrt_sqrt; lra). set (B := b1^2+b2^2) in *. set (A := a1^2+a2^2) in *. set (c := (V1*b1+V2*b2)/(e*B)). set (s := (V2*b1-V1*b2)/(e*B)). exists c,s.
 assert (E3: V1^2+V2^2 = B*(e*e)) by now rewrite ee. assert (EV1: V1 = e*(c*b1-s*b2)). { unfold c,s. replace (e*((V1*b1+V2*b2)/(e*B)*b1-(V2*b1-V1*b2)/(e*B)*b2)) with (V1*(b1^2+b2^2)/B) by (field; lra). fold B. field. lra. } assert (EV2: V2 = e*(s*b1+c*b2)). { unfold c,s. replace (e*((V2*b1-V1*b2)/(e*B)*b1+(V1*b1+V2*b2)/(e*B)*b2)) with (V2*(b1^2+b2^2)/B) by (field; lra). fold B. field. lra. }
 assert (cs: c^2+s^2 = 1). { unfold c,s. replace (((V1*b1+V2*b2)/(e*B))^2+((V2*b1-V1*b2)/(e*B))^2) with ((V1^2+V2^2)*(b1^2+b2^2)/(B*B*(e*e))) by (field; lra). fold B. rewrite E3. field. lra. }
 assert (EU: u1^2+u2^2 = E*A). { apply Rmult_eq_reg_l with kP; [|lra]. replace (kP*(E*A)) with (E*(kP*A+kV*B)-kV*(B*E)) by ring. rewrite N1,<- E2. lra. }
 set (r := u1*V1+u2*V2). set (i := u2*V1-u1*V2). set (r' := a1*b1+a2*b2). set (i' := a2*b1-a1*b2). assert (I1: i*r' = r*i') by (unfold im_ in I0; fold r i r' i' in I0; lra). assert (R1: 0<r*r'+i*i') by exact R0.
 assert (N2: r^2+i^2 = (E*A)*(B*E)). { unfold r,i. replace ((u1*V1+u2*V2)^2+(u2*V1-u1*V2)^2) with ((u1^2+u2^2)*(V1^2+V2^2)) by ring. rewrite EU,E2. ring. } assert (N3: r'^2+i'^2 = A*B) by (unfold r',i',A,B; ring).
 (* r = E r', i = E i' *)
 assert (AB: 0<A*B). { destruct (Rle_or_lt (A*B) 0); auto. exfalso. assert (r'^2+i'^2 = 0) by (pose proof (pow2_ge_0 r'); pose proof (pow2_ge_0 i'); lra). assert (r' = 0) by nra. assert (i' = 0) by nra. rewrite H1,H2 in R1. lra. }
 assert (T0: (r*r'+i*i')^2 = (E*(A*B))^2). { replace ((r*r'+i*i')^2) with ((r^2+i^2)*(r'^2+i'^2)-(i*r'-r*i')^2) by ring. rewrite N2,N3,I1. ring. } assert (T: r*r'+i*i' = E*(A*B)). { assert (0<E*(A*B)) by now apply Rmult_lt_0_compat. nra. }
 assert (Rr: r = E*r'). { apply Rmult_eq_reg_r with (A*B); [|lra]. rewrite <- N3 at 1. replace (r*(r'^2+i'^2)) with (r'*(r*r'+i*i')-i'*(i*r'-r*i')) by ring. rewrite T,I1. ring. } assert (Ri: i = E*i'). { apply Rmult_eq_reg_r with (A*B); [|lra]. rewrite <- N3 at 1. replace (i*(r'^2+i'^2)) with (i'*(r*r'+i*i')+r'*(i*r'-r*i')) by ring. rewrite T,I1. ring. }
 split; auto. split; [|auto]. assert (BE: 0<B*(e*e)) by (apply Rmult_lt_0_compat; [auto|nra]). split.
 - apply Rmult_eq_reg_r with (B*(e*e)); [|lra]. rewrite <- E3 at 1. replace (u1*(V1^2+V2^2)) with (r*V1-i*V2) by (unfold r,i; ring). rewrite Rr,Ri. rewrite EV1,EV2. rewrite <- ee. unfold r',i',B. ring.
 - apply Rmult_eq_reg_r with (B*(e*e)); [|lra]. rewrite <- E3 at 1. replace (u2*(V1^2+V2^2)) with (r*V2+i*V1) by (unfold r,i; ring). rewrite Rr,Ri. rewrite EV1,EV2. rewrite <- ee. unfold r',i',B. ring. Qed.
End C.
(* le signe, quand le moment cinetique n'est pas tout a fait le bon *)
Lemma tourne Mb P1 P2 l l' : 0<Mb -> let T := l*p P1 P2 in let S := l'*p P1 P2 in Z2 Mb P1 P2 l*Z1 Mb P1 P2 l'-Z1 Mb P1 P2 l*Z2 Mb P1 P2 l' = (P1^2+P2^2)*(2*Mb*(S-T)*(T*S+Mb^2))/((Mb^2+T^2)*(Mb^2+S^2)).
Proof. intros HM T S. unfold Z1,Z2. fold T S. replace (2*l*p P1 P2) with (2*T) by (unfold T; ring). replace (2*l'*p P1 P2) with (2*S) by (unfold S; ring). assert (0<Mb^2) by now apply pow_lt. pose proof (pow2_ge_0 T). pose proof (pow2_ge_0 S). field. split; lra. Qed.
Section Face.
Variables Mb P1 P2 b1 b2 lc : R. Hypotheses (HM : 0<Mb) (HP : 0<P1^2+P2^2) (Hb : 0<b1^2+b2^2).
Notation a1 := (Z1 Mb P1 P2 lc). Notation a2 := (Z2 Mb P1 P2 lc).
Theorem face : exists k0, 0<k0 /\ forall k, 0<k<=k0 -> exists mu, 0<mu /\ forall l, (Rabs (l-(lc-k))<=k/2 -> mu<=im_ a1 a2 b1 b2 (Z1 Mb P1 P2 l) (Z2 Mb P1 P2 l) b1 b2) /\ (Rabs (l-(lc+k))<=k/2 -> im_ a1 a2 b1 b2 (Z1 Mb P1 P2 l) (Z2 Mb P1 P2 l) b1 b2<=-mu).
Proof. assert (p0: 0<p P1 P2) by now apply nr_p. set (q := p P1 P2) in *. set (S := lc*q). pose proof (Rabs_pos S) as S0. assert (M2: 0<Mb^2) by now apply pow_lt. set (Dm := (Mb^2+(Rabs S+Mb^2)^2)*(Mb^2+S^2)). assert (D0: 0<Dm) by (apply Rmult_lt_0_compat; [pose proof (pow2_ge_0 (Rabs S+Mb^2))|pose proof (pow2_ge_0 S)]; lra).
 assert (Dq: 0<3*q*(Rabs S+1)) by (apply Rmult_lt_0_compat; lra). exists (Mb^2/(3*q*(Rabs S+1))). split. now apply Rdiv_lt_0_compat. intros k [Hk Hk0].
 set (N := (P1^2+P2^2)*(Mb*k*q*Mb^2/2)). assert (N0: 0<N) by (unfold N; apply Rmult_lt_0_compat; auto; apply Rdiv_lt_0_compat; [|lra]; repeat apply Rmult_lt_0_compat; auto; lra). exists ((b1^2+b2^2)*(N/Dm)). split. apply Rmult_lt_0_compat; auto. now apply Rdiv_lt_0_compat.
 assert (Kq: 3*(k*q)*(Rabs S+1)<=Mb^2). { apply Rle_trans with (Mb^2/(3*q*(Rabs S+1))*(3*q*(Rabs S+1))). replace (3*(k*q)*(Rabs S+1)) with (k*(3*q*(Rabs S+1))) by ring. apply Rmult_le_compat_r; lra. right. field. lra. } assert (kq0: 0<k*q) by now apply Rmult_lt_0_compat.
 assert (Cr: forall l d, d = S-l*q -> k*q/2<=Rabs d<=3*(k*q)/2 -> Mb^2/2<=l*q*S+Mb^2 /\ 0<(Mb^2+(l*q)^2)*(Mb^2+S^2)<=Dm).
 { intros l d Ed Hd'. assert (T: l*q = S-d) by lra. rewrite T. assert (A: Rabs (S*d)<=Mb^2/2). { rewrite Rabs_mult. apply Rle_trans with (Rabs S*(3*(k*q)/2)). apply Rmult_le_compat_l; lra. nra. } apply ab_ in A. split. replace ((S-d)*S+Mb^2) with (S^2-S*d+Mb^2) by ring. pose proof (pow2_ge_0 S). lra.
   assert (B: (S-d)^2<=(Rabs S+Mb^2)^2). { rewrite <- (pow2_abs (S-d)). apply pow_incr. split. apply Rabs_pos. unfold Rminus. eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. nra. } pose proof (pow2_ge_0 (S-d)). pose proof (pow2_ge_0 S). split. apply Rmult_lt_0_compat; lra. unfold Dm. apply Rmult_le_compat_r; lra. }
 assert (Fo: forall l, im_ a1 a2 b1 b2 (Z1 Mb P1 P2 l) (Z2 Mb P1 P2 l) b1 b2 = (b1^2+b2^2)*((P1^2+P2^2)*(2*Mb*(S-l*q)*(l*q*S+Mb^2))/((Mb^2+(l*q)^2)*(Mb^2+S^2)))) by (intro l; rewrite im_b,(tourne Mb P1 P2 l lc HM); reflexivity).
 assert (Pos: forall l d s, d = S-l*q -> k*q/2<=s*d<=3*(k*q)/2 -> (s=1\/s=-1) -> N/Dm<=s*((P1^2+P2^2)*(2*Mb*(S-l*q)*(l*q*S+Mb^2))/((Mb^2+(l*q)^2)*(Mb^2+S^2)))).
 { intros l d s Ed Hd' Hs. assert (Ad: Rabs d = s*d) by (destruct Hs as [->| ->]; [rewrite Rabs_right|rewrite Rabs_left]; lra). destruct (Cr l d Ed ltac:(lra)) as [C1 [C2 C3]]. rewrite <- Ed. set (E := (Mb^2+(l*q)^2)*(Mb^2+S^2)) in *. replace (s*((P1^2+P2^2)*(2*Mb*d*(l*q*S+Mb^2))/E)) with ((P1^2+P2^2)*(2*Mb*(s*d)*(l*q*S+Mb^2))*/E) by (unfold Rdiv; ring).
   unfold Rdiv at 1. apply Rmult_le_compat. lra. apply Rlt_le. now apply Rinv_0_lt_compat. unfold N. apply Rmult_le_compat_l. lra. apply Rle_trans with (2*Mb*(k*q/2)*(Mb^2/2)). right. field. apply Rmult_le_compat; try lra. apply Rmult_le_pos; [|lra]. lra. apply Rmult_le_compat_l; lra. apply Rinv_le_contravar; auto. }
 intro l. rewrite (Fo l). split; intro Hl; apply ab_ in Hl.
 - apply Rmult_le_compat_l. lra. pose proof (Pos l (S-l*q) 1 eq_refl) as Q. rewrite !Rmult_1_l in Q. apply Q; auto. unfold S. replace (lc*q-l*q) with ((lc-l)*q) by ring. split; nra.
 - replace (-((b1^2+b2^2)*(N/Dm))) with ((b1^2+b2^2)*-(N/Dm)) by ring. apply Rmult_le_compat_l. lra. pose proof (Pos l (S-l*q) (-1) eq_refl) as Q. assert (Q': k*q/2<=-1*(S-l*q)<=3*(k*q)/2) by (unfold S; replace (-1*(lc*q-l*q)) with ((l-lc)*q) by ring; split; nra). specialize (Q Q' (or_intror eq_refl)). lra. Qed.
End Face.
