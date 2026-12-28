(* Les deux theoremes, dans les mots de Mirror.v. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Topo1 Vis Prog26 Outil26 Flot26 Fam26 Base30 Chaine30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Voisin30 Vol30 Bornes30 Exact Triangles Absolu Angle Final30 Spin31 Coupe31 Signe31 Choc31 Generic31 Strict31 Final31 AnyPair Echange33 Paires33 Strict33 Mirror. Import ListNotations. Open Scope R_scope.
Theorem uniteG h A B : 0<h -> triangle 1 1 1 h A -> triangle 1 1 1 h B -> (forall eps, 0<eps -> Mvt (fun i:nat => -Rl_ A i) (Rl_ B) eps) -> forall eta, 0<eta ->
 exists A' B', triangle 1 1 1 h A' /\ triangle 1 1 1 h B' /\ close eta A' A /\ close eta B' B /\ flies 1 1 1 h A' B'.
Proof. intros Hh TA TB HQ eta et0. destruct (tri_ns h A TA) as [nA Ka]. destruct (tri_ns h B TB) as [nB Kb]. destruct (Bd__ A) as [a1 Ra_]. destruct (Bd__ B) as [b1 Rb_]. set (ra := Rl_ A) in *. set (rb := Rl_ B) in *.
 set (Bd := Bd_ A+Bd_ B). assert (Bd1: 1<=Bd) by (unfold Bd; lra). assert (Ra: forall i, (i<4)%nat -> Rabs (ra i)<=Bd) by (intros i Hi; pose proof (Ra_ i Hi); unfold Bd; lra). assert (Rb: forall i, (i<4)%nat -> Rabs (rb i)<=Bd) by (intros i Hi; pose proof (Rb_ i Hi); unfold Bd; lra).
 set (V := 2*Bd+1). destruct (Kq_lip 1 1 1 R01 R01 R01 V ltac:(unfold V; lra)) as [L [L0 HL]].
 destruct (min3 (fun e => Rmin (ns e ra) (ns e rb))) as [c [c1 [c2 _]]]. cbv beta in c1,c2. assert (c0: 0<c) by (apply c2; intros e He; apply Rmin_glb_lt; auto). assert (Hc: forall e, (e<3)%nat -> c<=ns e ra /\ c<=ns e rb). { intros e He. pose proof (c1 e He). pose proof (Rmin_l (ns e ra) (ns e rb)). pose proof (Rmin_r (ns e ra) (ns e rb)). lra. }
 set (ka := Rmin (1/2) (eta/(32*Bd))). pose proof (Rmin_l (1/2) (eta/(32*Bd))) as k1. pose proof (Rmin_r (1/2) (eta/(32*Bd))) as k2. fold ka in k1,k2. assert (k0: 0<ka) by (apply Rmin_glb_lt; [lra|apply Rdiv_lt_0_compat; lra]). assert (kB: ka*Bd<=eta/32). { apply Rle_trans with (eta/(32*Bd)*Bd). apply Rmult_le_compat_r; lra. right. field. lra. }
 set (e1 := Rmin (Rmin 1 (eta/16)) (Rmin (h*ka/(L+1)) (c/8))). pose proof (Rmin_l (Rmin 1 (eta/16)) (Rmin (h*ka/(L+1)) (c/8))) as g1. pose proof (Rmin_r (Rmin 1 (eta/16)) (Rmin (h*ka/(L+1)) (c/8))) as g2. pose proof (Rmin_l 1 (eta/16)) as g3. pose proof (Rmin_r 1 (eta/16)) as g4. pose proof (Rmin_l (h*ka/(L+1)) (c/8)) as g5. pose proof (Rmin_r (h*ka/(L+1)) (c/8)) as g6. fold e1 in g1,g2. assert (hk: 0<h*ka) by now apply Rmult_lt_0_compat. assert (e10: 0<e1) by (repeat apply Rmin_glb_lt; try lra; apply Rdiv_lt_0_compat; lra).
 assert (Le: L*e1<=h*ka). { apply Rle_trans with ((L+1)*(h*ka/(L+1))). apply Rmult_le_compat; lra. right. field. lra. }
 set (x := fun i:nat => -ra i). assert (Kx: K1 x = h) by (rewrite <- Ka; unfold x; rewrite !K1_e; field).
 destruct (HQ e1 e10) as [F [E [lm [lp [G Hl]]]]]. set (um := fun i:nat => -lm i).
 assert (Um: forall i, (i<4)%nat -> Rabs (um i-ra i)<=e1). { intros i Hi. destruct (Hl i Hi) as [[a _] _]. unfold x in a. unfold um. replace (-lm i-ra i) with (-(lm i- -ra i)) by ring. now rewrite Rabs_Ropp. }
 assert (Up: forall i, (i<4)%nat -> Rabs (lp i-rb i)<=e1) by (intros i Hi; exact (proj2 (proj1 (Hl i Hi)))).
 assert (Ps: forall e, (e<3)%nat -> 0<ns e um /\ 0<ns e lp). { intros e He. pose proof (ns_lip e um ra e1 Um) as a. pose proof (ns_lip e lp rb e1 Up) as b. destruct (Hc e He). apply Rabs_le_between in a. apply Rabs_le_between in b. lra. }
 destruct (relatif 1 1 1 R01 R01 R01 E F um lp G) as [E1 [E2 Fl]]; auto. { intros i Hi. destruct (Hl i Hi) as [_ [a b]]. auto. }
 set (h1 := K1 um) in *. assert (H1: Rabs (h1-h)<=h*ka). { replace (h1-h) with (h1-K1 ra) by (rewrite Ka; reflexivity). eapply Rle_trans; [|exact Le]. apply HL; auto; try lra. intros i Hi. pose proof (Um i Hi) as a. pose proof (Ra i Hi) as b. apply Rabs_le_between in a. apply Rabs_le_between in b. unfold V. apply Rabs_le. lra. intros i Hi. pose proof (Ra i Hi). unfold V. lra. }
 assert (hk2: h*ka<=h*(1/2)) by (apply Rmult_le_compat_l; lra). apply Rabs_le_between in H1. assert (h10: h/2<=h1) by lra. set (r := sqrt (h/h1)). assert (q0: 0<h/h1) by (apply Rdiv_lt_0_compat; lra). assert (r0: 0<r) by now apply sqrt_lt_R0. assert (r2: r*r = h/h1) by (apply sqrt_sqrt; lra). assert (r2h: r^2*h1 = h) by (replace (r^2) with (r*r) by ring; rewrite r2; field; lra).
 assert (r1: Rabs (r-1)<=2*ka). { assert (a: Rabs ((r-1)*(r+1))<=2*ka). { replace ((r-1)*(r+1)) with ((h-h1)*/h1) by (replace ((r-1)*(r+1)) with (r*r-1) by ring; rewrite r2; field; lra). assert (0</h1) by (apply Rinv_0_lt_compat; lra). rewrite Rabs_mult,(Rabs_right (/h1)) by lra. apply (Rmult_le_reg_r h1). lra. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. apply Rle_trans with (2*ka*(h/2)). replace (2*ka*(h/2)) with (h*ka) by field. apply Rabs_le. lra. apply Rmult_le_compat_l; lra. } rewrite Rabs_mult,(Rabs_right (r+1)) in a by lra. pose proof (Rabs_pos (r-1)). assert (Rabs (r-1)*1<=Rabs (r-1)*(r+1)) by (apply Rmult_le_compat_l; lra). lra. }
 set (sm := fun i:nat => r*um i). set (sp := fun i:nat => r*lp i). assert (Ns_: forall e, (e<3)%nat -> 0<ns e sm /\ 0<ns e sp). { assert (Q: forall e u, ns e (fun i => r*u i) = r*ns e u). { intros e u. apply Rsqr_inj. apply ns0. apply Rmult_le_pos; [lra|apply ns0]. unfold Rsqr. rewrite ns2. replace (r*ns e u*(r*ns e u)) with (r^2*(ns e u*ns e u)) by ring. rewrite ns2. destruct e as [|[|e]]; cbn [s1 s2]; ring. } intros e He. destruct (Ps e He). unfold sm,sp. rewrite !Q. split; now apply Rmult_lt_0_compat. }
 assert (Km: K1 sm = h) by (unfold sm; rewrite (Kq_mul 1 1 1 R01 R01 R01); exact r2h). assert (Kp: K1 sp = h) by (unfold sp; rewrite (Kq_mul 1 1 1 R01 R01 R01); replace (K1 lp) with h1 by lra; exact r2h).
 pose proof (Tr_tri 1 1 1 R01 R01 R01 sm (fun e He => proj1 (Ns_ e He))) as Tm. rewrite Km in Tm. pose proof (Tr_tri 1 1 1 R01 R01 R01 sp (fun e He => proj2 (Ns_ e He))) as Tp. rewrite Kp in Tp.
 exists (Tr_ 1 1 1 sm),(Tr_ 1 1 1 sp). split; auto. split; auto. assert (Mx: forall x y b, Rabs (x-y)<=e1 -> Rabs y<=b -> 0<=b -> Rabs (r*x-y)<=2*ka*(b+1)+e1). { intros x0 y b Hx Hy Hb. replace (r*x0-y) with ((r-1)*x0+(x0-y)) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. apply Rabs_le_between in Hx. apply Rabs_le_between in Hy. apply Rabs_le. lra. }
 assert (Fin: 2*(2*ka*(Bd+1)+e1)<=eta) by (assert (ka*1<=ka*Bd) by (apply Rmult_le_compat_l; lra); lra).
 split; [|split].
 - intros i j Hi Hj. rewrite <- (Tr_Rl0 1 1 1 R01 R01 R01 A (proj1 TA) i j Hi Hj). eapply Rle_trans; [|exact Fin]. apply (Tr_lip 1 1 1 R01 R01 R01 sm ra); auto. intros k Hk. apply Mx; auto. lra.
 - intros i j Hi Hj. rewrite <- (Tr_Rl0 1 1 1 R01 R01 R01 B (proj1 TB) i j Hi Hj). eapply Rle_trans; [|exact Fin]. apply (Tr_lip 1 1 1 R01 R01 R01 sp rb); auto. intros k Hk. apply Mx; auto. lra.
 - rewrite <- r2h. apply (flies_ext 1 1 1 _ (fun i j => r*Tr_ 1 1 1 um i j) (fun i j => r*Tr_ 1 1 1 lp i j)). 2: now apply echelle.
   assert (Lin: forall u i j, (i<3)%nat -> (j<2)%nat -> r*Tr_ 1 1 1 u i j = Tr_ 1 1 1 (fun k => r*u k) i j) by (intros u i j Hi Hj; destruct i as [|[|[|i]]]; try lia; destruct j as [|[|j]]; try lia; cbn [Tr_]; field).
   intros i j Hi Hj. split; apply Lin; auto. Qed.
(* l'etoile i est celle qui n'est pas sur le cote sd i *)
Definition sd (i:nat) := match i with 0%nat => 1%nat | 1%nat => 2%nat | _ => 0%nat end.
Lemma sd_T h A i : triangle 1 1 1 h A -> (i<3)%nat -> T1_ (sd i) (Rl_ A) = 3*A i 0%nat /\ T2_ (sd i) (Rl_ A) = 3*A i 1%nat.
Proof. intros [P _] Hi. pose proof (P 0%nat ltac:(lia)) as p0. pose proof (P 1%nat ltac:(lia)) as p1. destruct i as [|[|[|i]]]; try lia; cbn [sd T1_ T2_ Rl_]; lra. Qed.
Lemma T_opp e z : T1_ e (fun i => -z i) = -T1_ e z /\ T2_ e (fun i => -z i) = -T2_ e z. Proof. destruct e as [|[|e]]; cbn [T1_ T2_]; split; ring. Qed.
Lemma cro_crossed h A B i j : triangle 1 1 1 h A -> triangle 1 1 1 h B -> (i<3)%nat -> (j<3)%nat -> cro (sd i) (sd j) (fun k => -Rl_ A k) (Rl_ B) = 18*crossed 1 (A i) (B j).
Proof. intros TA TB Hi Hj. unfold cro. destruct (T_opp (sd i) (Rl_ A)) as [-> ->]. destruct (sd_T h A i TA Hi) as [-> ->]. destruct (sd_T h B j TB Hj) as [-> ->]. unfold nrj,crossed,square. field. Qed.
Lemma KmA x : K1 (fun i => -x i) = K1 x. Proof. rewrite !K1_e. field. Qed.
Theorem crossed1 h A B i j : 0<h -> triangle 1 1 1 h A -> triangle 1 1 1 h B -> (i<3)%nat -> (j<3)%nat -> i<>j -> crossed 1 (A i) (B j)<h -> crossed 1 (A j) (B i)<h -> forall eta, 0<eta ->
 exists A' B', triangle 1 1 1 h A' /\ triangle 1 1 1 h B' /\ close eta A' A /\ close eta B' B /\ flies 1 1 1 h A' B'.
Proof. intros Hh TA TB Hi Hj N P1 P2. destruct (Rle_dec 0 (area2 A*area2 B)) as [L|L]. { intros eta e0. exact (unite h A B Hh TA TB L eta e0). }
 apply uniteG; auto. destruct (tri_ns h A TA) as [_ Ka]. destruct (tri_ns h B TB) as [_ Kb]. assert (S: forall i, (i<3)%nat -> (sd i<3)%nat) by (intros [|[|[|k]]] Hk; cbn [sd]; lia).
 apply (coeurQ33 _ _ (sd i) (sd j)); auto.
 - rewrite KmA. lra. - rewrite KmA. lra.
 - assert (E: crs (fun i => -Rl_ A i) = crs (Rl_ A)) by (unfold crs; ring). rewrite E,!crs_area. lra.
 - destruct i as [|[|[|i]]]; destruct j as [|[|[|j]]]; try lia; cbn [sd]; lia.
 - rewrite (cro_crossed h A B i j TA TB Hi Hj),KmA,Ka. lra.
 - rewrite (cro_crossed h A B j i TA TB Hj Hi),KmA,Ka. lra. Qed.
Lemma crossed_M M u v : crossed M u v = M*crossed 1 u v. Proof. unfold crossed. field. Qed.
Theorem crossed_triangles : crossed_statement.
Proof. intros M h M0 Hh A B TA TB i j Hi Hj N P1 P2 eta et0. assert (E: M*(h/M) = h) by (field; lra). assert (Lt: forall u, M*u<h -> u<h/M) by (intros u Hu; apply (Rmult_lt_reg_l M); lra). rewrite crossed_M in P1,P2.
 destruct (crossed1 (h/M) A B i j ltac:(now apply Rdiv_lt_0_compat) (tri_1 M h A M0 TA) (tri_1 M h B M0 TB) Hi Hj N (Lt _ P1) (Lt _ P2) eta et0) as [A' [B' [a [b [c [d f]]]]]]. exists A',B'.
 split; [|split; [|split; [exact c|split; [exact d|]]]]. rewrite <- E. now apply tri_M. rewrite <- E. now apply tri_M. rewrite <- E. now apply masse. Qed.
(* le miroir *)
Definition mr4 (z:vec) : vec := fun i => match i with 0%nat => z 0%nat | 1%nat => -z 1%nat | 2%nat => z 2%nat | _ => -z 3%nat end.
(* la distance (signee) de l'etoile k au miroir, et l'energie croisee *)
Definition cot_ (phi:R) (k:nat) (z:vec) := cos (phi/2)*T2_ k z-sin (phi/2)*T1_ k z.
Lemma cro_mr e f z phi : (e<3)%nat -> (f<3)%nat -> e<>f -> 18*K1 z-cro e f (fun i => -z i) (rt phi (mr4 z)) = 4*(cot_ phi e z*cot_ phi f z).
Proof. intros He Hf N. assert (cp: cos phi = cos (phi/2)*cos (phi/2)-sin (phi/2)*sin (phi/2)) by (replace phi with (2*(phi/2)) at 1 by field; apply cos_2a). assert (sp: sin phi = 2*sin (phi/2)*cos (phi/2)) by (replace phi with (2*(phi/2)) at 1 by field; apply sin_2a).
 pose proof (sin2_cos2 (phi/2)) as sc. unfold Rsqr in sc. unfold cot_. set (c := cos (phi/2)) in *. set (s := sin (phi/2)) in *. assert (s2: s*s = 1-c*c) by lra.
 assert (R: forall k, T1_ k (rt phi (mr4 z)) = cos phi*T1_ k z+sin phi*T2_ k z /\ T2_ k (rt phi (mr4 z)) = sin phi*T1_ k z-cos phi*T2_ k z) by (intros [|[|k]]; cbn [T1_ T2_ rt mr4]; split; ring).
 assert (S: T1_ 0 z+T1_ 1 z+T1_ 2 z = 0 /\ T2_ 0 z+T2_ 1 z+T2_ 2 z = 0) by (cbn [T1_ T2_]; split; ring). assert (K: 18*K1 z = T1_ 0 z^2+T2_ 0 z^2+(T1_ 1 z^2+T2_ 1 z^2)+(T1_ 2 z^2+T2_ 2 z^2)) by (rewrite K1_e; cbn [T1_ T2_]; field).
 assert (K': 18*K1 z = T1_ e z^2+T2_ e z^2+(T1_ f z^2+T2_ f z^2)+((T1_ e z+T1_ f z)^2+(T2_ e z+T2_ f z)^2)).
 { rewrite K. destruct S as [S1 S2]. assert (Z: forall k, k = 0%nat \/ k = 1%nat \/ k = 2%nat -> True) by auto. destruct e as [|[|[|e]]]; destruct f as [|[|[|f]]]; try lia.
   - replace (T1_ 2 z) with (-(T1_ 0 z+T1_ 1 z)) by lra. replace (T2_ 2 z) with (-(T2_ 0 z+T2_ 1 z)) by lra. ring. - replace (T1_ 1 z) with (-(T1_ 0 z+T1_ 2 z)) by lra. replace (T2_ 1 z) with (-(T2_ 0 z+T2_ 2 z)) by lra. ring.
   - replace (T1_ 2 z) with (-(T1_ 0 z+T1_ 1 z)) by lra. replace (T2_ 2 z) with (-(T2_ 0 z+T2_ 1 z)) by lra. ring. - replace (T1_ 0 z) with (-(T1_ 1 z+T1_ 2 z)) by lra. replace (T2_ 0 z) with (-(T2_ 1 z+T2_ 2 z)) by lra. ring.
   - replace (T1_ 1 z) with (-(T1_ 0 z+T1_ 2 z)) by lra. replace (T2_ 1 z) with (-(T2_ 0 z+T2_ 2 z)) by lra. ring. - replace (T1_ 0 z) with (-(T1_ 1 z+T1_ 2 z)) by lra. replace (T2_ 0 z) with (-(T2_ 1 z+T2_ 2 z)) by lra. ring. }
 rewrite K'. unfold cro,nrj. destruct (T_opp e z) as [-> ->]. destruct (R f) as [-> ->]. rewrite cp,sp. set (a := T1_ e z). set (b := T2_ e z). set (a' := T1_ f z). set (b' := T2_ f z).
 (* polynome en c et s, avec s*s = 1-c*c *)
 assert (N1: ((c*c-s*s)*a'+2*s*c*b')^2+(2*s*c*a'-(c*c-s*s)*b')^2 = a'^2+b'^2) by (replace (((c*c-s*s)*a'+2*s*c*b')^2+(2*s*c*a'-(c*c-s*s)*b')^2) with ((s*s+c*c)^2*(a'^2+b'^2)) by ring; rewrite sc; ring).
 assert (N2: (a+a')^2+(b+b')^2-((--a+((c*c-s*s)*a'+2*s*c*b'))^2+(--b+(2*s*c*a'-(c*c-s*s)*b'))^2) = 4*((c*b-s*a)*(c*b'-s*a'))).
 { replace ((--a+((c*c-s*s)*a'+2*s*c*b'))^2+(--b+(2*s*c*a'-(c*c-s*s)*b'))^2) with (a^2+b^2+(((c*c-s*s)*a'+2*s*c*b')^2+(2*s*c*a'-(c*c-s*s)*b')^2)+2*(a*((c*c-s*s)*a'+2*s*c*b')+b*(2*s*c*a'-(c*c-s*s)*b'))) by ring. rewrite N1. replace ((c*c-s*s)*a'+2*s*c*b') with ((1-2*(s*s))*a'+2*s*c*b') by (rewrite s2; ring). replace (2*s*c*a'-(c*c-s*s)*b') with (2*s*c*a'-(2*(c*c)-1)*b') by (rewrite s2; ring). ring. }
 replace ((--a)^2+(--b)^2) with (a^2+b^2) by ring. lra. Qed.

Lemma deux_signes (u:nat->R) : (forall k, (k<3)%nat -> u k<>0) -> exists e f, (e<3)%nat /\ (f<3)%nat /\ e<>f /\ 0<u e*u f.
Proof. intro N. pose proof (N 0%nat ltac:(lia)) as n0. pose proof (N 1%nat ltac:(lia)) as n1. pose proof (N 2%nat ltac:(lia)) as n2. set (a := u 0%nat) in *. set (b := u 1%nat) in *. set (c := u 2%nat) in *.
 assert (Mp: forall x y, 0<x -> 0<y -> 0<x*y) by (intros; now apply Rmult_lt_0_compat). assert (Mn: forall x y, x<0 -> y<0 -> 0<x*y) by (intros x y Hx Hy; replace (x*y) with ((-x)*(-y)) by ring; apply Mp; lra).
 destruct (Rlt_dec 0 a) as [A|A]; destruct (Rlt_dec 0 b) as [B|B]; destruct (Rlt_dec 0 c) as [C|C];
 first [exists 0%nat,1%nat; repeat split; try lia; fold a b; first [apply Mp; lra|apply Mn; lra]|exists 0%nat,2%nat; repeat split; try lia; fold a c; first [apply Mp; lra|apply Mn; lra]|exists 1%nat,2%nat; repeat split; try lia; fold b c; first [apply Mp; lra|apply Mn; lra]]. Qed.
Theorem miroirQ z phi : 0<K1 z -> forall eps, 0<eps -> Mvt (fun i => -z i) (rt phi (mr4 z)) eps.
Proof. intros Kz eps e0. destruct (mx4_ z) as [m1 m2]. set (M := mx4 z) in *.
 assert (Sg: exists sg, pm sg /\ 0<=sg*crs z). { destruct (Rle_dec 0 (crs z)). exists 1. split; [now left|lra]. exists (-1). split; [now right|lra]. } destruct Sg as [sg [Ps S1]]. destruct (strict z sg (eps/8) Ps Kz S1 ltac:(lra)) as [z1 [Nz [Cz Ez]]]. assert (cz: crs z1<>0) by (intro E; rewrite E in Cz; lra).
 (* aucune des trois etoiles n'est au repos *)
 assert (T: forall k, (k<3)%nat -> ~(T1_ k z1 = 0 /\ T2_ k z1 = 0)). { intros k Hk [t1 t2]. apply cz. unfold crs. destruct k as [|[|[|k]]]; try lia; cbn [T1_ T2_] in t1,t2. replace (z1 0%nat) with (2*z1 2%nat) by lra. replace (z1 1%nat) with (2*z1 3%nat) by lra. ring. replace (z1 2%nat) with (2*z1 0%nat) by lra. replace (z1 3%nat) with (2*z1 1%nat) by lra. ring. replace (z1 2%nat) with (-z1 0%nat) by lra. replace (z1 3%nat) with (-z1 1%nat) by lra. ring. }
 set (d := eps/(16*M)). assert (d0: 0<d) by (apply Rdiv_lt_0_compat; lra).
 destruct (tgL [(0,T2_ 0 z1,-T1_ 0 z1);(0,T2_ 1 z1,-T1_ 1 z1);(0,T2_ 2 z1,-T1_ 2 z1)]) with (u := phi/2) (v := phi/2+d) as [t [Ht P]]; [|lra|].
 { intros p Hp. repeat destruct Hp as [<-|Hp]; try (now destruct Hp); unfold nz3; cbn [fst snd]; intros [_ [e1 e2]]; [apply (T 0%nat)|apply (T 1%nat)|apply (T 2%nat)]; try lia; split; lra. }
 set (ph1 := 2*t). assert (t2: ph1/2 = t) by (unfold ph1; field).
 assert (Cn: forall k, (k<3)%nat -> cot_ ph1 k z1<>0). { intros k Hk E. unfold cot_ in E. rewrite t2 in E. destruct k as [|[|[|k]]]; [apply (P (0,T2_ 0 z1,-T1_ 0 z1)); [now left|]|apply (P (0,T2_ 1 z1,-T1_ 1 z1)); [right; now left|]|apply (P (0,T2_ 2 z1,-T1_ 2 z1)); [right; right; now left|]|lia]; unfold tg; cbn [fst snd]; lra. }
 destruct (deux_signes (fun k => cot_ ph1 k z1) Cn) as [e [f [He [Hf [N Pef]]]]]. cbv beta in Pef.
 pose proof (cro_mr e f z1 ph1 He Hf N) as c1. pose proof (cro_mr f e z1 ph1 Hf He (not_eq_sym N)) as c2.
 destruct (rt_K ph1 (mr4 z1)) as [Kr Cr]. assert (Km: K1 (mr4 z1) = K1 z1) by (rewrite !K1_e; cbn [mr4]; field). assert (Cm: crs (mr4 z1) = -crs z1) by (unfold crs; cbn [mr4]; ring).
 destruct (coeurQ33 (fun i => -z1 i) (rt ph1 (mr4 z1)) e f) with (eps := eps/2) as [F [E [lm [lp [G Hl]]]]]; auto.
 - rewrite KmA. lra. - rewrite KmA. lra.
 - rewrite Cr,Cm. assert (E: crs (fun i => -z1 i) = crs z1) by (unfold crs; ring). rewrite E. pose proof (pow2_ge_0 (crs z1)). lra.
 - rewrite KmA. lra. - rewrite KmA. lra. - lra.
 - exists F,E,lm,lp. split; auto. intros i Hi. destruct (Hl i Hi) as [[q1 q2] q3]. split; auto. split.
   + pose proof (Nz i Hi) as n. apply Rabs_le_between in n. apply Rabs_le_between in q1. apply Rabs_le. lra.
   + (* les deux images sont proches *)
     assert (Lp: Rabs (ph1-phi)<=2*d) by (apply Rabs_le; unfold ph1; lra). destruct (lcs_ ph1 phi) as [lc ls]. assert (dM: 2*d*M = eps/8) by (unfold d; field; lra).
     assert (B: forall a a' c c', Rabs (a'-a)<=eps/8 -> Rabs a<=M -> Rabs (c'-c)<=2*d -> Rabs c'<=1 -> Rabs (c'*a'-c*a)<=eps/4). { intros a a' c c' h1 h2 h3 h4. replace (c'*a'-c*a) with (c'*(a'-a)+(c'-c)*a) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult. assert (Rabs c'*Rabs (a'-a)<=1*(eps/8)) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs (c'-c)*Rabs a<=2*d*M) by (apply Rmult_le_compat; auto using Rabs_pos). lra. }
     assert (c1_: Rabs (cos ph1)<=1) by (pose proof (COS_bound ph1); apply Rabs_le; lra). assert (s1_: Rabs (sin ph1)<=1) by (pose proof (SIN_bound ph1); apply Rabs_le; lra).
     assert (Nm: forall k, (k<4)%nat -> Rabs (mr4 z1 k-mr4 z k)<=eps/8 /\ Rabs (mr4 z k)<=M). { apply q4; cbn [mr4]. split; [apply Nz; lia|apply m2; lia]. split; [replace (-z1 1%nat--z 1%nat) with (-(z1 1%nat-z 1%nat)) by ring; rewrite Rabs_Ropp; apply Nz; lia|rewrite Rabs_Ropp; apply m2; lia]. split; [apply Nz; lia|apply m2; lia]. split; [replace (-z1 3%nat--z 3%nat) with (-(z1 3%nat-z 3%nat)) by ring; rewrite Rabs_Ropp; apply Nz; lia|rewrite Rabs_Ropp; apply m2; lia]. }
     assert (Q: forall k, (k<4)%nat -> Rabs (cos ph1*mr4 z1 k-cos phi*mr4 z k)<=eps/4 /\ Rabs (sin ph1*mr4 z1 k-sin phi*mr4 z k)<=eps/4). { intros k Hk. destruct (Nm k Hk) as [a b]. split; apply B; auto; lra. }
     assert (R: forall k, (k<4)%nat -> Rabs (rt ph1 (mr4 z1) k-rt phi (mr4 z) k)<=eps/2). { destruct (Q 0%nat ltac:(lia)) as [a0 b0]. destruct (Q 1%nat ltac:(lia)) as [a1 b1]. destruct (Q 2%nat ltac:(lia)) as [a2 b2]. destruct (Q 3%nat ltac:(lia)) as [a3 b3]. apply Rabs_le_between in a0,a1,a2,a3,b0,b1,b2,b3. apply q4; unfold rt; apply Rabs_le; lra. }
     specialize (R i Hi). apply Rabs_le_between in R. apply Rabs_le_between in q2. apply Rabs_le. lra. Qed.
(* l'image dans le miroir, tournee, est un triangle de meme energie *)
Lemma tri_mir h A phi : triangle 1 1 1 h A -> triangle 1 1 1 h (turned phi (mirror A)) /\ forall i, (i<4)%nat -> Rl_ (turned phi (mirror A)) i = rt phi (mr4 (Rl_ A)) i.
Proof. intros [P [E [d1 [d2 d3]]]]. pose proof (sin2_cos2 phi) as sc. unfold Rsqr in sc. split.
 - assert (Di: forall i k, dist (turned phi (mirror A) i) (turned phi (mirror A) k) = dist (A i) (A k)). { intros i k. unfold dist,turned,mirror. f_equal. set (c := cos phi) in *. set (s := sin phi) in *. replace ((c*A i 0%nat-s*-A i 1%nat-(c*A k 0%nat-s*-A k 1%nat))^2+(s*A i 0%nat+c*-A i 1%nat-(s*A k 0%nat+c*-A k 1%nat))^2) with ((s*s+c*c)*((A i 0%nat-A k 0%nat)^2+(A i 1%nat-A k 1%nat)^2)) by ring. rewrite sc. ring. }
   split; [|split; [|rewrite !Di; auto]].
   + pose proof (P 0%nat ltac:(lia)) as p0. pose proof (P 1%nat ltac:(lia)) as p1. intros [|[|j]] Hj; [| |lia]; unfold turned,mirror; cbv iota.
     * replace (1*(cos phi*A 0%nat 0%nat-sin phi*-A 0%nat 1%nat)+1*(cos phi*A 1%nat 0%nat-sin phi*-A 1%nat 1%nat)+1*(cos phi*A 2%nat 0%nat-sin phi*-A 2%nat 1%nat)) with (cos phi*(1*A 0%nat 0%nat+1*A 1%nat 0%nat+1*A 2%nat 0%nat)+sin phi*(1*A 0%nat 1%nat+1*A 1%nat 1%nat+1*A 2%nat 1%nat)) by ring. rewrite p0,p1. ring.
     * replace (1*(sin phi*A 0%nat 0%nat+cos phi*-A 0%nat 1%nat)+1*(sin phi*A 1%nat 0%nat+cos phi*-A 1%nat 1%nat)+1*(sin phi*A 2%nat 0%nat+cos phi*-A 2%nat 1%nat)) with (sin phi*(1*A 0%nat 0%nat+1*A 1%nat 0%nat+1*A 2%nat 0%nat)-cos phi*(1*A 0%nat 1%nat+1*A 1%nat 1%nat+1*A 2%nat 1%nat)) by ring. rewrite p0,p1. ring.
   + rewrite <- E. assert (Sq: forall i, square (turned phi (mirror A) i) = square (A i)). { intro i. unfold square,turned,mirror. set (c := cos phi) in *. set (s := sin phi) in *. replace ((c*A i 0%nat-s*-A i 1%nat)^2+(s*A i 0%nat+c*-A i 1%nat)^2) with ((s*s+c*c)*(A i 0%nat^2+A i 1%nat^2)) by ring. rewrite sc. ring. } now rewrite !Sq.
 - apply q4; cbn [Rl_ rt mr4]; unfold turned,mirror; ring. Qed.
Theorem mirror1 h A phi : 0<h -> triangle 1 1 1 h A -> forall eta, 0<eta -> exists A' B', triangle 1 1 1 h A' /\ triangle 1 1 1 h B' /\ close eta A' A /\ close eta B' (turned phi (mirror A)) /\ flies 1 1 1 h A' B'.
Proof. intros Hh TA. destruct (tri_mir h A phi TA) as [TB RB]. apply uniteG; auto. intros eps e0. destruct (tri_ns h A TA) as [_ Ka]. destruct (miroirQ (Rl_ A) phi ltac:(lra) eps e0) as [F [E [lm [lp [G Hl]]]]]. exists F,E,lm,lp. split; auto. intros i Hi. rewrite RB by auto. exact (Hl i Hi). Qed.
Theorem mirror_image : mirror_image_statement.
Proof. intros M h M0 Hh A TA phi eta et0. assert (E: M*(h/M) = h) by (field; lra).
 destruct (mirror1 (h/M) A phi ltac:(now apply Rdiv_lt_0_compat) (tri_1 M h A M0 TA) eta et0) as [A' [B' [a [b [c [d f]]]]]]. exists A',B'.
 split; [|split; [|split; [exact c|split; [exact d|]]]]. rewrite <- E. now apply tri_M. rewrite <- E. now apply tri_M. rewrite <- E. now apply masse. Qed.
