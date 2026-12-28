(* Deux triangles generaux de sens contraires, dont les deux triangles croises n'ont pas trop d'energie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 FlotH Vis Outil26 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Flot30 Conv30 Etat30 Rot30 Donnee30 Taille30 Triple30 Choix30 Bornes30 Vol30 Exact Toujours30 Spin31 Exis31 Conc31 Rel31 Coupe31 Deck31 Traverse31 Topo31 Relie31 Iso31 Hopf31 Signe31 Pli31 Choc31 Comp31 Classe31 Generic31 Coeur31 Strict31 Choc33 Comp33 Coeur33 Echange33. Open Scope R_scope.
Notation Mvt x y eps := (exists F E lm lp, Glob 1 1 1 1 E (fun t => F t 0%nat) (fun t => F t 1%nat) (fun t => F t 2%nat) (fun t => F t 3%nat) (fun t => F t 4%nat) (fun t => F t 5%nat) (fun t => F t 6%nat) (fun t => F t 7%nat) /\
 forall i, (i<4)%nat -> (Rabs (lm i-x i)<=eps /\ Rabs (lp i-y i)<=eps) /\ Tend (fun t => F t i) (fun t => F t (4+i)%nat) (-1) (-lm i) /\ Tend (fun t => F t i) (fun t => F t (4+i)%nat) 1 (lp i)).
Lemma motifs3 (t:nat->R) : (forall k, (k<3)%nat -> t k<>0) -> t 0%nat*t 1%nat*t 2%nat<0 -> (forall k, (k<3)%nat -> 0< -t k) \/ exists g, (g<3)%nat /\ forall k, (k<3)%nat -> 0<flip g t k.
Proof. intros N P. pose proof (N 0%nat ltac:(lia)) as n0. pose proof (N 1%nat ltac:(lia)) as n1. pose proof (N 2%nat ltac:(lia)) as n2. set (a := t 0%nat) in *. set (b := t 1%nat) in *. set (c := t 2%nat) in *.
 assert (Mp: forall u v, 0<u -> 0<v -> 0<u*v) by (intros; now apply Rmult_lt_0_compat).
 assert (K: forall g, (g<3)%nat -> 0<flip g t 0%nat -> 0<flip g t 1%nat -> 0<flip g t 2%nat -> exists g, (g<3)%nat /\ forall k, (k<3)%nat -> 0<flip g t k). { intros g Hg u v w. exists g. split; auto. apply (Base30.t3 (fun k => 0<flip g t k)); auto. }
 destruct (Rlt_dec 0 a) as [A|A]; destruct (Rlt_dec 0 b) as [B|B]; destruct (Rlt_dec 0 c) as [C|C].
 - exfalso. pose proof (Mp _ _ (Mp _ _ A B) C). lra.
 - right. apply (K 2%nat); [lia| | |]; unfold flip; cbn [Nat.eqb]; fold a b c; lra.
 - right. apply (K 1%nat); [lia| | |]; unfold flip; cbn [Nat.eqb]; fold a b c; lra.
 - exfalso. pose proof (Mp _ _ (Mp a (-b) A ltac:(lra)) ltac:(assert (0< -c) by lra; eassumption)). lra.
 - right. apply (K 0%nat); [lia| | |]; unfold flip; cbn [Nat.eqb]; fold a b c; lra.
 - exfalso. pose proof (Mp _ _ (Mp (-a) b ltac:(lra) B) ltac:(assert (0< -c) by lra; eassumption)). lra.
 - exfalso. pose proof (Mp _ _ (Mp (-a) (-b) ltac:(lra) ltac:(lra)) C). lra.
 - left. apply (Base30.t3 (fun k => 0< -t k)); fold a b c; lra. Qed.
Lemma eps_pr e : (e<3)%nat -> eps e 0*eps e 1*eps e 2 = 1. Proof. intro He. destruct e as [|[|[|e]]]; try lia; unfold eps; cbn [Nat.add Nat.eqb]; ring. Qed.
(* le motif d'arrivee, vu avec les signes du depart *)
Lemma prod_nio XA XB sg : relS XA -> relS XB -> (forall f, (f<3)%nat -> 0<sg f*nio f XA) -> crs XA*crs XB<0 -> (sg 0%nat*nio 0 XB)*(sg 1%nat*nio 1 XB)*(sg 2%nat*nio 2 XB)<0.
Proof. intros RA RB Sg Cxy. pose proof (crs_nio XA RA) as cA'. pose proof (crs_nio XB RB) as cB'. pose proof (proj1 (xi_n XA RA)) as xA. pose proof (proj1 (xi_n XB RB)) as xB. rewrite cA',cB' in Cxy. pose proof (Sg 0%nat ltac:(lia)) as s0. pose proof (Sg 1%nat ltac:(lia)) as s1_. pose proof (Sg 2%nat ltac:(lia)) as s2_. unfold nio in *.
 set (n0 := Nw XA) in *. set (n1 := rh XA) in *. set (n2 := io XA) in *. set (m0 := Nw XB) in *. set (m1 := rh XB) in *. set (m2 := io XB) in *. set (t0 := sg 0%nat) in *. set (t1 := sg 1%nat) in *. set (t2 := sg 2%nat) in *. set (xa := xi XA XA) in *. set (xb := xi XB XB) in *.
 assert (PA: 0<(t0*n0)*(t1*n1)*(t2*n2)) by (apply Rmult_lt_0_compat; [now apply Rmult_lt_0_compat|auto]). assert (PB: 0< -((n0*n1*n2)*(m0*m1*m2))). { assert (E: 0<(xa*xb)*(-((n0*n1*n2)*(m0*m1*m2)))) by lra. apply (Rmult_lt_reg_l (xa*xb)). now apply Rmult_lt_0_compat. lra. }
 assert (NZ: n0*n1*n2<>0) by (intro E; rewrite E in PB; lra). assert (N2: 0<(n0*n1*n2)^2) by (destruct (sq2 (n0*n1*n2) 0) as [[q _]|q]; [tauto|lra]). assert (K: 0<(n0*n1*n2)^2*(-(t0*m0*(t1*m1)*(t2*m2)))). { replace ((n0*n1*n2)^2*(-(t0*m0*(t1*m1)*(t2*m2)))) with (((t0*n0)*(t1*n1)*(t2*n2))*(-((n0*n1*n2)*(m0*m1*m2)))) by ring. now apply Rmult_lt_0_compat. }
 assert (0< -(t0*m0*(t1*m1)*(t2*m2))) by (apply (Rmult_lt_reg_l ((n0*n1*n2)^2)); auto; rewrite Rmult_0_r; exact K). lra. Qed.
Lemma cro_x4 e f x x' y y' : ext4 x x' -> ext4 y y' -> cro e f x y = cro e f x' y'.
Proof. intros H K. unfold cro,T1_,T2_. destruct e as [|[|e]]; destruct f as [|[|f]]; rewrite ?H,?K by lia; reflexivity. Qed.
Theorem coeurV33 x y e f : 0<K1 x -> K1 y = K1 x -> crs x*crs y<0 -> gene x y -> (e<3)%nat -> (f<3)%nat -> e<>f -> cro e f x y<=18*K1 x -> cro f e x y<=18*K1 x -> forall eps0, 0<eps0 -> Mvt x y eps0.
Proof. intros Kx EK Cxy [g1 [g2 [[a0 [a1 a2]] [b0 [b1 b2]]]]] He Hf Nef P1 P2 eps0 e0. assert (cx: crs x<>0) by (intro E; rewrite E in Cxy; lra). assert (cy: crs y<>0) by (intro E; rewrite E in Cxy; lra).
 destruct (sgn_ex _ g1) as [ep [Pe Hep]]. assert (ep2: ep*ep = 1) by (destruct Pe as [-> | ->]; ring).
 destruct (relevS4 x (crs_ns x cx)) as [X0 [RX0 EX0]]. destruct (relevS4 y (crs_ns y cy)) as [Y0 [RY0 EY0]].
 assert (cr: crs (r0 x y ep)<>0). { assert (E: crs (r0 x y ep) = 3*(ep*ep)*aire x y) by (unfold crs,aire,Coupe31.r0,v4; ring). rewrite E,ep2. intro Z. apply g1. lra. } destruct (relevS4 _ (crs_ns _ cr)) as [ref [Rf Er]].
 assert (Nc: forall u U, relS U -> ext4 U u -> G0 u (Dd x y)<>0 -> G1 u (Dd x y)<>0 -> G2 u (Dd x y)<>0 -> forall e, (e<3)%nat -> dt e ref U<>0).
 { clear e f He Hf Nef P1 P2. intros u U RU EU n0 n1 n2 e He Z. destruct (dt_coupe x y ep ref Rf Er e U He (proj1 RU) Z) as [c [c0 [e1 e2]]]. destruct (s_ext e U u EU) as [f1 [f2 _]]. rewrite f1 in e1. rewrite f2 in e2. destruct e as [|[|[|e]]]; try lia; cbn [s1 s2] in e1,e2; unfold Coupe31.r0,v4 in e1,e2. apply n0. unfold G0. rewrite e1,e2. ring. apply n1. unfold G1. rewrite e1,e2. ring. apply n2. unfold G2. rewrite e1,e2. ring. }
 destruct (canon ref X0 Rf RX0 (Nc x X0 RX0 EX0 a0 a1 a2)) as [XA [RA [EA0 [CA XiA]]]]. destruct (canon ref Y0 Rf RY0 (Nc y Y0 RY0 EY0 b0 b1 b2)) as [XB [RB [EB0 [CB XiB]]]].
 assert (EA: ext4 XA x) by (intros i Hi; rewrite EA0 by auto; now apply EX0). assert (EB: ext4 XB y) by (intros i Hi; rewrite EB0 by auto; now apply EY0). pose proof (Dd_x4 XA x XB y EA EB) as ED.
 assert (Ea: aire XA XB = aire x y) by (unfold aire; rewrite !ED by lia; reflexivity). assert (epa: 0<ep*aire XA XB) by (rewrite Ea; exact Hep). assert (Ef: ext4 ref (r0 XA XB ep)) by (intros i Hi; rewrite Er by auto; revert i Hi; apply q4; unfold Coupe31.r0; cbn [v4]; rewrite !ED by lia; reflexivity).
 assert (KA: K1 XA = K1 x) by (apply Kq_ext; exact EA). assert (EKK: K1 XB = K1 XA) by (rewrite KA,(Kq_ext 1 1 1 _ _ EB); exact EK). assert (NDx: 0<K1 (dfr XA XB)) by (rewrite (Kq_ext 1 1 1 _ (dfr x y)); [exact g2|intros i Hi; unfold dfr; now rewrite EA,EB]).
 assert (cA: crs XA = crs x) by now apply crs_x4. assert (cB: crs XB = crs y) by now apply crs_x4.
 destruct (sgn_ex3 (fun f => nio f XA) (crs_n XA RA ltac:(rewrite cA; exact cx))) as [sg [Ps Sg]].
 (* le releve d'arrivee : on change la racine des deux cotes e et f *)
 set (Zs := gm e 1 (gm f 1 XB)). assert (o2: 1*1 = 1) by ring. assert (RZ: relS Zs) by (apply gm_relS; auto; now apply gm_relS). assert (EZ: ext4 Zs XB) by (intros i Hi; unfold Zs; rewrite !gm_4 by auto; reflexivity).
 assert (De: dt e ref Zs<0). { unfold Zs. rewrite gm_dt,Nat.eqb_refl,gm_dt by auto. rewrite (proj2 (Nat.eqb_neq f e)) by auto. pose proof (CB e He). lra. } assert (Df: dt f ref Zs<0). { unfold Zs. rewrite gm_dt by auto. rewrite (proj2 (Nat.eqb_neq e f)) by auto. rewrite gm_dt,Nat.eqb_refl by auto. pose proof (CB f Hf). lra. }
 assert (Q1_: cro e f XA XB<=18*K1 XA) by (rewrite (cro_x4 e f XA x XB y EA EB),KA; exact P1). assert (Q2_: cro f e XA XB<=18*K1 XA) by (rewrite (cro_x4 f e XA x XB y EA EB),KA; exact P2).
 pose proof (evt2 XA XB ep RA epa EKK ref Rf Ef CA Zs EZ e f He Hf Nef De Df Q1_ Q2_) as EV1.
 assert (EN: ext4 (neg Zs) XB) by (intros i Hi; rewrite neg_4 by auto; now apply EZ).
 pose proof (evt2 XA XB ep RA epa EKK ref Rf Ef CA (neg Zs) EN e f He Hf Nef ltac:(rewrite neg_dt by auto; exact De) ltac:(rewrite neg_dt by auto; exact Df) Q1_ Q2_) as EV2.
 (* son motif *)
 set (t := fun k => sg k*nio k Zs). assert (Nz: forall k, (k<3)%nat -> nio k Zs = eps e k*(eps f k*nio k XB)) by (intros k Hk; unfold Zs; rewrite !nio_gm by auto; reflexivity).
 assert (Pt: t 0%nat*t 1%nat*t 2%nat<0). { pose proof (prod_nio XA XB sg RA RB Sg ltac:(rewrite cA,cB; exact Cxy)) as p. unfold t. rewrite !Nz by lia. replace (sg 0%nat*(eps e 0*(eps f 0*nio 0 XB))*(sg 1%nat*(eps e 1*(eps f 1*nio 1 XB)))*(sg 2%nat*(eps e 2*(eps f 2*nio 2 XB)))) with ((eps e 0*eps e 1*eps e 2)*(eps f 0*eps f 1*eps f 2)*((sg 0%nat*nio 0 XB)*(sg 1%nat*nio 1 XB)*(sg 2%nat*nio 2 XB))) by ring. rewrite !eps_pr by auto. lra. }
 assert (Nt: forall k, (k<3)%nat -> t k<>0). { apply (Base30.t3 (fun k => t k<>0)); intro E; rewrite E in Pt; lra. }
 assert (Fin: Mvt XA Zs eps0).
 { destruct (motifs3 t Nt Pt) as [H|[g [Hg H]]].
   - destruct compa as [M [M0 CO]]. apply (coeur1 XA XB ep RA RB epa EKK NDx ref Rf Ef CA CB sg (fun k => -sg k) False M M0 (CO sg Ps) Sg Zs); auto. intros k Hk. pose proof (H k Hk) as h. unfold t in h. lra.
   - destruct (compv g Hg) as [M [M0 CO]]. apply (coeur2 XA XB ep RA RB epa EKK NDx ref Rf Ef CA CB sg (flip g sg) True M M0 (CO sg Ps) Sg Zs); auto. intros k Hk. pose proof (H k Hk) as h. unfold t in h. rewrite flip_s in h |- *. rewrite Rmult_assoc. exact h. }
 destruct Fin as [F [E [lm [lp [G Hl]]]]]. exists F,E,lm,lp. split; auto. intros i Hi. destruct (Hl i Hi) as [[q1 q2] q3]. split; auto. rewrite EA in q1 by auto. rewrite EZ,EB in q2 by auto. auto. Qed.
