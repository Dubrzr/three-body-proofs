(* Trois etoiles de masse 1.  La configuration de reference r0, les trois coupes, la region utile, et les calibrations a trois echanges. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Base30 Chaine30 Disque31 Calib31. Open Scope R_scope.
Notation K1 := (Kq 1 1 1). Notation Q1 := (Dq 1 1 1).
Lemma K1_e x : K1 x = (x 0%nat^2+x 1%nat^2+(x 2%nat^2+x 3%nat^2)+((x 0%nat-x 2%nat)^2+(x 1%nat-x 3%nat)^2))/6. Proof. unfold Kq,tr,mu,Ms. cbn [s1 s2]. field. Qed.
Lemma Q1_e x y : Q1 x y = (x 0%nat*y 0%nat+x 1%nat*y 1%nat+(x 2%nat*y 2%nat+x 3%nat*y 3%nat)+((x 0%nat-x 2%nat)*(y 0%nat-y 2%nat)+(x 1%nat-x 3%nat)*(y 1%nat-y 3%nat)))/3. Proof. unfold Dq,tr,mu,Ms. cbn [s1 s2]. field. Qed.
Definition v4 a b c d : nat->R := fun i => match i with 0%nat => a | 1%nat => b | 2%nat => c | _ => d end.
Section Z.
Variables zA zB : nat->R.
Definition Dd (i:nat) := zA i+zB i.
Definition aire := Dd 0%nat*Dd 3%nat-Dd 1%nat*Dd 2%nat.
Variable ep : R. Hypotheses (ep2 : ep*ep = 1) (epa : 0<=ep*aire).
Definition r0 : nat->R := v4 (-(ep*(Dd 1%nat-2*Dd 3%nat))) (ep*(Dd 0%nat-2*Dd 2%nat)) (-(ep*(2*Dd 1%nat-Dd 3%nat))) (ep*(2*Dd 0%nat-Dd 2%nat)).
Definition coupe (e:nat) (q:nat->R) := exists c, 0<=c /\ s1 e q = -(c*s1 e r0) /\ s2 e q = -(c*s2 e r0).
(* deux coupes ne se rencontrent pas dans la region <D,q> > 0 *)
Lemma deux_coupes e f q : (e<3)%nat -> (f<3)%nat -> e<>f -> coupe e q -> coupe f q -> Q1 Dd q<=0.
Proof. intros He Hf N [c [c0 [E1 E2]]] [d [d0 [E3 E4]]]. rewrite Q1_e. assert (P: 0<=(c+d)*(ep*aire)) by (apply Rmult_le_pos; lra). unfold aire in P.
 assert (Z: forall a b a' b', q 0%nat = a -> q 1%nat = b -> q 2%nat = a' -> q 3%nat = b' -> (Dd 0%nat*a+Dd 1%nat*b+(Dd 2%nat*a'+Dd 3%nat*b')+((Dd 0%nat-Dd 2%nat)*(a-a')+(Dd 1%nat-Dd 3%nat)*(b-b')))/3<=0 -> (Dd 0%nat*q 0%nat+Dd 1%nat*q 1%nat+(Dd 2%nat*q 2%nat+Dd 3%nat*q 3%nat)+((Dd 0%nat-Dd 2%nat)*(q 0%nat-q 2%nat)+(Dd 1%nat-Dd 3%nat)*(q 1%nat-q 3%nat)))/3<=0) by (intros a b a' b' -> -> -> ->; auto).
 set (a0 := r0 0%nat) in *. set (a1 := r0 1%nat) in *. set (b0 := r0 2%nat) in *. set (b1 := r0 3%nat) in *.
 assert (C: ((e = 0 /\ f = 1 \/ e = 1 /\ f = 0) \/ (e = 0 /\ f = 2 \/ e = 2 /\ f = 0) \/ (e = 1 /\ f = 2 \/ e = 2 /\ f = 1))%nat) by lia.
 destruct C as [ [[-> ->] | [-> ->]] | [ [[-> ->] | [-> ->]] | [[-> ->] | [-> ->]] ] ]; cbn [s1 s2] in E1,E2,E3,E4; fold a0 a1 b0 b1 in E1,E2,E3,E4.
 - apply (Z (-(c*a0)) (-(c*a1)) (-(d*b0)) (-(d*b1))); auto. unfold a0,a1,b0,b1,r0,v4. lra.
 - apply (Z (-(d*a0)) (-(d*a1)) (-(c*b0)) (-(c*b1))); auto. unfold a0,a1,b0,b1,r0,v4. lra.
 - apply (Z (-(c*a0)) (-(c*a1)) (-(c*a0)+d*(a0-b0)) (-(c*a1)+d*(a1-b1))); try lra. unfold a0,a1,b0,b1,r0,v4. lra.
 - apply (Z (-(d*a0)) (-(d*a1)) (-(d*a0)+c*(a0-b0)) (-(d*a1)+c*(a1-b1))); try lra. unfold a0,a1,b0,b1,r0,v4. lra.
 - apply (Z (-(c*b0)-d*(a0-b0)) (-(c*b1)-d*(a1-b1)) (-(c*b0)) (-(c*b1))); try lra. unfold a0,a1,b0,b1,r0,v4. lra.
 - apply (Z (-(d*b0)-c*(a0-b0)) (-(d*b1)-c*(a1-b1)) (-(d*b0)) (-(d*b1))); try lra. unfold a0,a1,b0,b1,r0,v4. lra. Qed.
(* changement de vitesse de la troisieme etoile, vu depuis le cote e (fois 3) *)
Definition D1_ e := match e with 0%nat => 2*Dd 2%nat-Dd 0%nat | 1%nat => 2*Dd 0%nat-Dd 2%nat | _ => -(Dd 0%nat+Dd 2%nat) end.
Definition D2_ e := match e with 0%nat => 2*Dd 3%nat-Dd 1%nat | 1%nat => 2*Dd 1%nat-Dd 3%nat | _ => -(Dd 1%nat+Dd 3%nat) end.
Definition nD e := D1_ e^2+D2_ e^2.
Notation Vm := (fun i => -zA i).
Definition cal3 (x y:nat) := exists V1 V2:nat->R, K1 V1<=K1 zA /\ K1 V2<=K1 zB /\ (forall q, coupe x q -> 0<=Q1 q (fun i => Vm i-V1 i)) /\ (forall q, coupe y q -> 0<=Q1 q (fun i => V1 i-V2 i)) /\ (forall q, coupe x q -> 0<=Q1 q (fun i => V2 i-zB i)).
Lemma coupe_dot e q d1 d2 : coupe e q -> 0<=d1*s1 e r0+d2*s2 e r0 -> 0<=-(d1*s1 e q+d2*s2 e q). Proof. intros [c [c0 [-> ->]]] H. replace (-(d1*-(c*s1 e r0)+d2*-(c*s2 e r0))) with (c*(d1*s1 e r0+d2*s2 e r0)) by ring. now apply Rmult_le_pos. Qed.
Theorem calib3 x y : (x<3)%nat -> (y<3)%nat -> x<>y -> 0<nD x -> nD x<=nD 0+nD 1+nD 2-nD x -> cal3 x y.
Proof. intros Hx Hy N P0 P1. unfold nD in P0,P1. pose proof epa as Ha. unfold aire in Ha.
 set (d0 := Dd 0%nat) in *. set (d1 := Dd 1%nat) in *. set (d2 := Dd 2%nat) in *. set (d3 := Dd 3%nat) in *. assert (B0: zB 0%nat = d0-zA 0%nat) by (unfold d0,Dd; ring). assert (B1: zB 1%nat = d1-zA 1%nat) by (unfold d1,Dd; ring). assert (B2: zB 2%nat = d2-zA 2%nat) by (unfold d2,Dd; ring). assert (B3: zB 3%nat = d3-zA 3%nat) by (unfold d3,Dd; ring).
 set (x0 := zA 0%nat) in *. set (x1 := zA 1%nat) in *. set (x2 := zA 2%nat) in *. set (x3 := zA 3%nat) in *.
 (* vitesses de depart et changements des trois etoiles, fois 3 *)
 assert (C: ((x = 0 /\ y = 1) \/ (x = 0 /\ y = 2) \/ (x = 1 /\ y = 0) \/ (x = 1 /\ y = 2) \/ (x = 2 /\ y = 0) \/ (x = 2 /\ y = 1))%nat) by lia.
 destruct C as [ [-> ->] | [ [-> ->] | [ [-> ->] | [ [-> ->] | [ [-> ->] | [-> ->] ] ] ] ] ]; cbn [D1_ D2_] in P0,P1; fold d0 d1 d2 d3 in P0,P1.
 - (* cote 12, puis 32 : etoile 3 = j, etoile 1 = t *)
   destruct (calib_abs (-ep) (-(2*x2-x0)) (-(2*x3-x1)) (-(2*x0-x2)) (-(2*x1-x3)) (2*d2-d0) (2*d3-d1) (2*d0-d2) (2*d1-d3)) as [p [q [H1 [H2 [H3 H4]]]]]; [lra|lra|lra|unfold cr; lra|].
   exists (v4 ((2*p-(2*x2-x0))/3) ((2*q-(2*x3-x1))/3) ((p-2*(2*x2-x0))/3) ((q-2*(2*x3-x1))/3)),(v4 ((2*p-(2*x2-x0)+(2*d2-d0))/3) ((2*q-(2*x3-x1)+(2*d3-d1))/3) ((p+2*((2*d2-d0)-(2*x2-x0)))/3) ((q+2*((2*d3-d1)-(2*x3-x1)))/3)).
   split; [|split; [|split; [|split]]].
   + rewrite !K1_e. cbn [v4]. fold x0 x1 x2 x3. lra.
   + rewrite !K1_e. cbn [v4]. rewrite B0,B1,B2,B3. lra.
   + intros q0 Hc. pose proof (coupe_dot 0 q0 ((p+(2*x0-x2))/3) ((q+(2*x1-x3))/3) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold cr in H3. specialize (G ltac:(lra)). lra.
   + intros q0 Hc. pose proof (coupe_dot 1 q0 ((2*d2-d0)/3) ((2*d3-d1)/3) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. specialize (G ltac:(lra)). lra.
   + intros q0 Hc. pose proof (coupe_dot 0 q0 (((2*d0-d2)-(2*x0-x2)-p)/3) (((2*d1-d3)-(2*x1-x3)-q)/3) Hc) as G. rewrite Q1_e. cbn [v4]. rewrite B0,B1,B2,B3. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold cr in H4. specialize (G ltac:(lra)). lra.
 - (* cote 12, puis 13 : j = 3, t = 2 *)
   destruct (calib_abs ep (-(2*x2-x0)) (-(2*x3-x1)) (x0+x2) (x1+x3) (2*d2-d0) (2*d3-d1) (-(d0+d2)) (-(d1+d3))) as [p [q [H1 [H2 [H3 H4]]]]]; [lra|lra|lra|unfold cr; lra|].
   set (w1 := -p+(2*x2-x0)). set (w2 := -q+(2*x3-x1)). set (w1' := w1-(2*d2-d0)). set (w2' := w2-(2*d3-d1)).
   exists (v4 ((w1-p)/3) ((w2-q)/3) ((-(2*x2-x0)-p)/3) ((-(2*x3-x1)-q)/3)),(v4 ((w1'-p)/3) ((w2'-q)/3) (((2*d2-d0)-(2*x2-x0)-p)/3) (((2*d3-d1)-(2*x3-x1)-q)/3)).
   split; [|split; [|split; [|split]]].
   + rewrite !K1_e. cbn [v4]. fold x0 x1 x2 x3. unfold w1,w2. lra.
   + rewrite !K1_e. cbn [v4]. rewrite B0,B1,B2,B3. unfold w1',w2',w1,w2. lra.
   + intros q0 Hc. pose proof (coupe_dot 0 q0 ((-p+(x0+x2))/3) ((-q+(x1+x3))/3) Hc) as G. rewrite Q1_e. cbn [v4]. unfold w1,w2. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold cr in H3. specialize (G ltac:(lra)). lra.
   + intros q0 Hc. pose proof (coupe_dot 2 q0 (-(2*d2-d0)/3) (-(2*d3-d1)/3) Hc) as G. rewrite Q1_e. cbn [v4]. unfold w1',w2',w1,w2. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. specialize (G ltac:(lra)). lra.
   + intros q0 Hc. pose proof (coupe_dot 0 q0 (-(-(d0+d2)+(x0+x2)-p)/3) (-(-(d1+d3)+(x1+x3)-q)/3) Hc) as G. rewrite Q1_e. cbn [v4]. rewrite B0,B1,B2,B3. unfold w1',w2',w1,w2. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold cr in H4. specialize (G ltac:(lra)). lra.
 - (* cote 32, puis 12 : j = 1, t = 3 *)
   destruct (calib_abs ep (-(2*x0-x2)) (-(2*x1-x3)) (-(2*x2-x0)) (-(2*x3-x1)) (2*d0-d2) (2*d1-d3) (2*d2-d0) (2*d3-d1)) as [p [q [H1 [H2 [H3 H4]]]]]; [lra|lra|lra|unfold cr; lra|].
   exists (v4 ((p-2*(2*x0-x2))/3) ((q-2*(2*x1-x3))/3) ((2*p-(2*x0-x2))/3) ((2*q-(2*x1-x3))/3)),(v4 ((p+2*((2*d0-d2)-(2*x0-x2)))/3) ((q+2*((2*d1-d3)-(2*x1-x3)))/3) ((2*p-(2*x0-x2)+(2*d0-d2))/3) ((2*q-(2*x1-x3)+(2*d1-d3))/3)).
   split; [|split; [|split; [|split]]].
   + rewrite !K1_e. cbn [v4]. fold x0 x1 x2 x3. lra.
   + rewrite !K1_e. cbn [v4]. rewrite B0,B1,B2,B3. lra.
   + intros q0 Hc. pose proof (coupe_dot 1 q0 ((p+(2*x2-x0))/3) ((q+(2*x3-x1))/3) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold cr in H3. specialize (G ltac:(lra)). lra.
   + intros q0 Hc. pose proof (coupe_dot 0 q0 ((2*d0-d2)/3) ((2*d1-d3)/3) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. specialize (G ltac:(lra)). lra.
   + intros q0 Hc. pose proof (coupe_dot 1 q0 (((2*d2-d0)-(2*x2-x0)-p)/3) (((2*d3-d1)-(2*x3-x1)-q)/3) Hc) as G. rewrite Q1_e. cbn [v4]. rewrite B0,B1,B2,B3. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold cr in H4. specialize (G ltac:(lra)). lra.
 - (* cote 32, puis 13 : j = 1, t = 2 *)
   destruct (calib_abs (-ep) (-(2*x0-x2)) (-(2*x1-x3)) (x0+x2) (x1+x3) (2*d0-d2) (2*d1-d3) (-(d0+d2)) (-(d1+d3))) as [p [q [H1 [H2 [H3 H4]]]]]; [lra|lra|lra|unfold cr; lra|].
   set (w1 := -p+(2*x0-x2)). set (w2 := -q+(2*x1-x3)). set (w1' := w1-(2*d0-d2)). set (w2' := w2-(2*d1-d3)).
   exists (v4 ((-(2*x0-x2)-p)/3) ((-(2*x1-x3)-q)/3) ((w1-p)/3) ((w2-q)/3)),(v4 (((2*d0-d2)-(2*x0-x2)-p)/3) (((2*d1-d3)-(2*x1-x3)-q)/3) ((w1'-p)/3) ((w2'-q)/3)).
   split; [|split; [|split; [|split]]].
   + rewrite !K1_e. cbn [v4]. fold x0 x1 x2 x3. unfold w1,w2. lra.
   + rewrite !K1_e. cbn [v4]. rewrite B0,B1,B2,B3. unfold w1',w2',w1,w2. lra.
   + intros q0 Hc. pose proof (coupe_dot 1 q0 ((-p+(x0+x2))/3) ((-q+(x1+x3))/3) Hc) as G. rewrite Q1_e. cbn [v4]. unfold w1,w2. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold cr in H3. specialize (G ltac:(lra)). lra.
   + intros q0 Hc. pose proof (coupe_dot 2 q0 ((2*d0-d2)/3) ((2*d1-d3)/3) Hc) as G. rewrite Q1_e. cbn [v4]. unfold w1',w2',w1,w2. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. specialize (G ltac:(lra)). lra.
   + intros q0 Hc. pose proof (coupe_dot 1 q0 (-(-(d0+d2)+(x0+x2)-p)/3) (-(-(d1+d3)+(x1+x3)-q)/3) Hc) as G. rewrite Q1_e. cbn [v4]. rewrite B0,B1,B2,B3. unfold w1',w2',w1,w2. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold cr in H4. specialize (G ltac:(lra)). lra.
 - (* cote 13, puis 12 : j = 2, t = 3 *)
   destruct (calib_abs (-ep) (x0+x2) (x1+x3) (-(2*x2-x0)) (-(2*x3-x1)) (-(d0+d2)) (-(d1+d3)) (2*d2-d0) (2*d3-d1)) as [p [q [H1 [H2 [H3 H4]]]]]; [lra|lra|lra|unfold cr; lra|].
   (* etoile 1 = -a2-p *)
   exists (v4 ((-(x0+x2)-p-(x0+x2))/3) ((-(x1+x3)-q-(x1+x3))/3) ((p-(x0+x2))/3) ((q-(x1+x3))/3)),(v4 ((2*(d0+d2)-2*(x0+x2)-p)/3) ((2*(d1+d3)-2*(x1+x3)-q)/3) ((p+(d0+d2)-(x0+x2))/3) ((q+(d1+d3)-(x1+x3))/3)).
   split; [|split; [|split; [|split]]].
   + rewrite !K1_e. cbn [v4]. fold x0 x1 x2 x3. lra.
   + rewrite !K1_e. cbn [v4]. rewrite B0,B1,B2,B3. lra.
   + intros q0 Hc. pose proof (coupe_dot 2 q0 (-(p+(2*x2-x0))/3) (-(q+(2*x3-x1))/3) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold cr in H3. specialize (G ltac:(lra)). lra.
   + intros q0 Hc. pose proof (coupe_dot 0 q0 ((d0+d2)/3) ((d1+d3)/3) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. specialize (G ltac:(lra)). lra.
   + intros q0 Hc. pose proof (coupe_dot 2 q0 (-((2*d2-d0)-(2*x2-x0)-p)/3) (-((2*d3-d1)-(2*x3-x1)-q)/3) Hc) as G. rewrite Q1_e. cbn [v4]. rewrite B0,B1,B2,B3. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold cr in H4. specialize (G ltac:(lra)). lra.
 - (* cote 13, puis 32 : j = 2, t = 1 *)
   destruct (calib_abs ep (x0+x2) (x1+x3) (-(2*x0-x2)) (-(2*x1-x3)) (-(d0+d2)) (-(d1+d3)) (2*d0-d2) (2*d1-d3)) as [p [q [H1 [H2 [H3 H4]]]]]; [lra|lra|lra|unfold cr; lra|].
   exists (v4 ((p-(x0+x2))/3) ((q-(x1+x3))/3) ((-(x0+x2)-p-(x0+x2))/3) ((-(x1+x3)-q-(x1+x3))/3)),(v4 ((p+(d0+d2)-(x0+x2))/3) ((q+(d1+d3)-(x1+x3))/3) ((2*(d0+d2)-2*(x0+x2)-p)/3) ((2*(d1+d3)-2*(x1+x3)-q)/3)).
   split; [|split; [|split; [|split]]].
   + rewrite !K1_e. cbn [v4]. fold x0 x1 x2 x3. lra.
   + rewrite !K1_e. cbn [v4]. rewrite B0,B1,B2,B3. lra.
   + intros q0 Hc. pose proof (coupe_dot 2 q0 ((p+(2*x0-x2))/3) ((q+(2*x1-x3))/3) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold cr in H3. specialize (G ltac:(lra)). lra.
   + intros q0 Hc. pose proof (coupe_dot 1 q0 ((d0+d2)/3) ((d1+d3)/3) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. specialize (G ltac:(lra)). lra.
   + intros q0 Hc. pose proof (coupe_dot 2 q0 (((2*d0-d2)-(2*x0-x2)-p)/3) (((2*d1-d3)-(2*x1-x3)-q)/3) Hc) as G. rewrite Q1_e. cbn [v4]. rewrite B0,B1,B2,B3. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold cr in H4. specialize (G ltac:(lra)). lra. Qed.
End Z.
