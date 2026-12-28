(* Un rectangle de departs : si le programme repond oui, l'etoile k s'en va pour toujours, quel que soit le depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Red Zeros Compte Val Point2 Repere Pasok Bloc1 Bloc4 Bloc5 Bloc7 Lien1 Lien2 Lien3 Lien4 Lien5 Lien6 Trois Case PasL SuitL CritL CritL2 DepL FuiteL FuiteM NewtL. Require Ham. Import ListNotations. Open Scope R_scope.
Definition cellL (k D:nat) (xc hx yc hy:BigZ.t) (a:arbre 2) : bool := (BigZ.ltb 0 hx && BigZ.ltb 0 hy && match depxy xc hx yc hy with Some s => verifL (evade k D) a s | None => false end)%bigZ.
(* le mouvement part du repos : etoile 1 en (-1,0), etoile 2 en (1,0), etoile 3 en (x,y) *)
Definition part_de (m:mouvement) (x y:R) := X m 1 0 = -1 /\ Y m 1 0 = 0 /\ X m 2 0 = 1 /\ Y m 2 0 = 0 /\ X m 3 0 = x /\ Y m 3 0 = y /\ arret m 0.
Section C.
Variables (m:mouvement)(A x y:R). Hypotheses (A0:A<0)(NI:forall B, newton m A B)(Hd:part_de m x y)(Hy:0<y).
Lemma non_al : ~aligne m 0.
Proof. destruct Hd as [a1 [b1 [a2 [b2 [a3 [b3 _]]]]]]. unfold aligne. rewrite a1,b1,a2,b2,a3,b3. intro E. lra. Qed.
Lemma dis : ecart m 2 3 0 = r23 x y /\ ecart m 1 3 0 = r13 x y /\ ecart m 1 2 0 = 2.
Proof. destruct Hd as [a1 [b1 [a2 [b2 [a3 [b3 _]]]]]]. unfold ecart,r23,r13. rewrite a1,b1,a2,b2,a3,b3. repeat split. f_equal; ring. f_equal; ring. replace ((1- -1)^2+(0-0)^2) with (2*2) by ring. apply sqrt_square. lra. Qed.
Lemma red_dep : exists V T, 0<V /\ 0<T /\ xd x y 6%nat = V*V /\ xd x y 7%nat = T*T /\ exists l, 0<l /\ eq9 (Red V T (xd x y)) (Sl l (y0 m)).
Proof. destruct dis as [d1 [d2 d3]]. pose proof (NI 1) as N. assert (B0: 0<1) by lra. destruct (al_ m A 1 N A0 B0 non_al) as [p1 [p2 [p3 [q1' [q2' q3']]]]]. fold (al1 m) (al2 m) (al3 m) in *.
 destruct (qp m A 1 N A0 B0) as [r1 [r2 r3]]. rewrite d1,d2,d3 in *.
 assert (e1: bb1 x y = 2*(al1 m*al1 m)) by (unfold bb1; lra). assert (e2: bb2 x y = 2*(al2 m*al2 m)) by (unfold bb2; lra). assert (e3: bb3 x y = 2*(al3 m*al3 m)) by (unfold bb3; lra).
 exists (al2 m/al1 m),(al3 m/al2 m). split. now apply Rdiv_lt_0_compat. split. now apply Rdiv_lt_0_compat. split. cbn [xd]. rewrite e1,e2. field. lra. split. cbn [xd]. rewrite e2,e3. field. lra.
 exists (/al1 m). split. now apply Rinv_0_lt_compat. intros i Hi. cas i 9%nat; try lia; cbn [Red Sl xd y0]; try reflexivity; try (field; lra). rewrite d1,d2,d3,e2. field. lra. Qed.
End C.
Theorem cellL_ok k D xc hx yc hy a : (k = 1 \/ k = 2 \/ k = 3)%nat -> cellL k D xc hx yc hy a = true ->
 forall m A x y, A<0 -> (forall B, newton m A B) -> part_de m x y -> 0<y -> Rabs (x*u1-iz xc)<=iz hx -> Rabs (y*u1-iz yc)<=iz hy -> part m k.
Proof. intros Hk E m A x y A0 NI Hd Hy Hx1 Hy1. unfold cellL in E. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2]. destruct (depxy xc hx yc hy) as [s|] eqn:Es; [|discriminate].
 assert (h1: 0<iz hx). { apply BigZ.ltb_lt in E1. unfold BigZ.lt in E1. apply IZR_lt in E1. exact E1. } assert (h2: 0<iz hy). { apply BigZ.ltb_lt in E2. unfold BigZ.lt in E2. apply IZR_lt in E2. exact E2. }
 set (Z := fun i:nat => match i with 0%nat => (x*u1-iz xc)/iz hx | 1%nat => (y*u1-iz yc)/iz hy | _ => 0 end).
 assert (HZ: forall i, Rabs (Z i)<=1). { assert (G: forall u v, 0<v -> Rabs u<=v -> Rabs (u/v)<=1). { intros u v v0 H. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/v)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rmult_le_reg_r with v; auto. rewrite Rmult_assoc,Rinv_l by lra. lra. } intros [|[|i]]; unfold Z. now apply G. now apply G. rewrite Rabs_R0. lra. }
 pose proof u1p as U. destruct (depxy_ok Z HZ xc hx yc hy s Es) as [F P]. cbv zeta in P. replace ((iz xc+iz hx*Z 0%nat)/u1) with x in P by (unfold Z; field; split; lra). replace ((iz yc+iz hy*Z 1%nat)/u1) with y in P by (unfold Z; field; split; lra).
 destruct (red_dep m A x y A0 NI Hd Hy) as [V [T [V0 [T0 [E6 [E7 [l [l0 El]]]]]]]]. apply (vers_newton m A A0 NI). apply Hd. now apply (non_al m x y Hd Hy). exact Hk.
 apply (Fi_Sl (CritR k) l). apply crit_eq. exact l0. intros z Hz. now apply (crit_Sl k l). apply (Fi_eq _ _ _ El).
 eapply (verifL_ok V T (evade k D) (CritR k) V0 T0) with (X := Z); eauto. apply crit_eq. intros r z Hr. now apply crit_Sl. intros X s0 x0 HX F0 P0 e6 e7 G. apply (crit_red V T x0 V0 e6 e7 k Hk). now apply (evade_ok X HX k D s0 x0). Qed.
Print Assumptions cellL_ok.
