(* Le critere calcule sur une case vaut pour tous ses points, et se lit dans les variables symetriques. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Red Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe Depart Lien1 CritL. Require Ham. Import ListNotations. Open Scope R_scope.
Lemma cs96_ok : iz cs96/u1 = 96. Proof. unfold cs96. rewrite shl by (vm_compute; discriminate). unfold u1. rewrite mult_IZR. change (iz 96%bigZ) with 96. field. pose proof u1p. unfold u1 in *. lra. Qed.
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X).
Lemma posi_ok x t : dans x t -> posi t = true -> 0<x.
Proof. intros H E. unfold posi in E. destruct (signe (bol t)) as [[|]|] eqn:S; try discriminate. exact (signe_ok _ _ _ (bol_ok X _ _ HX H) S). Qed.
Lemma entrees D (s:etat n) y : formeE s -> point X s y -> length (l9 y) = length (boite D s++pa s) /\ forall i, dans (nth i (l9 y) 0) (nth i (boite D s++pa s) Poly.t0).
Proof. intros [LP [Lpa [LB [Lr Ln]]]] [c [w [Hc [Hw [Hx Hp]]]]]. set (c9 := fun i => if Nat.ltb i 6 then c i else y i).
 assert (Lb: length (boite D s) = 6%nat) by (now apply len_boite).
 split. rewrite app_length,Lb,Lpa. reflexivity. intro i. destruct (Nat.lt_ge_cases i 6) as [Hi|Hi].
 - rewrite app_nth1 by lia. assert (B: dans (y i) (nth i (boite D s) Poly.t0)) by (apply (boite_ok X HX s c y w LP Lpa LB Lr Hc Hw Hx D i Hi)). replace (nth i (l9 y) 0) with (y i); auto. cas i 6%nat; try lia; reflexivity.
 - rewrite app_nth2 by lia. rewrite Lb. destruct (Nat.lt_ge_cases i 9) as [Hj|Hj].
   + pose proof (Hp (i-6)%nat ltac:(lia)) as K. replace (6+(i-6))%nat with i in K by lia. replace (nth i (l9 y) 0) with (y i); auto. cas i 9%nat; try lia; reflexivity.
   + rewrite !nth_overflow by (rewrite ?Lpa; cbn [l9 length]; lia). apply (d_00 X). Qed.
Definition CritE (k:nat) (y:vec) := exists z, 0<z /\ 0<gp k y /\ 0<y 6%nat-grk k y*y 8%nat /\ 0<fW (gr1 y) (gr2 y) (gr3 y) (y 6%nat) (y 8%nat) (gp k y) (gx4 k y) z 96.
Theorem evade_ok k D (s:etat n) y : (k = 1 \/ k = 2 \/ k = 3)%nat -> formeE s -> point X s y -> evade k D s = true -> CritE k y.
Proof. intros Hk F Px E. unfold evade in E. cbv zeta in E. set (z0 := BigZ.sqrt _) in E. rewrite !andb_true_iff in E. destruct E as [[[E0 E1] E2] E3]. rewrite BigZ.spec_ltb in E0. apply Z.ltb_lt in E0. apply IZR_lt in E0. change (0<iz z0) in E0.
 destruct (entrees 20 s y F Px) as [L0 D0]. destruct (evT_ok X HX D (prog0++prog1 k) _ _ L0 D0) as [L1 D1]. destruct (evT_ok X HX D (prog2 k z0) _ _ L1 D1) as [_ D2]. destruct (sem k y z0 Hk) as [S1 [S2 S3]].
 pose proof (posi_ok _ _ (D2 65%nat) E1) as P1. pose proof (posi_ok _ _ (D2 73%nat) E2) as P2. pose proof (posi_ok _ _ (D2 93%nat) E3) as P3. rewrite S1 in P1. rewrite S2 in P2. rewrite S3,cs96_ok in P3. exists (iz z0/u1). split; auto. pose proof iu. unfold Rdiv. now apply Rmult_lt_0_compat. Qed.
End Uv.
(* dans les variables symetriques *)
Definition Qh (p:nat) (Y:vec) := Y (2*p)%nat*Ham.Fh Y (2*p)%nat.
Definition dXf (ri rl rk qi ql qk:R) := 8*(ri*(ql+qk)+rl*(qk+qi))-4*rk*(qi+ql).
Definition dX (k:nat) (Y:vec) := match k with 1%nat => dXf (R2 Y) (R3 Y) (R1 Y) (Qh 1 Y) (Qh 2 Y) (Qh 0 Y) | 2%nat => dXf (R3 Y) (R1 Y) (R2 Y) (Qh 2 Y) (Qh 0 Y) (Qh 1 Y) | _ => dXf (R1 Y) (R2 Y) (R3 Y) (Qh 0 Y) (Qh 1 Y) (Qh 2 Y) end.
Definition X4 (k:nat) (Y:vec) := match k with 1%nat => fx4 (R2 Y) (R3 Y) (R1 Y) | 2%nat => fx4 (R3 Y) (R1 Y) (R2 Y) | _ => fx4 (R1 Y) (R2 Y) (R3 Y) end.
Definition Rk (k:nat) (Y:vec) := match k with 1%nat => R1 Y | 2%nat => R2 Y | _ => R3 Y end.
Definition CritR (k:nat) (Y:vec) := exists z, 0<z /\ 0<dX k Y /\ Rk k Y*Y 8%nat<1 /\ 96*(Y 8%nat^2*(X4 k Y*(X4 k Y+z^2)*(R1 Y*R2 Y*R3 Y)^2))<z*((dX k Y/8)^2*(Y 8%nat^2*X4 k Y-1)).
Section VT. Variables (V T:R)(y:vec). Hypotheses (V0:0<V)(T0:0<T)(E6:y 6%nat = V*V)(E7:y 7%nat = T*T).
Lemma rr : R1 (Red V T y) = gr1 y /\ R2 (Red V T y) = gr2 y /\ R3 (Red V T y) = gr3 y.
Proof. unfold R1,R2,R3,gr1,gr2,gr3,fr1,fr2,fr3,fA1,fA2,fA3,fEw. cbn [Red]. rewrite E6,E7. repeat split; ring. Qed.
Lemma qq : Qh 0 (Red V T y) = 2*V*gq1 y /\ Qh 1 (Red V T y) = 2*V*gq2 y /\ Qh 2 (Red V T y) = 2*V*gq3 y.
Proof. unfold Qh,gq1,gq2,gq3,f9,fq1,fq2,fq3,fh1,fh2,fh3,fs,fr1,fr2,fr3,fA1,fA2,fA3,fEw,fm1,fm2,fm3. cbn [Nat.mul Nat.add Ham.Fh Red]. rewrite E6,E7. Ham.hd. repeat split; ring. Qed.
Lemma dd_ k : (k = 1 \/ k = 2 \/ k = 3)%nat -> dX k (Red V T y) = 8*V*gp k y /\ X4 k (Red V T y) = gx4 k y /\ Rk k (Red V T y) = grk k y.
Proof. destruct rr as [r1 [r2 r3]]. destruct qq as [q1 [q2 q3]]. intros [->|[->| ->]]; cbn [dX X4 Rk gp gx4 grk]; rewrite ?r1,?r2,?r3,?q1,?q2,?q3; unfold dXf,fp; repeat split; ring. Qed.
Theorem crit_red k : (k = 1 \/ k = 2 \/ k = 3)%nat -> CritE k y -> CritR k (Red V T y).
Proof. intros Hk [z [z0 [H1 [H2 H3]]]]. destruct (dd_ k Hk) as [e1 [e2 e3]]. destruct rr as [r1 [r2 r3]]. exists z. split; auto. unfold CritR. rewrite e1,e2,e3,r1,r2,r3. replace (Red V T y 8%nat) with (y 8%nat/V^2) by reflexivity. assert (V2: 0<V*V) by nra. split. repeat apply Rmult_lt_0_compat; lra. split.
 - rewrite E6 in H2. apply Rmult_lt_reg_r with (V^2). nra. replace (grk k y*(y 8%nat/V^2)*V^2) with (grk k y*y 8%nat) by (field; lra). nra.
 - unfold fW in H3. rewrite E6 in H3. set (Pi := y 8%nat) in *. set (x4 := gx4 k y) in *. set (p := gp k y) in *. set (J := gr1 y*gr2 y*gr3 y) in *. apply Rmult_lt_reg_r with (V^4). apply pow_lt; auto.
   replace (96*((Pi/V^2)^2*(x4*(x4+z^2)*J^2))*V^4) with (96*(Pi*Pi*(x4*(x4+z*z)*(J*J)))) by (field; lra). replace (z*((8*V*p/8)^2*((Pi/V^2)^2*x4-1))*V^4) with (z*(V*V*(p*p)*(Pi*Pi*x4-V*V*(V*V)))) by (field; lra). lra. Qed.
End VT.
Require Import Bloc7.
Definition stable1 (Q:vec->Prop) := forall x y, eq9 x y -> Q x -> Q y.
Lemma crit_eq k : stable1 (CritR k).
Proof. intros x y E [z [z0 H]]. exists z. split; auto. assert (Er: R1 y = R1 x /\ R2 y = R2 x /\ R3 y = R3 x) by (unfold R1,R2,R3; rewrite !E by lia; auto). destruct Er as [r1 [r2 r3]]. assert (Eq: Qh 0 y = Qh 0 x /\ Qh 1 y = Qh 1 x /\ Qh 2 y = Qh 2 x) by (unfold Qh; cbn [Nat.mul Nat.add Ham.Fh]; rewrite !E by lia; auto). destruct Eq as [q1 [q2 q3]].
 assert (E1: dX k y = dX k x) by (unfold dX; destruct k as [|[|[|k]]]; rewrite ?r1,?r2,?r3,?q1,?q2,?q3; reflexivity). assert (E2: X4 k y = X4 k x) by (unfold X4; destruct k as [|[|[|k]]]; rewrite ?r1,?r2,?r3; reflexivity). assert (E3: Rk k y = Rk k x) by (unfold Rk; destruct k as [|[|[|k]]]; auto). rewrite E1,E2,E3,r1,r2,r3. rewrite <- (E 8%nat) by lia. exact H. Qed.
Lemma crit_Sl k l y : 0<l -> CritR k (Sl l y) -> CritR k y.
Proof. intros L [z [z0 [H1 [H2 H3]]]]. assert (l1: l<>0) by lra. assert (Er: R1 (Sl l y) = l^2*R1 y /\ R2 (Sl l y) = l^2*R2 y /\ R3 (Sl l y) = l^2*R3 y) by (unfold R1,R2,R3; cbn [Sl]; repeat split; ring). destruct Er as [r1 [r2 r3]].
 assert (Eq: Qh 0 (Sl l y) = l^5*Qh 0 y /\ Qh 1 (Sl l y) = l^5*Qh 1 y /\ Qh 2 (Sl l y) = l^5*Qh 2 y). { unfold Qh. cbn [Nat.mul Nat.add Ham.Fh Sl]. Ham.hd. repeat split; ring. } destruct Eq as [q1 [q2 q3]].
 assert (E1: dX k (Sl l y) = l^7*dX k y) by (unfold dX; destruct k as [|[|[|k]]]; rewrite ?r1,?r2,?r3,?q1,?q2,?q3; unfold dXf; ring). assert (E2: X4 k (Sl l y) = l^4*X4 k y) by (unfold X4; destruct k as [|[|[|k]]]; rewrite ?r1,?r2,?r3; unfold fx4; ring). assert (E3: Rk k (Sl l y) = l^2*Rk k y) by (unfold Rk; destruct k as [|[|[|k]]]; auto).
 rewrite E1 in *. rewrite E2,E3,r1,r2,r3 in *. replace (Sl l y 8%nat) with (y 8%nat/l^2) in * by reflexivity. exists (z/l^2). set (h := y 8%nat) in *. set (x4 := X4 k y) in *. set (d := dX k y) in *. set (J1 := R1 y) in *. set (J2 := R2 y) in *. set (J3 := R3 y) in *. set (r := Rk k y) in *.
 assert (l2: 0<l^2) by now apply pow_lt. assert (l7: 0<l^7) by now apply pow_lt. assert (l16: 0<l^16) by now apply pow_lt. split; [now apply Rdiv_lt_0_compat|]. split; [apply Rmult_lt_reg_l with (l^7); [exact l7|rewrite Rmult_0_r; exact H1]|]. split; [replace (l^2*r*(h/l^2)) with (r*h) in H2 by (field; auto); exact H2|].
 apply Rmult_lt_reg_r with (l^16); auto. replace (96*(h^2*(x4*(x4+(z/l^2)^2)*(J1*J2*J3)^2))*l^16) with (96*((h/l^2)^2*(l^4*x4*(l^4*x4+z^2)*(l^2*J1*(l^2*J2)*(l^2*J3))^2))) by (field; auto). replace (z/l^2*((d/8)^2*(h^2*x4-1))*l^16) with (z*((l^7*d/8)^2*((h/l^2)^2*(l^4*x4)-1))) by (field; auto). exact H3. Qed.
