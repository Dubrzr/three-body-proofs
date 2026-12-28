(* Le chemin d'essai depuis la droite, et le chemin le moins cher de la droite au grand triangle n z1. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Topo1 Vis Prog26 Outil26 Flot26 Mini30 Base30 Chaine30 Conc30 Exis30 Lisse30 Euler30 Flot30 Conv30 Etat30 Limite30 Minim30 Rot30 Donnee30 Taille30 Triple30 Lcb30 Paire30 Corde30 Relev35 Cout35 Equi35 Depart35 Pres35 Petit35 Depmin35. Open Scope R_scope.
Lemma Dep_fl s X : sgn3 s -> Dep X -> Dep (fl s X).
Proof. intros Hs [RX [Z [a b]]]. split. now apply fl_rel. split. intros e He. destruct (s_ext e _ _ (fl_4 s X)) as [_ [-> _]]. auto. destruct (s_ext 0 _ _ (fl_4 s X)) as [-> _]. destruct (s_ext 1 _ _ (fl_4 s X)) as [-> _]. auto. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation atteint := (atteint m1 m2 m3). Notation attl := (attl m1 m2 m3). Notation Dm := (Dm m1 m2 m3).
Theorem essai35 z1 : rel z1 -> exists C0 d0, 0<=C0 /\ 0<d0<=1 /\ forall n dl, 1<=n -> 0<dl<=d0 -> exists X, Dep X /\ atteint dl (Kq z1) X (ech n z1) (2*Kq z1*n+C0*sqrt n).
Proof. intro R1. pose proof (Donnee30.h0 m1 m2 m3 M1 M2 M3 z1 R1) as h0. set (h := Kq z1) in *. set (zh := ech (1/2) z1). assert (Rh: rel zh) by (apply ech_rel; auto; lra). assert (Nh: forall e, (e<3)%nat -> 0<ns e zh) by (intros e He; now apply Rh).
 destruct (vers_D m1 m2 m3 M1 M2 M3 h zh 1 ltac:(lra) ltac:(lra) Nh) as [X [Z [DX [RZ [EZ AZ]]]]]. destruct (deux_rel Z zh RZ Rh EZ) as [s [Hs Es]]. apply (attl_fl m1 m2 m3 s h X Z _ Hs) in AZ. apply (attl_ext m1 m2 m3 h _ _ (fl s X) zh) in AZ; auto. 2: intros i Hi; reflexivity.
 set (c := Depart35.cd m1 m2 m3*Taille30.Rr m1 m2 m3 zh/1+12*1*(Donnee30.Uu m1 m2 m3 zh+h)) in *. destruct (AZ 1 ltac:(lra)) as [d1 [d10 H1]]. pose proof (Donnee30.W1_pos m1 m2 m3 M1 M2 M3 z1 R1) as w0. pose proof (Rmin_l d1 1) as q1. pose proof (Rmin_r d1 1) as q2. assert (q0: 0<Rmin d1 1) by (apply Rmin_glb_lt; lra). set (C := Rabs (c+1)). assert (c1: 0<=C) by apply Rabs_pos. assert (c2: c+1<=C) by apply Rle_abs.
 exists (C+8*W 1 z1),(Rmin d1 1). split. lra. split. lra. intros n dl Hn Hd. exists (fl s X). split. now apply Dep_fl. assert (r1: 1<=sqrt n) by (rewrite <- sqrt_1; apply sqrt_le_1_alt; lra).
 apply (atteint_le m1 m2 m3 dl h _ _ ((c+1)+(2*h*n+8*W 1 z1*sqrt n))). { assert (C*1<=C*sqrt n) by (apply Rmult_le_compat_l; lra). lra. }
 apply (atteint_tr m1 m2 m3 dl h _ zh). apply H1. lra. apply (atteint_rev m1 m2 m3 M1 M2 M3). lra. auto. pose proof (droit m1 m2 m3 M1 M2 M3 z1 R1 dl 0 n ltac:(lra) Hn) as D. apply (atteint_ext m1 m2 m3 dl h (rot 0 (ech n z1)) (rot 0 (ech (1/2) z1))); auto; apply rot_0. Qed.
Theorem minimum35 z1 : rel z1 -> Ar z1<>0 -> exists C0 d0, 0<=C0 /\ 0<d0<=1 /\ forall n dl, 1<=n -> 0<dl<=d0 -> exists f A B T S, Dm (Kq z1) dl (ech n z1) f A B T S /\ S T-S 0<=2*Kq z1*n+C0*sqrt n.
Proof. intros R1 Na. pose proof (Donnee30.h0 m1 m2 m3 M1 M2 M3 z1 R1) as h0. destruct (essai35 z1 R1) as [C0 [d0 [C00 [d00 H]]]]. exists C0,d0. split; auto. split; auto. intros n dl Hn Hd. destruct (H n dl Hn Hd) as [X [DX AX]].
 destruct (Dm_ex m1 m2 m3 M1 M2 M3 (Kq z1) dl (ech n z1) h0 ltac:(lra) ltac:(apply ech_rel; auto; lra)) as [f [A [B [T [S HD]]]]]. { apply NNPP. intro N. assert (Z: forall e, (e<3)%nat -> s2 e z1 = 0). { intros e He. apply NNPP. intro K. apply N. exists e. split; auto. destruct (ech_s e n z1) as [_ ->]. apply Rmult_integral_contrapositive. split; [lra|auto]. } apply Na. pose proof (Z 0%nat ltac:(lia)) as a. pose proof (Z 1%nat ltac:(lia)) as b. cbn [s2] in a,b. unfold Ar. rewrite a,b. ring. } { exists X,(2*Kq z1*n+C0*sqrt n). auto. }
 exists f,A,B,T,S. split; auto. apply (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HD))))) X); auto. Qed.
End C.
