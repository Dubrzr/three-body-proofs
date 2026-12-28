(* L'orbite, sa symetrie et ses multiplicateurs, en coordonnees relatives. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Long2 Geo2 Nomb2 Orb2 Red2 Stab2 Exist2 Lien2. Import ListNotations. Open Scope R_scope.
Lemma duree_pos a l : (forall x, In x (a::l) -> 0<TT x) -> 0<duree (a::l).
Proof. revert a. induction l as [|b l IH]; intros a H; unfold duree; cbn [fold_right]. pose proof (H a ltac:(simpl; auto)). lra. pose proof (H a ltac:(simpl; auto)). assert (0<duree (b::l)) by (apply IH; intros; apply H; simpl in *; tauto). unfold duree in *. cbn [fold_right] in *. lra. Qed.
Section Rel.
Variables (s0 sF:etat2)(l:list BigZ.t)(J:list (list BigZ.t)).
Hypotheses (W0:wf s0)(WF:wf sF)(M:mene s0 sF l)(H:existe_ s0 sF J = true)(DEP0:forall k, (3<=k<8)%nat -> vc s0 k = 0)(Hs:stable s0 sF = true)(Tp:0<duree l).
Record orbite (Q:R->vec)(T:R)(p pT:vec) : Prop := Orb_ {
 oT0 : 0<T; oS : forall A B, solB Q A B; oP : forall t i, (i<11)%nat -> Q (t+(T+T)) i = Q t i; o0 : forall i, (i<11)%nat -> Q 0 i = full p i; oT : forall i, (i<11)%nat -> Q T i = full pT i; oR : forall t i, (i<11)%nat -> Q (-t) i = trv (Q t) i;
 oN : net p; oNT : net pT; oRp : forall i, (4<=i<8)%nat -> p i = 0; oRT : forall i, (4<=i<8)%nat -> pT i = 0; oy : p 3%nat = 0; opos : forall i, (i<8)%nat -> Rabs (p i-vc s0 i)<=q (cY s0); oal : p 1%nat<0 /\ p 2%nat<0;
 oM : exists c1 c2, -7327/10000 < c1 < -7326/10000 /\ 4010/10000 < c2 < 4011/10000 /\ forall a b u v, sol_ Q p u -> sol_ Q p v -> (forall t i, (i<11)%nat -> u (t+(T+T)) i = a*u t i-b*v t i) -> (forall t i, (i<11)%nat -> v (t+(T+T)) i = b*u t i+a*v t i) -> ~(forall i, (i<8)%nat -> u 0 i = 0 /\ v 0 i = 0) -> (a = 1 /\ b = 0) \/ (a^2+b^2 = 1 /\ (a = c1 \/ a = c2)) }.
Theorem orbite_ex : exists Q p pT, orbite Q (duree l) p pT.
Proof. destruct (existe s0 sF l J W0 WF M H DEP0) as [p [P1 [Dp [P3 [Rp [f4 [f5 f6]]]]]]]. destruct M as [M1 [_ M3]]. destruct (M1 p Dp) as [Np [NT [A [DT _]]]]. set (pT := flot l p) in *. set (T := duree l) in *.
 (* matrice du passage *)
 assert (CX: forall j, (j<8)%nat -> exists d', suit sF d' (ei j) 1 /\ arcU (full p) (ext p p (ei j)) T (full pT) (ext pT pT d')).
 { intros j Hj. apply (M3 p (ei j) (ei j) 1 Dp). apply (suit0 s0 sF J W0 H); [lra|]. intros i Hi. unfold ei. destruct (Nat.eqb i j); [rewrite Rabs_R1|rewrite Rabs_R0]; lra. }
 destruct (choix _ 8 CX) as [Dc HDc]. set (D := Dm Dc).
 assert (BD: forall i j, (i<8)%nat -> (j<8)%nat -> Rabs (D i j-mB sF i j)<=q (rD sF)). { intros i j Hi Hj. destruct (HDc j Hj) as [S _]. pose proof (suit_B sF (Dc j) (ei j) 1 WF ltac:(apply (tout s0 sF J H)) S i Hi) as h. rewrite Rmult_1_r in h. replace (ap (mB sF) (ei j) i) with (mB sF i j) in h. exact h. unfold ap,ei. cas j 8%nat; try lia; cbn [som Nat.eqb]; ring. }
 pose proof (signes_ok s0 sF p pT D W0 WF Dp DT BD Hs) as SG.
 (* le dernier nombre s'annule par le moment cinetique *)
 assert (f7: pT 7%nat = 0). { destruct (arcB_sol _ _ _ A) as [f [e [e0 [_ [S [F0 FT]]]]]]. pose proof (Lq_cst f _ _ S 0 T ltac:(lra) ltac:(lra)) as LL. unfold Lq,X1,Y1,U1,V1 in LL. rewrite !F0,!FT in LL by lia. cbn [full] in LL. rewrite (Rp 4%nat),(Rp 5%nat),(Rp 6%nat),(Rp 7%nat),f4,f5,f6 in LL by lia.
  pose proof (SG 0%nat ltac:(lia)) as h. change (0<IZR (-1)*(8*pT 2%nat+15*(pT 0%nat+pT 2%nat))) in h. apply Rmult_eq_reg_l with (8*pT 2%nat+15*(pT 0%nat+pT 2%nat)); lra. }
 assert (RT: forall i, (4<=i<8)%nat -> pT i = 0) by (intros i Hi; cas i 8%nat; try lia; assumption).
 destruct (orbe p pT T Tp A Rp RT) as [Q [SQ [QP [Q0 [QT QR]]]]]. exists Q,p,pT.
 assert (HD: forall u, sol_ Q p u -> forall i, (i<8)%nat -> u T i = ap D (u 0) i). { intros u [Su Eu]. apply (passage p pT T Q Dc Tp SQ Q0); auto. intros j Hj. apply (HDc j Hj). }
 constructor; auto. - pose proof (SG 1%nat ltac:(lia)) as h1. pose proof (SG 2%nat ltac:(lia)) as h2. change (0<IZR (-1)*p 2%nat) in h1. change (0<IZR (-1)*p 1%nat) in h2. lra.
 - exact (multiplicateurs Q T p pT D Tp SQ QP Q0 QT QR Np Rp RT HD SG). Qed.
End Rel.
