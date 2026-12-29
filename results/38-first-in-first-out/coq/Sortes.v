(* Les trois sortes de cases (A, B, C), la case de la collision triple au depart (S), et le decoupage du tube. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Arith. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Red Zeros Compte Pasok Pasok3 Coupe Depart Arbre Loc Locok1 Bloc1 Bloc4 Bloc7 Evt Trans Exist Tub Tubok Feuok Case Pave Regles Blocg Concl6 Casg. Require Ham. Import ListNotations. Open Scope R_scope.
Notation z0 := (fun _:nat => 0%nat).
Definition P1 (dec:nat->nat->nat->bool) (x:vec) (N:nat->nat) := Ev dec x N \/ Inf_ x N.
Lemma P1_eq dec : forall x y N, eq9 x y -> P1 dec x N -> P1 dec y N. Proof. intros x y N E [H|H]; [left; eapply Ev_eq|right; eapply Inf_eq]; eauto. Qed.
Lemma P1_Sl dec : forall l x N, 0<l -> P1 dec (Sl l x) N -> P1 dec x N. Proof. intros l x N L [H|H]; [left; eapply Ev_Sl|right; eapply Inf_Sl]; eauto. Qed.
Lemma P1_flot dec : forall x f A B t N N1, depuis x f A B -> 0<=t<B -> cnt f t N N1 -> P1 dec (f t) N1 -> P1 dec x N. Proof. intros x f A B t N N1 D Ht C [H|H]; [left; eapply Ev_flot|right; eapply Inf_flot]; eauto. Qed.
Lemma P1_ext dec : forall x N M, (forall q, (q<3)%nat -> N q = M q) -> P1 dec x N -> P1 dec x M. Proof. intros x N M E [H|H]; [left; eapply Regles.Ev_ext|right; eapply Inf_ext]; eauto. Qed.
Definition rien (s:etat 2) : bool := false.
Lemma feu_rien P : feu P rien. Proof. intros V T V0 T0 X s y _ _ _ _ _ E. discriminate. Qed.
Lemma feu_acq dec : feu (P1 dec) (acquis dec).
Proof. intros V T V0 T0 X s y HX F Py Hvt Cy A. left. apply Ev_0. apply local. exact (acquis_ok X HX dec s y F Py A). Qed.
Lemma ote_fl (P:vec->(nat->nat)->Prop) (P_Fl:forall x N, x 6%nat = 1 -> x 7%nat = 1 -> P (Fl x) N -> P x N) (P_Fm:forall x N, x 6%nat = 1 -> x 7%nat = 1 -> P (Fm x) N -> P x N) (P_eq:forall x y N, eq9 x y -> P x N -> P y N) V T y t n2 N : 0<V -> P (fl t (Red V T (match n2 with O => y | _ => Fm y end))) N -> P (Red V T y) N.
Proof. intros V0 H. assert (K: P (Red V T (match n2 with O => y | _ => Fm y end)) N). { destruct t; cbn [fl] in H; auto. } destruct n2; auto. apply P_Fm; try reflexivity. exact (P_eq _ _ _ (Red_Fm V T V0 y) K). Qed.
Lemma P1_Fl dec x N : x 6%nat = 1 -> x 7%nat = 1 -> P1 dec (Fl x) N -> P1 dec x N. Proof. intros X6 X7 [H|H]; [left; now apply Ev_Fl|right; now apply Inf_Fl]. Qed.
Lemma P1_Fm dec x N : x 6%nat = 1 -> x 7%nat = 1 -> P1 dec (Fm x) N -> P1 dec x N. Proof. intros X6 X7 [H|H]; [left; now apply Ev_Fm|right; now apply Inf_Fm]. Qed.
Lemma NCn_Fm x N : x 6%nat = 1 -> x 7%nat = 1 -> NCn (Fm x) N -> NCn x N.
Proof. intros X6 X7 H. par_ev H ltac:(first [apply Inf_Fm; assumption|apply Ev_Fm; assumption]). Qed.
Lemma feu_bloc dec n2 n3 : TUBE3 -> dec 1%nat (n2+1)%nat (n3+1)%nat = true -> feu (P1 dec) (blocN n2 n3).
Proof. intros HT Hd V T V0 T0 X s y HX F Py Hvt [C6 [C7 [C8 CK]]] A. destruct (blocN_ok V T V0 T0 X n2 n3 s y HX F Py Hvt C8 CK A) as [t [N0 [N1 [N2 [L1 [L2 IB]]]]]].
 apply (ote_fl (P1 dec) (P1_Fl dec) (P1_Fm dec) (P1_eq dec) V T y t n2); auto. apply concl3; auto; rewrite N0,N1,N2. lia. exact Hd. Qed.
Lemma feu_S : TUBE5 -> feu NCn (blocN 0 0).
Proof. intros HT V T V0 T0 X s y HX F Py Hvt [C6 [C7 [C8 CK]]] A. destruct (blocN_ok V T V0 T0 X 0 0 s y HX F Py Hvt C8 CK A) as [t [N0 [N1 [N2 [L1 [L2 IB]]]]]].
 apply (ote_fl NCn NCn_Fl NCn_Fm NCn_eq V T y t 0); auto. apply (NCn_ext _ z0). intros q Hq. cas q 3%nat; try lia; symmetry; assumption. now apply concl5. Qed.
Definition NX (V T:R) := NCn (Red V T (x0 V T)) z0.
Definition X1 (dec:nat->nat->nat->bool) (V T:R) := P1 dec (Red V T (x0 V T)) z0.
Lemma nx_A r i a j b : (r<3)%nat -> Bx (X1 (A1 r)) i a j b -> Bx (X1 (A2 r)) i a j b -> Bx NX i a j b.
Proof. intros Hr H K V T V0 T0 H1 H2. destruct (H V T V0 T0 H1 H2) as [E1|I]; [|now left]. destruct (K V T V0 T0 H1 H2) as [E2|I]; [|now left]. right. exists r. auto. Qed.
Lemma nx_B r i a j b : (r<3)%nat -> Bx (X1 (B1 r)) i a j b -> Bx (X1 (B2 r)) i a j b -> Bx NX i a j b.
Proof. intros Hr H K V T V0 T0 H1 H2. destruct (H V T V0 T0 H1 H2) as [E1|I]; [|now left]. destruct (K V T V0 T0 H1 H2) as [E2|I]; [|now left]. right. exists r. auto. Qed.
Lemma nx_C r i a j b : (r<3)%nat -> Bx (X1 (C0 r)) i a j b -> Bx NX i a j b.
Proof. intros Hr H V T V0 T0 H1 H2. destruct (H V T V0 T0 H1 H2) as [E1|I]; [|now left]. right. exists r. auto. Qed.
Definition ab_ok (a b:Z) := (Z.leb 0 a && Z.leb a 55 && Z.leb 0 b && Z.leb b 55) = true.
Lemma c_acq dec i a j b ar : ab_ok a b -> cvg (acquis dec) rien i a j b ar = true -> Bx (X1 dec) i a j b.
Proof. exact (bx_ok (P1 dec) (P1_eq dec) (P1_Sl dec) (P1_flot dec) (P1_ext dec) (acquis dec) rien (feu_acq dec) (feu_rien _) i a j b ar). Qed.
Lemma c_blo dec n2 n3 i a j b ar : TUBE3 -> dec 1%nat (n2+1)%nat (n3+1)%nat = true -> ab_ok a b -> cvg (acquis dec) (blocN n2 n3) i a j b ar = true -> Bx (X1 dec) i a j b.
Proof. intros HT Hd. exact (bx_ok (P1 dec) (P1_eq dec) (P1_Sl dec) (P1_flot dec) (P1_ext dec) (acquis dec) (blocN n2 n3) (feu_acq dec) (feu_bloc dec n2 n3 HT Hd) i a j b ar). Qed.
Lemma c_S i a j b ar : TUBE5 -> ab_ok a b -> cvg rien (blocN 0 0) i a j b ar = true -> Bx NX i a j b.
Proof. intros HT. exact (bx_ok NCn NCn_eq NCn_Sl NCn_flot NCn_ext rien (blocN 0 0) (feu_rien _) (feu_S HT) i a j b ar). Qed.
(* le tube *)
Definition tubg (dec:nat->nat->nat->bool) (j:nat) (sg:bool) (v0 v1 g0 g1:Z) (a:arbre 4) : bool := match tubdep 6 5 j sg v0 v1 g0 g1 with Some s => verif (acquis dec) (fun _ => false) a s | None => false end.
Theorem tubg_ok dec j sg v0 v1 g0 g1 a x : (j=0%nat \/ j=2%nat) -> tubg dec j sg v0 v1 g0 g1 a = true -> InN x -> yy x j = sv sg*s16 nRho -> IZR v0<=(-sv sg*yy x (match j with O => 1 | _ => 0 end)%nat)*65536<=IZR v1 -> IZR g0<=zc x 2*65536<=IZR g1 -> Ev dec x z0.
Proof. intros Hj E I Yj Hv Hz. unfold tubg in E. destruct (tubdep 6 5 j sg v0 v1 g0 g1) as [s|] eqn:Es; [|discriminate]. destruct (tubdep_ok 6 5 j sg v0 v1 g0 g1 s x Hj I Yj Hv Hz Es) as [X [HX [F [Px [Vt Ns]]]]].
 pose proof (verif_ok (n:=4) 1 1 (fun x N => Ev dec x N) (fun _ => True) (acquis dec) (fun _ => false)) as V.
 assert (R: Ev dec x (tot (ns s) x)).
 { apply V with (a := a) (X := X); auto.
   - intros f B t y N N' Ht S E0 C K. apply (Ev_flot dec y f (-B) B t N N'); auto. split; [lra|split; [lra|split; auto]].
   - intros l y N Hl K. now apply (Ev_Sl dec l).
   - intros X' s' y HX' F' P' V' _ A. apply Ev_0. apply local. exact (acquis_ok X' HX' dec s' y F' P' A).
   - intros X' s' y HX' F' P' V' _ A. discriminate. }
 apply (Ev_N dec x (tot (ns s) x)); auto. intros q Hq. rewrite Ns. unfold tot,nq,ns0. assert (P: 0<x (2*q)%nat). { destruct (Bloc5.aa_b x q I Hq). lra. } cas q 3%nat; try lia; cbn [nth fst snd]; unfold ind; (destruct Rle_dec; [exfalso; lra|reflexivity]). Qed.
Definition Ct (Q:vec->Prop) (j:nat) (sg:bool) (v0 v1 g0 g1:Z) : Prop := forall x, InN x -> yy x j = sv sg*s16 nRho -> IZR v0<=(-sv sg*yy x (match j with O => 1 | _ => 0 end)%nat)*65536<=IZR v1 -> IZR g0<=zc x 2*65536<=IZR g1 -> Q x.
Definition Q3 (x:vec) := Ev T3 x z0. Definition Q5 (x:vec) := NCn x z0.
Lemma ct_ok dec j sg v0 v1 g0 g1 a : (Nat.eqb j 0 || Nat.eqb j 2) = true -> tubg dec j sg v0 v1 g0 g1 a = true -> Ct (fun x => Ev dec x z0) j sg v0 v1 g0 g1.
Proof. intros Hj E x I Yj Hv Hz. apply (tubg_ok dec j sg v0 v1 g0 g1 a x); auto. apply orb_prop in Hj. destruct Hj as [H|H]; apply Nat.eqb_eq in H; auto. Qed.
Lemma ct_A r j sg v0 v1 g0 g1 : (r<3)%nat -> Ct (fun x => Ev (A1 r) x z0) j sg v0 v1 g0 g1 -> Ct (fun x => Ev (A2 r) x z0) j sg v0 v1 g0 g1 -> Ct Q5 j sg v0 v1 g0 g1.
Proof. intros Hr H K x I Yj Hv Hz. right. exists r. split; auto. Qed.
Lemma ct_B r j sg v0 v1 g0 g1 : (r<3)%nat -> Ct (fun x => Ev (B1 r) x z0) j sg v0 v1 g0 g1 -> Ct (fun x => Ev (B2 r) x z0) j sg v0 v1 g0 g1 -> Ct Q5 j sg v0 v1 g0 g1.
Proof. intros Hr H K x I Yj Hv Hz. right. exists r. split; auto. Qed.
Lemma ct_v Q j sg v0 w v1 g0 g1 : Ct Q j sg v0 w g0 g1 -> Ct Q j sg w v1 g0 g1 -> Ct Q j sg v0 v1 g0 g1.
Proof. intros H K x I Yj Hv Hz. destruct (Rle_lt_dec ((-sv sg*yy x (match j with O => 1 | _ => 0 end)%nat)*65536) (IZR w)); [apply H|apply K]; auto; lra. Qed.
Lemma ct_g Q j sg v0 v1 g0 w g1 : Ct Q j sg v0 v1 g0 w -> Ct Q j sg v0 v1 w g1 -> Ct Q j sg v0 v1 g0 g1.
Proof. intros H K x I Yj Hv Hz. destruct (Rle_lt_dec (zc x 2*65536) (IZR w)); [apply H|apply K]; auto; lra. Qed.
Section W.
Variable x : vec.
Lemma Swi i : Sw x i = x (pw i). Proof. unfold Sw,ph. ring. Qed.
Lemma bbS : bb (Sw x) = bb x. Proof. unfold bb. rewrite !Swi. cbn [pw]. field. Qed.
Lemma yyS j : (j<3)%nat -> yy (Sw x) j = yy x (sw j). Proof. intro Hj. unfold yy,ob,uu. rewrite bbS,!Swi. cas j 3%nat; try lia; reflexivity. Qed.
Lemma zcS j : (j<3)%nat -> zc (Sw x) j = zc x (sw j). Proof. intro Hj. unfold zc,ob,uu. rewrite bbS,!Swi. cas j 3%nat; try lia; reflexivity. Qed.
Lemma zrdS : zrd (Sw x) = -zrd x. Proof. unfold zrd,redr,pd,cd_. rewrite !yyS,!zcS,Swi by lia. cbn [sw pw]. ring. Qed.
Lemma InN_Sw : InN x -> InN (Sw x).
Proof. intros [a b c d e f g h k]. constructor; rewrite ?Swi; cbn [pw]; auto. - lra. - intros j Hj. rewrite yyS by auto. apply d. cas j 3%nat; try lia; cbn [sw]; lia. - rewrite zcS by lia. exact e. - rewrite zrdS,Rabs_Ropp. exact f. - now rewrite bbS.
 - rewrite <- k. unfold Kx. rewrite !Swi. cbn [pw]. Ham.hd. ring. Qed.
End W.
Lemma SwSw x : eq9 (Sw (Sw x)) x. Proof. intros i Hi. rewrite !Swi. cas i 9%nat; try lia; reflexivity. Qed.
Theorem tubeP (Q:vec->Prop) (par:forall x, InN x -> Q (Sw x) -> Q x) : Ct Q 2 true 0 6554 (-4063) 4063 -> Ct Q 2 false 0 6554 (-4063) 4063 -> Ct Q 0 true 0 13107 (-4063) 4063 -> Ct Q 0 false 0 13107 (-4063) 4063 -> forall N1, InN N1 -> forall j, (j<3)%nat -> Rabs (yy N1 j) = s16 nRho -> Q N1.
Proof. intros c2p c2m c0p c0m N1 I j Hj Ej. assert (Sg: exists sg, yy N1 j = sv sg*s16 nRho). { unfold Rabs in Ej. destruct (Rcase_abs (yy N1 j)); [exists false|exists true]; unfold sv; lra. } destruct Sg as [sg Es].
 assert (G0: forall x, InN x -> yy x 0 = sv sg*s16 nRho -> Q x).
 { intros x Ix Ex. pose proof (sy0 x (N_a x Ix)) as Sy. pose proof (N_y x Ix 1%nat ltac:(lia)) as Y1. pose proof (N_y x Ix 2%nat ltac:(lia)) as Y2. pose proof (N_z x Ix) as Z. apply Rabs_le_between in Y1,Y2,Z. unfold s16,nRho,nZm in *. destruct sg; [apply c0p|apply c0m]; auto; unfold sv in *; lra. }
 assert (G2: forall x, InN x -> yy x 2 = sv sg*s16 nRho -> (-sv sg*yy x 0)*65536<=6554 -> Q x).
 { intros x Ix Ex Hl. pose proof (sy0 x (N_a x Ix)) as Sy. pose proof (N_y x Ix 0%nat ltac:(lia)) as Y1. pose proof (N_y x Ix 1%nat ltac:(lia)) as Y2. pose proof (N_z x Ix) as Z. apply Rabs_le_between in Y1,Y2,Z. unfold s16,nRho,nZm in *. destruct sg; [apply c2p|apply c2m]; auto; unfold sv in *; lra. }
 cas j 3%nat; try lia.
 - now apply G0. - apply par; auto. apply G0. now apply InN_Sw. rewrite yyS by lia. exact Es.
 - destruct (Rle_lt_dec ((-sv sg*yy N1 0)*65536) 6554) as [H|H]. now apply G2. apply par; auto. apply G2. now apply InN_Sw. rewrite yyS by lia. exact Es. rewrite yyS by lia. cbn [sw]. pose proof (sy0 N1 (N_a N1 I)) as Sy. unfold s16,nRho in *. destruct sg; unfold sv in *; lra. Qed.
Lemma tT12 a b c : T3 a b c = true -> T3 b a c = true. Proof. unfold T3. rewrite !andb_true_iff,!Nat.eqb_eq. lia. Qed.
Theorem tube3 : Ct Q3 2 true 0 6554 (-4063) 4063 -> Ct Q3 2 false 0 6554 (-4063) 4063 -> Ct Q3 0 true 0 13107 (-4063) 4063 -> Ct Q3 0 false 0 13107 (-4063) 4063 -> TUBE3.
Proof. intros c1 c2 c3 c4. refine (tubeP Q3 _ c1 c2 c3 c4). intros x I H. unfold Q3 in *. apply (Ev_eq _ _ _ _ (SwSw x)). apply (Ev_Sw T3 T3 (Sw x) z0); auto. rewrite Swi. exact (N_6 x I). rewrite Swi. exact (N_7 x I). exact tT12. Qed.
Theorem tube5 : Ct Q5 2 true 0 6554 (-4063) 4063 -> Ct Q5 2 false 0 6554 (-4063) 4063 -> Ct Q5 0 true 0 13107 (-4063) 4063 -> Ct Q5 0 false 0 13107 (-4063) 4063 -> TUBE5.
Proof. intros c1 c2 c3 c4. refine (tubeP Q5 _ c1 c2 c3 c4). intros x I H. unfold Q5 in *. apply (NCn_eq _ _ _ (SwSw x)). apply NC_Sw; auto. rewrite Swi. exact (N_6 x I). rewrite Swi. exact (N_7 x I). Qed.
