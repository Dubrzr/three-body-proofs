(* Les sorties du bloc : justesse de l'etat de depart, et conclusion d'un certificat accepte. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe Depart Arbre Loc Locok1 Locok2 Locok3 Bloc1 Bloc2 Bloc7 Evt Trans Exist Tub. Require Ham. Import ListNotations. Open Scope R_scope.
Definition Xt (v z d e:R) (v0 v1 g0 g1:Z) (i:nat) : R := match i with 0 => nx v v0 v1 | 1 => nx z g0 g1 | 2 => nx d (-nZd) nZd | 3 => nx e 0%Z nE1 | _ => 0%R end%nat.
(* le numero de la lettre suivante *)
Definition sv (sg:bool) := if sg then 1 else -1.
Lemma tubdep_ok D kb j sg v0 v1 g0 g1 s x : (j=0%nat \/ j=2%nat) -> InN x -> yy x j = sv sg*s16 nRho -> let v := -sv sg*yy x (match j with O => 1 | _ => 0 end)%nat in IZR v0<=v*65536<=IZR v1 -> IZR g0<=zc x 2*65536<=IZR g1 ->
 tubdep D kb j sg v0 v1 g0 g1 = Some s -> exists X, (forall i, Rabs (X i)<=1) /\ formeE s /\ point X s x /\ vtok 1 1 X s /\ ns s = ns0.
Proof. intros Hj I Yj v Hv Hz E. pose proof (sy0 x (N_a x I)) as Sy. set (X := Xt v (zc x 2) (zrd x) (x 8%nat) v0 v1 g0 g1). exists X. pose proof (s16b _ _ (N_d x I)) as Hd. assert (He: IZR 0<=x 8%nat*65536<=IZR nE1). { pose proof (N_e x I) as E1. unfold s16 in E1. lra. }
 assert (HX: forall i, Rabs (X i)<=1). { intros i. unfold X. do 4 (destruct i as [|i]; [cbn [Xt]; now apply nx_b|]). cbn [Xt]. rewrite Rabs_R0. lra. } split; auto.
 assert (Dv: dans X v (ivl 4 0 v0 v1)) by (apply ivl_ok; auto; lia). assert (Dz: dans X (zc x 2) (ivl 4 1 g0 g1)) by (apply ivl_ok; auto; lia). assert (Dd: dans X (zrd x) (ivl 4 2 (-nZd) nZd)) by (apply ivl_ok; auto; lia). assert (De: dans X (x 8%nat) (ivl 4 3 0 nE1)) by (apply ivl_ok; auto; lia).
 assert (Dy: Locok1.d3 X (yy x 0) (yy x 1) (yy x 2) (ytub j sg (ivl 4 0 v0 v1))).
 { pose proof (Locok1.d_u16 (n:=4) X nRho) as Dr. fold (s16 nRho) in Dr. set (tv := ivl 4 0 v0 v1) in *. clearbody tv. unfold ytub. set (r := cst (u16 nRho)) in *. clearbody r. unfold v in Dv.
   destruct Hj as [-> | ->]; destruct sg; unfold sv in *; cbv zeta iota; (split; [|split]).
   - eapply d_eq; [exact Dr|lra]. - eapply d_eq; [apply (Locok2.mone X); exact Dv|lra]. - eapply d_eq; [apply Poly2.d_su; [exact Dv|exact Dr]|lra].
   - eapply d_eq; [apply (Locok2.mone X); exact Dr|lra]. - eapply d_eq; [exact Dv|lra]. - eapply d_eq; [apply Poly2.d_su; [exact Dr|exact Dv]|lra].
   - eapply d_eq; [apply (Locok2.mone X); exact Dv|lra]. - eapply d_eq; [apply Poly2.d_su; [exact Dv|exact Dr]|lra]. - eapply d_eq; [exact Dr|lra].
   - eapply d_eq; [exact Dv|lra]. - eapply d_eq; [apply Poly2.d_su; [exact Dr|exact Dv]|lra]. - eapply d_eq; [apply (Locok2.mone X); exact Dr|lra]. }
 unfold tubdep in E. cbv zeta in E. destruct (loc D kb (ytub j sg (ivl 4 0 v0 v1)) (ivl 4 1 g0 g1) (ivl 4 2 (-nZd) nZd) (ivl 4 3 0 nE1)) as [[[[[tz ta] tb] bm] del]|] eqn:El; [|discriminate].
 destruct (etat_ok X HX D kb x _ _ _ _ _ _ _ _ _ I Dy Dz Dd De El) as [_ [Ha [Hdel [bv [Hb [_ Hbv]]]]]]. destruct ta as [[a1 a2] a3]. destruct tb as [[b1 b2] b3]. destruct Ha as [A1 [A2 A3]]. destruct Hb as [B1 [B2 B3]]. apply some_inj in E. subst s.
 pose proof u1p as U. assert (U1: iz Un/u1 = 1) by (rewrite Un_ok; field; lra). pose proof (Depart.d_un X (n:=4)) as Du.
 split. { repeat split. } split; [|split; [|reflexivity]].
 - exists (fun i => match i with 0 => x 0 | 1 => (bv+ob x 0)%R | 2 => x 2 | 3 => (bv+ob x 1)%R | 4 => x 4 | _ => (bv+ob x 2)%R end%nat),(fun j => match j with S O => bb x-bv | _ => 0 end). split; [|split; [|split]].
   + intros i Hi. cas i 6%nat; try lia; cbn [cP nth]; assumption.
   + intros k Hk. cas k 6%nat; try lia; cbn [rh nz nth]; try (rewrite Rabs_R0; change (iz 0%bigZ) with 0; lra). exact Hbv.
   + intros i Hi. unfold Bij. cas i 6%nat; try lia; cbn [som cB]; unfold Bt; cbn [map seq nl nz nth Nat.eqb Nat.odd Nat.even negb]; rewrite ?U1; change (iz 0%bigZ) with 0; unfold Rdiv; rewrite ?Rmult_0_l,?Rmult_0_r; unfold ob; cbn [Nat.mul Nat.add]; try lra.
   + intros i Hi. cas i 3%nat; try lia; cbn [pa nth Nat.add]. rewrite (N_6 x I). exact Du. rewrite (N_7 x I). exact Du. exact De.
 - split; [reflexivity|]. split; cbn [vt nth]; exact Du. Qed.
Lemma Ev_N dec x N M : (forall q, (q<3)%nat -> N q = M q) -> Ev dec x N -> Ev dec x M.
Proof. intros E [f [A [B [T [N' [D [HT [C R]]]]]]]]. exists f,A,B,T,N'. split; [exact D|split; [exact HT|split; [now apply (cnt_extN f T N)|exact R]]]. Qed.
Lemma local (x:vec) : exists h, 0<h /\ exists f, solB f (-h) h /\ eq9 (f 0) x.
Proof. set (M := som 9 (fun i => Rabs (x i))). assert (HM: 0<=M) by (apply som_pos; intros; apply Rabs_pos). destruct (existe M HM) as [h [h0 H]]. exists h. split; auto. apply H. intros i Hi. unfold M. apply (som_un 9 (fun i => Rabs (x i))); auto. intros; apply Rabs_pos. Qed.
Lemma cnt_av (f:R->vec) t (N N':nat->nat) : (forall q, (q<3)%nat -> exists k, zer (fun t => f t (2*q)%nat) 0 t k /\ N' q = (N q+k)%nat) -> cnt f t N N'. Proof. auto. Qed.
Theorem tub_ok j sg v0 v1 g0 g1 a x : (j=0%nat \/ j=2%nat) -> tubv j sg v0 v1 g0 g1 a = true -> InN x -> yy x j = sv sg*s16 nRho -> IZR v0<=(-sv sg*yy x (match j with O => 1 | _ => 0 end)%nat)*65536<=IZR v1 -> IZR g0<=zc x 2*65536<=IZR g1 -> Ev decT x (fun _ => 0%nat).
Proof. intros Hj E I Yj Hv Hz. unfold tubv in E. destruct (tubdep 6 5 j sg v0 v1 g0 g1) as [s|] eqn:Es; [|discriminate]. destruct (tubdep_ok 6 5 j sg v0 v1 g0 g1 s x Hj I Yj Hv Hz Es) as [X [HX [F [Px [Vt Ns]]]]].
 pose proof (verif_ok (n:=4) 1 1 (fun x N => Ev decT x N) (fun _ => True) (acquis decT) (fun _ => false)) as V.
 assert (R: Ev decT x (tot (ns s) x)).
 { apply V with (a := a) (X := X); auto.
   - intros f B t y N N' Ht S E0 C K. apply (Ev_flot decT y f (-B) B t N N'); auto. split; [lra|split; [lra|split; auto]].
   - intros l y N Hl K. now apply (Ev_Sl decT l).
   - intros X' s' y HX' F' P' V' _ A. apply Ev_0. apply local. exact (acquis_ok X' HX' decT s' y F' P' A).
   - intros X' s' y HX' F' P' V' _ A. discriminate. }
 apply (Ev_N decT x (tot (ns s) x)); auto. intros q Hq. rewrite Ns. unfold tot,nq,ns0. assert (P: 0<x (2*q)%nat). { destruct (Bloc5.aa_b x q I Hq). lra. } cas q 3%nat; try lia; cbn [nth fst snd]; unfold ind; (destruct Rle_dec; [exfalso; lra|reflexivity]). Qed.
