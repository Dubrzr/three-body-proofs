(* Theoreme de sortie : un mouvement parti du bloc y reste, ou en sort par une face |y_j| = rho. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Ech Loc Locok1 Bloc1 Bloc3 Bloc4. Require Ham. Import ListNotations. Open Scope R_scope.
Lemma droite (g:R->R) s l : is_derive g s l -> g s<=0 -> (g s = 0 -> l<0) -> exists d, 0<d /\ forall u, s<=u<=s+d -> g u<=0.
Proof. intros D H K. destruct (Rle_lt_or_eq_dec _ _ H) as [Hl|He].
 - pose proof (cont_der _ _ _ D) as C. apply continuity_pt_filterlim in C. assert (E: 0< -g s) by lra. destruct (C (-g s) E) as [d [d0 Hd]]. exists (d/2). split. lra. intros u Hu. destruct (Req_dec u s) as [->|N]. lra. assert (P: Rabs (g u-g s)< -g s). { apply (Hd u). split. split. exact I. intro Q. apply N. symmetry. exact Q. simpl. unfold R_dist. rewrite Rabs_right; lra. } apply Rabs_def2 in P. lra.
 - specialize (K He). apply is_derive_Reals in D. destruct (D (-l) ltac:(lra)) as [d Hd]. exists (d/2). pose proof (cond_pos d). split. lra. intros u Hu. destruct (Req_dec u s) as [->|N]. lra. pose proof (Hd (u-s) ltac:(lra) ltac:(rewrite Rabs_right; lra)) as P. replace (s+(u-s)) with u in P by ring. rewrite He,Rminus_0_r in P. apply Rabs_def2 in P. destruct P as [P _]. assert (g u/(u-s)<0) by lra. assert (E: g u = g u/(u-s)*(u-s)) by (field; lra). rewrite E. nra. Qed.
Lemma clos (g:R->R) s : continuous g s -> 0<s -> (forall u, 0<=u<s -> g u<=0) -> g s<=0.
Proof. intros C S H. destruct (Rle_lt_dec (g s) 0) as [|P]; auto. exfalso. apply continuity_pt_filterlim in C. destruct (C (g s) P) as [d [d0 Hd]]. set (u := s-Rmin (d/2) (s/2)). assert (M: 0<Rmin (d/2) (s/2)<=s/2 /\ Rmin (d/2) (s/2)<=d/2). { repeat split. apply Rmin_glb_lt; lra. apply Rmin_r. apply Rmin_l. } pose proof (H u ltac:(unfold u; lra)) as Q. assert (P2: Rabs (g u-g s)<g s). { apply (Hd u). split. split. exact I. unfold u; lra. simpl. unfold R_dist,u. rewrite Rabs_left1; lra. } apply Rabs_def2 in P2. lra. Qed.
Lemma induc (P:R->Prop) T : 0<=T -> P 0 -> (forall s, 0<s<=T -> (forall u, 0<=u<s -> P u) -> P s) -> (forall s, 0<=s<T -> (forall u, 0<=u<=s -> P u) -> exists d, 0<d /\ forall u, s<=u<=s+d -> u<=T -> P u) -> forall u, 0<=u<=T -> P u.
Proof. intros HT P0 Cl Op. set (E := fun s => 0<=s<=T /\ forall u, 0<=u<=s -> P u). assert (E0: E 0). { split. lra. intros u Hu. now replace u with 0 by lra. }
 destruct (completeness E) as [s [U L]]. { exists T. intros s [H _]. lra. } { now exists 0. }
 assert (Hs: 0<=s<=T). { split. now apply U. apply L. intros z [H _]. lra. }
 assert (B: forall u, 0<=u<s -> P u). { intros u Hu. destruct (classic (exists z, E z /\ u<z)) as [[z [[_ Hz] Hu']]|N]. apply Hz. lra. exfalso. assert (is_upper_bound E u). { intros z Hz. destruct (Rle_lt_dec z u); auto. exfalso. apply N. now exists z. } pose proof (L u H). lra. }
 assert (Ps: forall u, 0<=u<=s -> P u). { intros u Hu. destruct (Req_dec u s) as [->|]. 2:apply B; lra. destruct (Req_dec s 0) as [->|]. exact P0. apply Cl; auto. lra. }
 destruct (Req_dec s T) as [->|N]. exact Ps. exfalso. destruct (Op s ltac:(lra) Ps) as [d [d0 Hd]]. set (z := Rmin (s+d) T). assert (Hz: s<z<=T /\ z<=s+d). { unfold z. repeat split. apply Rmin_glb_lt; lra. apply Rmin_r. apply Rmin_l. } assert (E z). { split. lra. intros u Hu. destruct (Rle_dec u s). apply Ps; lra. apply Hd; lra. } pose proof (U z H). lra. Qed.
(* contraintes : valeur <= 0, et derivee *)
Definition Lc : list ((vec->R)*(vec->R)) :=
 [(fun x => yy x 0-s16 nRho,fun x => dy x 0);(fun x => -yy x 0-s16 nRho,fun x => -dy x 0);(fun x => yy x 1-s16 nRho,fun x => dy x 1);(fun x => -yy x 1-s16 nRho,fun x => -dy x 1);(fun x => yy x 2-s16 nRho,fun x => dy x 2);(fun x => -yy x 2-s16 nRho,fun x => -dy x 2);
  (fun x => zc x 2-s16 nZm,fun x => dz x 2);(fun x => -zc x 2-s16 nZm,fun x => -dz x 2);(fun x => zrd x-s16 nZd,dzd);(fun x => -zrd x-s16 nZd,fun x => -dzd x);
  (fun x => x 8%nat-s16 nE1,fun x => 2*x 8%nat*mA x);(fun x => bb x-rq qBe-1/10,mB);(fun x => -(bb x-rq qBe)-1/10,fun x => -mB x);(fun x => zr3 x-s16 nZs,dz3);(fun x => -zr3 x-s16 nZs,fun x => -dz3 x)].
Definition Ct (x:vec) := forall p, In p Lc -> fst p x<=0.
Lemma ab v b : Rabs v<=b <-> v-b<=0 /\ -v-b<=0. Proof. rewrite Rabs_le_between. split; lra. Qed.
Lemma Ct_ok x : x 0%nat+x 2%nat+x 4%nat = 3 -> x 6%nat = 1 -> x 7%nat = 1 -> 0<=x 8%nat -> Kx x = 0 -> (Ct x <-> (InN x /\ Rabs (zr3 x)<=s16 nZs)).
Proof. intros Ha H6 H7 H8 HK. split.
 - intro H. assert (G: List.Forall (fun p:(vec->R)*(vec->R) => fst p x<=0) Lc) by (apply Forall_forall; exact H). clear H. unfold Lc in G. repeat (apply Forall_cons_iff in G; let K := fresh "K" in destruct G as [K G]; cbn [fst] in K). clear G. split; [constructor; auto|]; try (apply ab; split; assumption).
   + intros j Hj. cas j 3%nat; try lia; apply ab; split; assumption. + split; auto. lra.
 - intros [I Z]. intros p Hp. pose proof (N_y x I 0%nat ltac:(lia)) as Y0. pose proof (N_y x I 1%nat ltac:(lia)) as Y1. pose proof (N_y x I 2%nat ltac:(lia)) as Y2. pose proof (N_z x I) as Z2. pose proof (N_d x I) as D. pose proof (N_e x I) as E. pose proof (N_b x I) as B. apply ab in Y0,Y1,Y2,Z2,D,B,Z. unfold Lc in Hp. cbn [In] in Hp. repeat destruct Hp as [<-|Hp]; cbn [fst]; try tauto; lra. Qed.
Lemma Ct_strict x : InN x -> Rabs (zr3 x)<=s16 nZs -> (forall j, (j<3)%nat -> Rabs (yy x j)<s16 nRho) -> forall p, In p Lc -> fst p x = 0 -> snd p x<0.
Proof. intros I Z Y p Hp. destruct (faces x I Z) as [[C1 [C2 [C3 C4]]] C5]. pose proof (Y 0%nat ltac:(lia)) as Y0. pose proof (Y 1%nat ltac:(lia)) as Y1. pose proof (Y 2%nat ltac:(lia)) as Y2. apply Rabs_def2 in Y0,Y1,Y2,C1,C2,C4,C5. assert (P1: 0<rq qLa) by (unfold rq,qLa; cbn [fst snd]; lra). assert (P2: 0<s16 nE1) by (unfold s16,nE1; lra).
 unfold Lc in Hp. cbn [In] in Hp. repeat destruct Hp as [<-|Hp]; cbn [fst snd]; intro E; try lra; try tauto; try nra.
 all: first [assert (Q1: zrd x = s16 nZd) by lra; rewrite Q1 in C2; lra|assert (Q1: zrd x = -s16 nZd) by lra; rewrite Q1 in C2; lra|assert (Q1: zr3 x = s16 nZs) by lra; rewrite Q1 in C1; lra|assert (Q1: zr3 x = -s16 nZs) by lra; rewrite Q1 in C1; lra]. Qed.
Lemma Ct_der f A B t : solB f A B -> A<t<B -> mu_ (f t)<>0 -> forall p, In p Lc -> is_derive (fun t => fst p (Nm (f t))) t ((mu_ (f t))^3*snd p (Nm (f t))).
Proof. intros S Ht M p Hp. pose proof (d_yy f A B t S Ht M) as Y. pose proof (d_zc f A B t S Ht M 2%nat ltac:(lia)) as Z. pose proof (d_zrd f A B t S Ht M) as D. pose proof (d_zr3 f A B t S Ht M) as Z3. pose proof (d_e8 f A B t S Ht M) as E. pose proof (d_bb f A B t S Ht M) as Bb. pose proof (Y 0%nat ltac:(lia)) as Y0. pose proof (Y 1%nat ltac:(lia)) as Y1. pose proof (Y 2%nat ltac:(lia)) as Y2. clear Y.
 unfold Lc in Hp. cbn [In] in Hp. repeat destruct Hp as [<-|Hp]; cbn [fst snd]; try tauto; (eapply dval; [der|ring]). Qed.
(* bornes grossieres *)
Lemma zc_b x : InN x -> Rabs (zc x 0)<=1/10 /\ Rabs (zc x 1)<=1/10 /\ Rabs (zc x 2)<=1/10.
Proof. intro I. pose proof (sy0 x (N_a x I)) as Sy. pose proof (sz0 x (N_a x I)) as Sz. pose proof (N_y x I 0%nat ltac:(lia)) as Y0. pose proof (N_y x I 1%nat ltac:(lia)) as Y1. pose proof (N_y x I 2%nat ltac:(lia)) as Y2. pose proof (N_z x I) as Z2. pose proof (N_d x I) as D. pose proof (N_e x I) as E. apply Rabs_le_between in Y0,Y1,Y2,Z2,D.
 set (zd := zc x 0-zc x 1). assert (Ez: zd*(1+rq qNB*yy x 2/2+rq qNC*zc x 2) = zrd x-rq qNA*((yy x 0-yy x 1)*yy x 2)-rq qNB*((yy x 0-yy x 1)*zc x 2)/2+rq qND*(x 8%nat*(yy x 0-yy x 1))).
 { unfold zrd,redr,pd,cd_,zd. replace (yy x 2) with (-(yy x 0+yy x 1)) by lra. replace (zc x 2) with (-(zc x 0+zc x 1)) by lra. field. }
 set (y0 := yy x 0) in *. set (y1 := yy x 1) in *. set (y2 := yy x 2) in *. set (z2 := zc x 2) in *. set (d := zrd x) in *. set (e := x 8%nat) in *. clearbody y0 y1 y2 d e. unfold rq,qNA,qNB,qNC,qND in Ez. cbn [fst snd] in Ez. unfold s16,nRho,nZm,nZd,nE1 in *.
 set (w := y0-y1) in *. assert (W: -(1/2)<=w<=1/2) by (unfold w; lra). clearbody w. assert (P1: -(1/8)<=w*y2<=1/8) by nra. assert (P2: -(1/28)<=w*z2<=1/28) by nra. assert (P3: -(1/100)<=e*w<=1/100) by nra. set (p1 := w*y2) in *. set (p2 := w*z2) in *. set (p3 := e*w) in *. clearbody p1 p2 p3.
 assert (De: 3/4<=1+-975/1000*y2/2+2013/1000*z2) by lra. set (de := 1+-975/1000*y2/2+2013/1000*z2) in *. clearbody de. assert (Zd: -(1/16)<=zd<=1/16). { split; nra. }
 assert (E0: zc x 0 = (zd-z2)/2) by (unfold zd,z2 in *; lra). assert (E1: zc x 1 = -(zd+z2)/2) by (unfold zd,z2 in *; lra). rewrite E0,E1. clearbody zd z2. repeat split; apply Rabs_le; lra. Qed.
Lemma aa_b x j : InN x -> (j<3)%nat -> 1/2<=x (2*j)%nat<=3/2.
Proof. intros I Hj. destruct (zc_b x I) as [Z0 [Z1 Z2]]. pose proof (N_y x I j Hj) as Y. assert (Z: Rabs (zc x j)<=1/10) by (cas j 3%nat; try lia; assumption). pose proof (yz x j) as E. unfold uu in E. apply Rabs_le_between in Y,Z. unfold s16,nRho in Y. lra. Qed.
Lemma bb_b x j : InN x -> (j<3)%nat -> Rabs (x (2*j+1)%nat)<=4.
Proof. intros I Hj. destruct (zc_b x I) as [Z0 [Z1 Z2]]. pose proof (N_y x I j Hj) as Y. assert (Z: Rabs (zc x j)<=1/10) by (cas j 3%nat; try lia; assumption). pose proof (oyz x j) as E. unfold ob in E. pose proof (N_b x I) as Bb. apply Rabs_le_between in Y,Z,Bb. unfold s16,nRho in Y. unfold rq,qOp,qOm,qBe in *. cbn [fst snd] in *. apply Rabs_le. lra. Qed.
