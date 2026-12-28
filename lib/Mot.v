(* De « assez de zeros pour conclure » a la lettre forcee, pour un mouvement de Newton. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Zeros Bloc1 Bloc4 Bloc5 Bloc7 Evt Pas Case Lien1 Lien2 Lien3 Lien4 Lien5 Lien6 Trois. Require Ham. Import ListNotations. Open Scope R_scope.
Lemma tvi (g:R->R) a b y : a<=b -> (forall t, a<=t<=b -> continuous g t) -> g a<=y<=g b -> exists t, a<=t<=b /\ g t = y.
Proof. intros ab C [H1 H2]. destruct (Req_dec (g a) y) as [E|E1]. exists a. split; auto. lra. destruct (Req_dec (g b) y) as [E|E2]. exists b. split; auto. lra. assert (a<b). { destruct (Req_dec a b) as [->|]; lra. }
 destruct (IVT_interv (fun t => g t-y) a b) as [z [Hz Ez]]; auto; try lra. intros c Hc. apply continuity_pt_filterlim. apply (continuous_minus g (fun _ => y) c). now apply C. apply continuous_const. exists z. split; auto. lra. Qed.
(* lettres *)
Definition carre (x:vec) (q:nat) := match q with 0 => (x 0%nat*x 0%nat*Ss x-x 2%nat*x 2%nat*(x 4%nat*x 4%nat))%R | 1 => (x 2%nat*x 2%nat*Ss x-x 0%nat*x 0%nat*(x 4%nat*x 4%nat))%R | _ => (x 4%nat*x 4%nat*Ss x-x 0%nat*x 0%nat*(x 2%nat*x 2%nat))%R end%nat.
Lemma sq_pos a : a<>0 -> 0<a*a. Proof. intro H. destruct (Rdichotomy _ _ H); nra. Qed.
Lemma lettre m f ep ps0 u t q : ep*ep = 1 -> Pk (f u) -> Sf f ep u*Sf f ep u = Ss (f u) -> (forall i, (i<11)%nat -> Zh f ep ps0 u i = Yn m t i) -> (q<3)%nat -> (f u (2*q)%nat = 0 <-> milieu m (S q) t).
Proof. intros Ep [P1 [P2 P3]] S2 E Hq. pose proof (Ss_pos (f u) P1) as Sp. pose proof (E 0%nat ltac:(lia)) as E0. pose proof (E 1%nat ltac:(lia)) as E1. pose proof (E 2%nat ltac:(lia)) as E2. pose proof (E 3%nat ltac:(lia)) as E3. clear E. cbn [Zh Yn] in *. unfold px_,py_ in *. pose proof (CN f ep ps0 u) as Q.
 set (C := Cc f ep ps0 u) in *. set (Nw := Nn f ep ps0 u) in *. set (S := Sf f ep u) in *. clearbody C Nw S.
 assert (S0: S<>0) by (intro Z; rewrite Z in S2; lra). pose proof (yq2 (f u) P1) as Y2. assert (X2: R1 (f u)*Xq2 (f u) = f u 0%nat*f u 0%nat*f u 2%nat*f u 2%nat-Ss (f u)*f u 4%nat*f u 4%nat) by (unfold Xq2; field; exact P1). pose proof (nq2 (f u) P1) as N2.
 set (a1 := f u 0%nat) in *. set (a2 := f u 2%nat) in *. set (a3 := f u 4%nat) in *. set (s := Ss (f u)) in *. set (r1 := R1 (f u)) in *. set (r2 := R2 (f u)) in *. set (xx := Xq2 (f u)) in *. set (yv := Yq2 (f u)) in *.
 assert (Er1: r1 = a2*a2+a3*a3) by reflexivity. assert (Er2: r2 = a1*a1+a3*a3) by reflexivity. assert (Er3: R3 (f u) = a1*a1+a2*a2) by reflexivity. assert (Es: s = a1*a1+a2*a2+a3*a3) by reflexivity. rewrite Er3 in P3. assert (Fq: f u (2*q)%nat = match q with O => a1 | S O => a2 | _ => a3 end) by (cas q 3%nat; try lia; reflexivity). rewrite Fq. clear Fq. clearbody a1 a2 a3 s r1 r2 xx yv.
 assert (Al: (X m 2 t-X m 1 t)*(Y m 3 t-Y m 1 t)-(Y m 2 t-Y m 1 t)*(X m 3 t-X m 1 t) = S*(-2*a1*a2*a3)).
 { replace (X m 2 t-X m 1 t) with (-((X m 3 t-X m 2 t)+(X m 1 t-X m 3 t))) by ring. replace (Y m 2 t-Y m 1 t) with (-((Y m 3 t-Y m 2 t)+(Y m 1 t-Y m 3 t))) by ring. replace (X m 3 t-X m 1 t) with (-(X m 1 t-X m 3 t)) by ring. replace (Y m 3 t-Y m 1 t) with (-(Y m 1 t-Y m 3 t)) by ring. rewrite <- E0,<- E1,<- E2,<- E3,<- Y2. transitivity ((C*C+Nw*Nw)*(r1*yv*S)). ring. rewrite Q. ring. }
 assert (Dt: (X m 3 t-X m 2 t)*(X m 1 t-X m 3 t)+(Y m 3 t-Y m 2 t)*(Y m 1 t-Y m 3 t) = a1*a1*a2*a2-s*a3*a3). { rewrite <- E0,<- E1,<- E2,<- E3,<- X2. transitivity ((C*C+Nw*Nw)*(r1*xx)). ring. rewrite Q. ring. }
 assert (N11: (X m 3 t-X m 2 t)*(X m 3 t-X m 2 t)+(Y m 3 t-Y m 2 t)*(Y m 3 t-Y m 2 t) = r1*r1). { rewrite <- E0,<- E1. transitivity ((C*C+Nw*Nw)*(r1*r1)). ring. rewrite Q. ring. }
 assert (N22: (X m 1 t-X m 3 t)*(X m 1 t-X m 3 t)+(Y m 1 t-Y m 3 t)*(Y m 1 t-Y m 3 t) = r2*r2). { rewrite <- E2,<- E3,<- N2,<- S2. transitivity ((C*C+Nw*Nw)*(xx*xx+S*S*(yv*yv))). ring. rewrite Q. ring. }
 assert (V1: vers m 1 2 3 t = a1*a1*s-a2*a2*(a3*a3)). { unfold vers. transitivity (((X m 3 t-X m 2 t)*(X m 1 t-X m 3 t)+(Y m 3 t-Y m 2 t)*(Y m 1 t-Y m 3 t))+((X m 1 t-X m 3 t)*(X m 1 t-X m 3 t)+(Y m 1 t-Y m 3 t)*(Y m 1 t-Y m 3 t))). ring. rewrite Dt,N22,Er2,Es. ring. }
 assert (V2: vers m 2 3 1 t = a2*a2*s-a1*a1*(a3*a3)). { unfold vers. transitivity (((X m 3 t-X m 2 t)*(X m 1 t-X m 3 t)+(Y m 3 t-Y m 2 t)*(Y m 1 t-Y m 3 t))+((X m 3 t-X m 2 t)*(X m 3 t-X m 2 t)+(Y m 3 t-Y m 2 t)*(Y m 3 t-Y m 2 t))). ring. rewrite Dt,N11,Er1,Es. ring. }
 assert (V3: vers m 3 1 2 t = a3*a3*s-a1*a1*(a2*a2)). { unfold vers. transitivity (-((X m 3 t-X m 2 t)*(X m 1 t-X m 3 t)+(Y m 3 t-Y m 2 t)*(Y m 1 t-Y m 3 t))). ring. rewrite Dt. ring. }
 clear E0 E1 E2 E3 X2 Y2 N2 Dt N11 N22. unfold milieu,aligne. rewrite Al.
 assert (Z3: S*(-2*a1*a2*a3) = 0 <-> (a1 = 0 \/ a2 = 0 \/ a3 = 0)). { split. intro Z. apply Rmult_integral in Z. destruct Z as [Z|Z]; [now elim S0|]. apply Rmult_integral in Z. destruct Z as [Z|Z]; auto. apply Rmult_integral in Z. destruct Z as [Z|Z]; auto. left. lra. intros [-> |[-> | ->]]; ring. }
 rewrite Z3. rewrite Er1 in P1. rewrite Er2 in P2. clear Z3 Al.
 assert (n12: a1 = 0 -> a2 = 0 -> False) by (intros -> ->; apply P3; ring). assert (n13: a1 = 0 -> a3 = 0 -> False) by (intros -> ->; apply P2; ring). assert (n23: a2 = 0 -> a3 = 0 -> False) by (intros -> ->; apply P1; ring).
 cas q 3%nat; try lia; cbv iota; rewrite ?V1,?V2,?V3; split.
 - intro Z. split; auto. pose proof (sq_pos a2 (n12 Z)). pose proof (sq_pos a3 (n13 Z)). subst a1. nra.
 - intros [[Z|[Z|Z]] H]; auto; exfalso; [pose proof (sq_pos a1 (fun K => n12 K Z)); subst a2|pose proof (sq_pos a1 (fun K => n13 K Z)); subst a3]; nra.
 - intro Z. split; auto. pose proof (sq_pos a1 (fun H => n12 H Z)). pose proof (sq_pos a3 (n23 Z)). subst a2. nra.
 - intros [[Z|[Z|Z]] H]; auto; exfalso; [pose proof (sq_pos a2 (n12 Z)); subst a1|pose proof (sq_pos a2 (fun K => n23 K Z)); subst a3]; nra.
 - intro Z. split; auto. pose proof (sq_pos a1 (fun H => n13 H Z)). pose proof (sq_pos a2 (fun H => n23 H Z)). subst a3. nra.
 - intros [[Z|[Z|Z]] H]; auto; exfalso; [pose proof (sq_pos a3 (n13 Z)); subst a1|pose proof (sq_pos a3 (n23 Z)); subst a2]; nra. Qed.
Lemma milieu_u m i j t : corps i -> corps j -> milieu m i t -> milieu m j t -> i = j.
Proof. intros Hi Hj [_ H] [_ K]. unfold vers in *. pose proof (pow2_ge_0 (X m 2 t-X m 1 t)). pose proof (pow2_ge_0 (Y m 2 t-Y m 1 t)). pose proof (pow2_ge_0 (X m 3 t-X m 1 t)). pose proof (pow2_ge_0 (Y m 3 t-Y m 1 t)). pose proof (pow2_ge_0 (X m 3 t-X m 2 t)). pose proof (pow2_ge_0 (Y m 3 t-Y m 2 t)). destruct Hi as [-> |[-> | ->]]; destruct Hj as [-> |[-> | ->]]; auto; exfalso; nra. Qed.
