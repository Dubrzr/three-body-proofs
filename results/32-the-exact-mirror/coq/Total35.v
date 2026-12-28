(* Le concurrent complet, du depart permis jusqu'au triangle y, et son cout. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Exis30 Lisse30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Lcb30 Paire30 Relev35 Cout35 Depart35 Detour35 Detreel35 Piece35 Pres35 Concu35. Open Scope R_scope.
Definition D0 (pat:nat) := match pat with 0%nat | 1%nat => 1 | _ => 0 end. Definition D1 (pat:nat) := match pat with 1%nat => 0 | _ => 1 end.
Definition tt_ (pat:nat) := match pat with 0%nat => 2%nat | 1%nat => 1%nat | _ => 0%nat end.
Lemma dde_ pat e : (e<3)%nat -> (e = tt_ pat -> dde (D0 pat) (D1 pat) e = 0) /\ (e <> tt_ pat -> dde (D0 pat) (D1 pat) e*dde (D0 pat) (D1 pat) e = 1).
Proof. revert e. destruct pat as [|[|pat]]; apply t3; cbn [dde D0 D1 tt_]; split; intro H; try lra; try lia; try (now elim H). Qed.
Lemma som_lin n (f g k:nat->R) a b : som n (fun q => a*f q+b*g q+k q) = a*som n f+b*som n g+som n k. Proof. induction n as [|n IH]; cbn [som]. ring. rewrite IH. ring. Qed.
Lemma som_cst n c : som n (fun _ => c) = INR n*c. Proof. induction n as [|n IH]. cbn [som]. simpl. ring. cbn [som]. rewrite IH,S_INR. ring. Qed.
Lemma sK1 : som 190 (fun q => A1 q*(uq (S q)^2-uq q^2)) = 0.080015 /\ som 190 (fun q => A2 q*(uq (S q)^2-uq q^2)) = 0.07493 /\ som 190 (fun q => (A1 q^2+A2 q^2)/2*(uq (S q)^3-uq q^3)) = 0.06944726125.
Proof. destruct sommes as [a [b c]]. apply (f_equal IZR) in a. apply (f_equal IZR) in b. apply (f_equal IZR) in c. rewrite zsom_som in a,b,c. split; [|split].
 - rewrite (som_ext 190 _ (fun q => /400000000*IZR (sx (seg_ (ju q))*(2*ju q+1)))). rewrite som_scal,a. lra. intros q _. rewrite uq_S. unfold A1,uq. rewrite !mult_IZR,!plus_IZR,!mult_IZR. field.
 - rewrite (som_ext 190 _ (fun q => /400000000*IZR (sy (seg_ (ju q))*(2*ju q+1)))). rewrite som_scal,b. lra. intros q _. rewrite uq_S. unfold A2,uq. rewrite !mult_IZR,!plus_IZR,!mult_IZR. field.
 - rewrite (som_ext 190 _ (fun q => /1600000000000000*IZR ((sx (seg_ (ju q))*sx (seg_ (ju q))+sy (seg_ (ju q))*sy (seg_ (ju q)))*(3*(ju q*ju q)+3*ju q+1)))). rewrite som_scal,c. lra. intros q _. rewrite uq_S. unfold A1,A2,uq. rewrite !mult_IZR,!plus_IZR,!mult_IZR. field. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation attl := (attl m1 m2 m3). Notation S3 := (S3 m1 m2 m3).
Section P.
Variables (h l Tc C0 kp:R) (pat:nat) (z y:vec). Hypotheses (h0 : 0<=h) (l0 : 0<l) (T0 : 0<Tc) (EC : C0*(Ms*Tc) = l*l) (ET : 9*Tc = 2*C0*l) (k2 : kp*kp = 1).
Notation dd e := (dde (D0 pat) (D1 pat) e). Notation nz := (nz z). Notation tt := (tt_ pat).
Hypothesis Hm : forall e, (e<3)%nat -> e<>tt -> (997/1000)^2<=nz e<=(1003/1000)^2 /\ -(6/1000)<=dd e*s1 e z+1732/1000*(dd e*kp*s2 e z).
Hypothesis Ht : 0<nz tt. Hypothesis Ey : ext4 y (fun i => l*z i).
Definition G_ e := 2/3*nz e+(if Nat.eq_dec e tt then 2/3/sqrt (nz e) else 2/3-3/1000).
Lemma C0_ : 0<C0. Proof. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. apply Rnot_le_lt. intro L. assert (0<Ms*Tc) by now apply Rmult_lt_0_compat. assert (0<l*l) by now apply Rmult_lt_0_compat. assert (C0*(Ms*Tc)<=0) by (apply Rmult_le_0_r; lra). lra. Qed.
(* le module d'un cote qui bouge, vu dans la bonne orientation *)
Lemma nh_m e c1 c2 a1 a2 u : (e<3)%nat -> e<>tt -> nh kp (D0 pat) (D1 pat) z e c1 c2 a1 a2 u = nr (u^2*(dd e*s1 e z)+(c1+a1*u^3)) (u^2*(dd e*kp*s2 e z)+(c2+a2*u^3)).
Proof. intros He Ne. destruct (dde_ pat e He) as [_ q]. specialize (q Ne). unfold nh. apply Rsqr_inj; try apply nr0. unfold Rsqr. rewrite !nr2. set (d := dd e) in *. set (A := c1+a1*u^3). set (B := c2+a2*u^3).
 replace ((u^2*(d*s1 e z)+A)^2+(u^2*(d*kp*s2 e z)+B)^2) with (d*d*(u^2*s1 e z)^2+2*d*(u^2*s1 e z)*A+A^2+(d*d*(kp*kp)*(u^2*s2 e z)^2+2*d*kp*(u^2*s2 e z)*B+B^2)) by ring. replace ((u^2*s1 e z+d*A)^2+(u^2*s2 e z+d*(kp*B))^2) with ((u^2*s1 e z)^2+2*d*(u^2*s1 e z)*A+d*d*A^2+((u^2*s2 e z)^2+2*d*kp*(u^2*s2 e z)*B+d*d*(kp*kp)*B^2)) by ring. rewrite q,k2. ring. Qed.
Lemma nr_u2 u X Y : 0<=u -> nr (u^2*X) (u^2*Y) = u^2*nr X Y.
Proof. intro H. apply Rsqr_inj. apply nr0. apply Rmult_le_pos; [apply pow2_ge_0|apply nr0]. unfold Rsqr. rewrite nr2. replace (u^2*nr X Y*(u^2*nr X Y)) with (u^2*u^2*(nr X Y*nr X Y)) by ring. rewrite nr2. ring. Qed.
Lemma nh_t e c1 c2 a1 a2 u : (e<3)%nat -> e=tt -> 0<=u -> nh kp (D0 pat) (D1 pat) z e c1 c2 a1 a2 u = u^2*sqrt (nz e).
Proof. intros He Ee Hu. destruct (dde_ pat e He) as [q _]. specialize (q Ee). unfold nh. rewrite q,!Rmult_0_l,!Rplus_0_r. rewrite nr_u2 by auto. reflexivity. Qed.
Theorem concurrent : forall ep, 0<ep -> exists X Z, Dep X /\ rel Z /\ ext4 Z y /\ attl h X Z (C0*S3 G_+h*Tc+ep).
Proof. intros ep e0. pose proof C0_ as c0. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. pose proof (smu0 m1 m2 m3 M1 M2 M3) as s0. assert (tl: (tt<3)%nat) by (destruct pat as [|[|q]]; cbn; lia).
 (* les bornes par morceau *)
 assert (Q: forall e, (e<3)%nat -> exists b:nat->R, (forall q u, (q<190)%nat -> uq q<=u<=uq (S q) -> 0<nh kp (D0 pat) (D1 pat) z e (K1_ q) (K2_ q) (A1 q) (A2 q) u /\ 2/3*u^2/nh kp (D0 pat) (D1 pat) z e (K1_ q) (K2_ q) (A1 q) (A2 q) u<=b q) /\
  som 190 b/200+som 190 (Ki kp (D0 pat) (D1 pat) z e)<=(if Nat.eq_dec e tt then 19/20*(2/3/sqrt (nz e)) else 0.5725417-(0.04*(dd e*s1 e z)-0.01969*(dd e*kp*s2 e z))+0.06944726125)).
 { intros e He. destruct (Nat.eq_dec e tt) as [Et|Et].
   - exists (fun _ => 2/3/sqrt (nz e)). assert (nt: 0<nz e) by (rewrite Et; exact Ht). assert (sn: 0<sqrt (nz e)) by now apply sqrt_lt_R0. split.
     + intros q u Hq Hu. pose proof (uq0 q) as uz. assert (up: 0<u) by lra. rewrite (nh_t e _ _ _ _ u He Et ltac:(lra)). assert (0<u^2) by now apply pow_lt. split. now apply Rmult_lt_0_compat. right. field. split; lra.
     + rewrite som_cst. rewrite (som_ext 190 _ (fun _ => 0)). rewrite som_cst. replace (INR 190) with 190 by (rewrite INR_IZR_INZ; reflexivity). right. field. lra. intros q _. unfold Ki,ke. destruct (dde_ pat e He) as [z1 _]. rewrite (z1 Et). field.
   - destruct (Hm e He Et) as [n1 n2]. destruct (dde_ pat e He) as [_ d2]. specialize (d2 Et). set (d := dd e) in *. set (w1 := d*s1 e z) in *. set (w2 := d*kp*s2 e z) in *. assert (nw_: w1^2+w2^2 = nz e). { unfold w1,w2,Piece35.nz. replace ((d*s1 e z)^2+(d*kp*s2 e z)^2) with (d*d*(s1 e z^2+kp*kp*s2 e z^2)) by ring. rewrite d2,k2. ring. }
     destruct (detour w1 w2 ltac:(rewrite nw_; exact n1) n2) as [b [Hb Sb]]. exists b. split.
     + intros q u Hq Hu. pose proof (uq0 q) as uz. assert (up: 0<u) by lra. assert (u2: 0<u^2) by now apply pow_lt. rewrite uq_S in Hu. destruct (Hb q u Hq Hu) as [p1 p2]. rewrite (nh_m e _ _ _ _ u He Et). fold d w1 w2.
       assert (E: nr (u^2*w1+(K1_ q+A1 q*u^3)) (u^2*w2+(K2_ q+A2 q*u^3)) = u^2*nr (w1+xsi sx cx (ju q) u) (w2+xsi sy cy (ju q) u)). { rewrite <- nr_u2 by lra. unfold xsi,K1_,K2_,A1,A2. f_equal; field; lra. } rewrite E. split. now apply Rmult_lt_0_compat. eapply Rle_trans; [|exact p2]. right. field. split; lra.
     + destruct sK1 as [k1 [k3 k4]]. assert (EK: som 190 (Ki kp (D0 pat) (D1 pat) z e) = w1*0.080015+w2*0.07493+0.06944726125). { rewrite <- k1,<- k3,<- k4,<- som_lin. apply som_ext. intros q _. unfold Ki,ke. fold d. unfold w1,w2. replace (d^2) with 1 by (rewrite <- d2; ring). field. } rewrite EK. lra. }
 destruct (Q 0%nat ltac:(lia)) as [b0 [B0 S0]]. destruct (Q 1%nat ltac:(lia)) as [b1 [B1 S1]]. destruct (Q 2%nat ltac:(lia)) as [b2 [B2 S2]]. set (B := fun e => match e with 0%nat => b0 | 1%nat => b1 | _ => b2 end).
 assert (HB: forall q e u, (q<190)%nat -> (e<3)%nat -> uq q<=u<=uq (S q) -> 0<nh kp (D0 pat) (D1 pat) z e (K1_ q) (K2_ q) (A1 q) (A2 q) u /\ 2/3*u^2/nh kp (D0 pat) (D1 pat) z e (K1_ q) (K2_ q) (A1 q) (A2 q) u<=B e q). { intros q e u Hq He Hu. revert e He. apply t3; [apply B0|apply B1|apply B2]; auto. }
 assert (SB: forall e, (e<3)%nat -> som 190 (B e)/200+som 190 (Ki kp (D0 pat) (D1 pat) z e)<=(if Nat.eq_dec e tt then 19/20*(2/3/sqrt (nz e)) else 0.5725417-(0.04*(dd e*s1 e z)-0.01969*(dd e*kp*s2 e z))+0.06944726125)). { apply t3; [exact S0|exact S1|exact S2]. }
 clear Q B0 B1 B2 S0 S1 S2.
 (* le tout debut *)
 set (sn := sqrt (nz tt)). assert (sn0: 0<sn) by now apply sqrt_lt_R0. destruct (tout_pres m1 m2 m3 M1 M2 M3 h pat (l*(4/100)) (3/2/sn) h0 ltac:(apply Rmult_lt_0_compat; lra) ltac:(apply Rlt_le,Rdiv_lt_0_compat; lra) (ep/2) ltac:(lra)) as [r0 [r00 Pr]].
 set (gg := C0*(24*(mu 0+mu 1+mu 2))+1). assert (g0: 0<gg) by (unfold gg; assert (0<C0*(24*(mu 0+mu 1+mu 2))) by (apply Rmult_lt_0_compat; lra); lra).
 set (u0 := Rmin (1/40) (Rmin (r0/(l*sn)) (ep/2/gg))). assert (ls: 0<l*sn) by now apply Rmult_lt_0_compat. assert (up: 0<u0) by (unfold u0; apply Rmin_glb_lt; [lra|apply Rmin_glb_lt; apply Rdiv_lt_0_compat; lra]). pose proof (Rmin_l (1/40) (Rmin (r0/(l*sn)) (ep/2/gg))) as v1. pose proof (Rmin_r (1/40) (Rmin (r0/(l*sn)) (ep/2/gg))) as v2. pose proof (Rmin_l (r0/(l*sn)) (ep/2/gg)) as v3. pose proof (Rmin_r (r0/(l*sn)) (ep/2/gg)) as v4. fold u0 in v1,v2.
 assert (uu: 0<u0^2<=u0) by (split; [now apply pow_lt|nra]). assert (u3: 0<u0^3<=u0^2/20) by (split; [now apply pow_lt|nra]).
 set (c1 := 4900775/100000000). set (a1 := 16). set (a2 := -(7876/1000)). set (p := pos l kp (D0 pat) (D1 pat) z c1 0 a1 a2 u0).
 assert (Mv: forall e, (e<3)%nat -> e<>tt -> Rabs (s1 e z)<=1003/1000 /\ Rabs (s2 e z)<=1003/1000). { intros e He Ne. destruct (Hm e He Ne) as [[_ n] _]. unfold Piece35.nz in n. split; apply Rabs_le; nra. }
 assert (kb: Rabs kp = 1). { assert (K: Rabs kp*Rabs kp = 1) by (rewrite <- Rabs_mult,k2; apply Rabs_R1). pose proof (Rabs_pos kp). nra. }
 assert (St: exists t1 t2 n1 n2, ext4 (emb pat t1 t2 n1 n2) p /\ nr t1 t2 = l*(u0^2*sn) /\ l*(4/100)<=n1 /\ Rabs n2<=l*(3/2*u0^2)).
 { assert (T: ns tt p = l*(u0^2*sn)) by (unfold p; rewrite pos_n by auto; rewrite (nh_t tt _ _ _ _ u0 tl eq_refl ltac:(lra)); reflexivity).
   assert (V: forall s, Rabs s<=1003/1000 -> l*(4/100)<=l*(u0^2*s+1*(c1+a1*u0^3)) /\ Rabs (l*(u0^2*s+1*(kp*(0+a2*u0^3))))<=l*(3/2*u0^2)). { intros s Hs. split. - apply Rmult_le_compat_l. lra. apply Rabs_le_between in Hs. unfold c1,a1. nra. - rewrite Rabs_mult,(Rabs_right l) by lra. apply Rmult_le_compat_l. lra. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult,kb,Rabs_R1,(Rabs_right (u0^2)) by lra. rewrite Rplus_0_l. rewrite Rabs_mult,(Rabs_right (u0^3)) by lra. replace (Rabs a2) with (7876/1000) by (unfold a2; rewrite Rabs_Ropp,Rabs_right; lra). nra. }
   destruct pat as [|[|q]].
   - exists (p 0%nat-p 2%nat),(p 1%nat-p 3%nat),(p 2%nat),(p 3%nat). split. intros i Hi. revert i Hi. apply q4; cbn [emb]; ring. split. exact T. destruct (Mv 1%nat ltac:(lia) ltac:(cbn; lia)) as [q1 q2]. cbn [s1 s2] in q1,q2. unfold p. cbn [pos D1]. split. apply (V _ q1). apply (V _ q2).
   - exists (p 2%nat),(p 3%nat),(p 0%nat),(p 1%nat). split. intros i Hi. revert i Hi. apply q4; reflexivity. split. exact T. destruct (Mv 0%nat ltac:(lia) ltac:(cbn; lia)) as [q1 q2]. cbn [s1 s2] in q1,q2. unfold p. cbn [pos D0]. split. apply (V _ q1). apply (V _ q2).
   - exists (p 0%nat),(p 1%nat),(p 2%nat),(p 3%nat). split. intros i Hi. revert i Hi. apply q4; reflexivity. split. exact T. destruct (Mv 1%nat ltac:(lia) ltac:(cbn; lia)) as [q1 q2]. cbn [s1 s2] in q1,q2. unfold p. cbn [pos D1]. split. apply (V _ q1). apply (V _ q2). }
 destruct St as [t1 [t2 [n1 [n2 [Ep [Nt [N1 N2]]]]]]].
 destruct (Pr t1 t2 n1 n2) as [X [Z0 [DX [R0 [E0 AA]]]]]; auto.
 { rewrite Nt. split. apply Rmult_lt_0_compat; auto. now apply Rmult_lt_0_compat. apply Rle_trans with (l*sn*u0). replace (l*(u0^2*sn)) with (l*sn*u0^2) by ring. apply Rmult_le_compat_l; lra. apply Rle_trans with (l*sn*(r0/(l*sn))). apply Rmult_le_compat_l; lra. right. field. split; lra. }
 { rewrite Nt. eapply Rle_trans; [exact N2|]. right. field. lra. }
 (* premier morceau *)
 set (Bz := fun e => if Nat.eq_dec e tt then 2/3/sqrt (nz e) else 36/1000).
 destruct (piece m1 m2 m3 M1 M2 M3 h l Tc C0 kp (D0 pat) (D1 pat) z h0 l0 T0 EC ET k2 c1 0 a1 a2 u0 (1/20) Bz Z0) as [Z1 [R1 [E1 AB]]]; auto.
 { lra. }
 { intros e He u Hu. assert (up2: 0<u) by lra. assert (uq2: 0<u^2<=1/400) by (split; [now apply pow_lt|nra]). unfold Bz. destruct (Nat.eq_dec e tt) as [Et|Et].
   - assert (nt: 0<sqrt (nz e)) by (rewrite Et; exact sn0). rewrite (nh_t e _ _ _ _ u He Et ltac:(lra)). split. apply Rmult_lt_0_compat; lra. right. field. split; lra.
   - rewrite (nh_m e _ _ _ _ u He Et). set (w1 := dd e*s1 e z). set (w2 := dd e*kp*s2 e z). destruct (Mv e He Et) as [q1 _]. destruct (dde_ pat e He) as [_ d2]. specialize (d2 Et). assert (aw: -(1003/1000)<=w1). { apply Rabs_le_between in q1. assert (K: (dd e-1)*(dd e+1) = 0) by lra. unfold w1. destruct (Rmult_integral _ _ K) as [k|k]. replace (dd e) with 1 by lra. lra. replace (dd e) with (-1) by lra. lra. }
     pose proof (nr_x (u^2*w1+(c1+a1*u^3)) (u^2*w2+(0+a2*u^3))) as nx. pose proof (Rle_abs (u^2*w1+(c1+a1*u^3))) as nx2. set (NN := nr (u^2*w1+(c1+a1*u^3)) (u^2*w2+(0+a2*u^3))) in *. assert (lo: 465/10000<=NN). { assert (0<u^3) by now apply pow_lt. unfold c1,a1 in *. nra. } split. lra. apply (Rmult_le_reg_r NN). lra. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. nra. }
 { intros i Hi. rewrite (E0 i Hi),(Ep i Hi). reflexivity. }
 (* les 190 morceaux *)
 assert (u00: uq 0 = 1/20) by (unfold uq,ju; simpl; lra). assert (u190: uq 190 = 1) by (unfold uq; replace (ju 190) with 200%Z by reflexivity; field).
 destruct (marche m1 m2 m3 M1 M2 M3 h l Tc C0 kp (D0 pat) (D1 pat) z h0 l0 T0 EC ET k2 B HB Z1 R1) with (n := 190%nat) as [Z2 [R2 [E2 AC]]]; [|lia|].
 { intros i Hi. rewrite (E1 i Hi),u00. replace (va sx cx (ju 0)) with 4080620000%Z by reflexivity. replace (va sy cy (ju 0)) with (-78760000)%Z by reflexivity. unfold c1,a1,a2. revert i Hi. apply q4; cbn [pos]; field. }
 exists X,Z2. split; auto. split; auto. split. { intros i Hi. rewrite (E2 i Hi),(Ey i Hi),u190. replace (va sx cx (ju 190)) with 0%Z by reflexivity. replace (va sy cy (ju 190)) with 0%Z by reflexivity. revert i Hi. apply q4; cbn [pos]; field. }
 eapply attl_le. 2: exact (attl_tr m1 m2 m3 h _ _ _ _ _ (attl_tr m1 m2 m3 h _ _ _ _ _ AA AB) AC). rewrite u00,u190.
 assert (Fe: forall e, (e<3)%nat -> (2/3*nz e+Bz e)*(1/20-u0)+(ke kp (D0 pat) (D1 pat) z e a1 a2 (1/20)-ke kp (D0 pat) (D1 pat) z e a1 a2 u0)+(2/3*nz e*(1-1/20)+som 190 (B e)/200+som 190 (Ki kp (D0 pat) (D1 pat) z e))<=G_ e+24*u0^2).
 { intros e He. pose proof (SB e He) as sb. unfold G_,Bz. destruct (Nat.eq_dec e tt) as [Et|Et].
   - assert (nt: 0<sqrt (nz e)) by (rewrite Et; exact sn0). destruct (dde_ pat e He) as [z1 _]. unfold ke. rewrite (z1 Et). assert (nn: 0<=nz e) by (unfold Piece35.nz; pose proof (pow2_ge_0 (s1 e z)); pose proof (pow2_ge_0 (s2 e z)); lra). assert (0<2/3/sqrt (nz e)) by (apply Rdiv_lt_0_compat; lra). set (g := 2/3/sqrt (nz e)) in *. nra.
   - destruct (Hm e He Et) as [n1' n2']. destruct (dde_ pat e He) as [_ d2]. specialize (d2 Et). destruct (Mv e He Et) as [q1 q2]. set (d := dd e) in *. set (w1 := d*s1 e z) in *. set (w2 := d*kp*s2 e z) in *.
     assert (KE: forall u, ke kp (D0 pat) (D1 pat) z e a1 a2 u = (16*w1-7876/1000*w2)*u^2+(16*16+7876/1000*(7876/1000))/2*u^3). { intro u. unfold ke. fold d. unfold a1,a2,w1,w2. replace (d^2) with 1 by (rewrite <- d2; ring). field. } rewrite !KE.
     assert (nw_: w1^2+w2^2 = nz e). { unfold w1,w2,Piece35.nz. replace ((d*s1 e z)^2+(d*kp*s2 e z)^2) with (d*d*(s1 e z^2+kp*kp*s2 e z^2)) by ring. rewrite d2,k2. ring. } assert (b1_: -(1003/1000)<=w1<=1003/1000) by nra. assert (b2_: -(1003/1000)<=w2<=1003/1000) by nra. assert (nn: 0<=nz e) by nra. assert (nu: 0<=2/3*nz e*u0) by (apply Rmult_le_pos; [lra|lra]). assert (x1: -(1003/1000)*u0^2<=w1*u0^2<=1003/1000*u0^2) by (split; apply Rmult_le_compat_r; lra). assert (x2: -(1003/1000)*u0^2<=w2*u0^2<=1003/1000*u0^2) by (split; apply Rmult_le_compat_r; lra). lra. }
 replace (ep/2+(C0*S3 (fun e => (2/3*nz e+Bz e)*(1/20-u0)+(ke kp (D0 pat) (D1 pat) z e a1 a2 (1/20)-ke kp (D0 pat) (D1 pat) z e a1 a2 u0))+h*Tc*((1/20)^3-u0^3))+(C0*S3 (fun e => 2/3*nz e*(1-1/20)+som 190 (B e)/200+som 190 (Ki kp (D0 pat) (D1 pat) z e))+h*Tc*(1^3-(1/20)^3)+0)) with (ep/2+C0*S3 (fun e => (2/3*nz e+Bz e)*(1/20-u0)+(ke kp (D0 pat) (D1 pat) z e a1 a2 (1/20)-ke kp (D0 pat) (D1 pat) z e a1 a2 u0)+(2/3*nz e*(1-1/20)+som 190 (B e)/200+som 190 (Ki kp (D0 pat) (D1 pat) z e)))+h*Tc*(1-u0^3)) by (unfold Piece35.S3; ring).
 assert (P1: C0*S3 (fun e => (2/3*nz e+Bz e)*(1/20-u0)+(ke kp (D0 pat) (D1 pat) z e a1 a2 (1/20)-ke kp (D0 pat) (D1 pat) z e a1 a2 u0)+(2/3*nz e*(1-1/20)+som 190 (B e)/200+som 190 (Ki kp (D0 pat) (D1 pat) z e)))<=C0*S3 (fun e => G_ e+24*u0^2)) by (apply Rmult_le_compat_l; [lra|apply S3_le; auto]).
 assert (P2: C0*S3 (fun e => G_ e+24*u0^2) = C0*S3 G_+C0*(24*(mu 0+mu 1+mu 2))*u0^2) by (unfold Piece35.S3; ring). assert (P3: C0*(24*(mu 0+mu 1+mu 2))*u0^2<=ep/2). { apply Rle_trans with (gg*u0). apply Rmult_le_compat; try lra. assert (0<C0*(24*(mu 0+mu 1+mu 2))) by (apply Rmult_lt_0_compat; lra). lra. unfold gg. lra. apply Rle_trans with (gg*(ep/2/gg)). apply Rmult_le_compat_l; lra. right. field. lra. }
 assert (P4: h*Tc*(1-u0^3)<=h*Tc). { assert (0<=h*Tc) by (apply Rmult_le_pos; lra). assert (h*Tc*u0^3>=0) by (apply Rle_ge,Rmult_le_pos; lra). lra. }
 rewrite P2 in P1. lra. Qed.
End P.
End C.
