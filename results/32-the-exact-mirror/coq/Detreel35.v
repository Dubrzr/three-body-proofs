(* Le detour universel, en nombres reels, tire du calcul entier de Detour35.v. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Detour35. Open Scope R_scope.
Lemma fl_le p q : (0<q)%Z -> IZR (p/q)<=IZR p/IZR q.
Proof. intro H. assert (q0: 0<IZR q) by now apply IZR_lt. apply (Rmult_le_reg_r (IZR q)); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. rewrite <- mult_IZR. apply IZR_le. rewrite Z.mul_comm. now apply Z.mul_div_le. Qed.
Lemma ce_ge p q : (0<q)%Z -> IZR p/IZR q<=IZR (cei p q).
Proof. intro H. unfold cei. rewrite opp_IZR. pose proof (fl_le (-p) q H) as f. rewrite opp_IZR in f. unfold Rdiv in *. rewrite Ropp_mult_distr_l_reverse in f. lra. Qed.
Lemma min_i a b : IZR (Z.min a b)<=IZR a /\ IZR (Z.min a b)<=IZR b. Proof. split; apply IZR_le; [apply Z.le_min_l|apply Z.le_min_r]. Qed.
Lemma max_i a b : IZR a<=IZR (Z.max a b) /\ IZR b<=IZR (Z.max a b). Proof. split; apply IZR_le; [apply Z.le_max_l|apply Z.le_max_r]. Qed.
(* une fonction affine est entre ses valeurs aux deux bouts *)
Lemma lin_b s a b x lo hi : a<=x<=b -> lo<=s*a -> lo<=s*b -> s*a<=hi -> s*b<=hi -> lo<=s*x<=hi.
Proof. intros H A B C E. destruct (Rle_dec 0 s) as [L|L]. assert (s*a<=s*x) by (apply Rmult_le_compat_l; lra). assert (s*x<=s*b) by (apply Rmult_le_compat_l; lra). lra. assert (-s*a<=-s*x) by (apply Rmult_le_compat_l; lra). assert (-s*x<=-s*b) by (apply Rmult_le_compat_l; lra). lra. Qed.
Lemma bl s c j u : (0<j)%Z -> IZR j/200<=u<=IZR (j+1)/200 -> IZR (blo s c j)<=IZR Dz*(IZR s/10000*u+IZR c/100000000*/u^2)<=IZR (bhi s c j).
Proof. intros j0 Hu. assert (j1: 1<=IZR j) by (apply (IZR_le 1); lia). assert (j2: IZR (j+1) = IZR j+1) by (rewrite plus_IZR; reflexivity). rewrite j2 in Hu. assert (u0: 0<u) by lra. unfold blo,bhi,Dz. rewrite !plus_IZR.
 assert (P1: IZR (Z.min (s*j) (s*(j+1))*1048576/2000000)<=1048576*(IZR s/10000*u)<=IZR (cei (Z.max (s*j) (s*(j+1))*1048576) 2000000)).
 { assert (Q: IZR (Z.min (s*j) (s*(j+1)))<=IZR s*(200*u)<=IZR (Z.max (s*j) (s*(j+1)))). { destruct (min_i (s*j) (s*(j+1))) as [a b]. destruct (max_i (s*j) (s*(j+1))) as [c' d]. rewrite !mult_IZR,j2 in *. apply (lin_b (IZR s) (IZR j) (IZR j+1) (200*u)); lra. }
   pose proof (fl_le (Z.min (s*j) (s*(j+1))*1048576) 2000000 ltac:(lia)) as f. pose proof (ce_ge (Z.max (s*j) (s*(j+1))*1048576) 2000000 ltac:(lia)) as g. rewrite mult_IZR in f,g. split. eapply Rle_trans; [exact f|]. lra. eapply Rle_trans; [|exact g]. lra. }
 assert (P2: IZR (Z.min (c*4*1048576/(10000*(j*j))) (c*4*1048576/(10000*((j+1)*(j+1)))))<=1048576*(IZR c/100000000*/u^2)<=IZR (Z.max (cei (c*4*1048576) (10000*(j*j))) (cei (c*4*1048576) (10000*((j+1)*(j+1)))))).
 { set (A := IZR j) in *. assert (Ha: /(A+1)^2<=/(200*u)^2<=/A^2). { split; apply Rinv_le_contravar; try (apply pow_lt; lra); apply pow_incr; lra. }
   destruct (min_i (c*4*1048576/(10000*(j*j))) (c*4*1048576/(10000*((j+1)*(j+1))))) as [a b]. destruct (max_i (cei (c*4*1048576) (10000*(j*j))) (cei (c*4*1048576) (10000*((j+1)*(j+1))))) as [c' d]. pose proof (fl_le (c*4*1048576) (10000*(j*j)) ltac:(nia)) as f1. pose proof (fl_le (c*4*1048576) (10000*((j+1)*(j+1))) ltac:(nia)) as f2. pose proof (ce_ge (c*4*1048576) (10000*(j*j)) ltac:(nia)) as g1. pose proof (ce_ge (c*4*1048576) (10000*((j+1)*(j+1))) ltac:(nia)) as g2.
   assert (E1: IZR (c*4*1048576)/IZR (10000*(j*j)) = (4194304/10000)*IZR c*/A^2) by (rewrite !mult_IZR; fold A; field; lra). assert (E2: IZR (c*4*1048576)/IZR (10000*((j+1)*(j+1))) = (4194304/10000)*IZR c*/(A+1)^2) by (rewrite !mult_IZR,j2; fold A; field; lra). rewrite E1 in f1,g1. rewrite E2 in f2,g2.
   replace (1048576*(IZR c/100000000*/u^2)) with ((4194304/10000)*IZR c*/(200*u)^2) by (field; lra). apply (lin_b ((4194304/10000)*IZR c) (/(A+1)^2) (/A^2) (/(200*u)^2)); lra. }
 split; lra. Qed.
Lemma mini_ok xl xh X : IZR xl<=X<=IZR xh -> 0<=IZR (mini_ xl xh) /\ IZR (mini_ xl xh)*IZR (mini_ xl xh)<=X*X.
Proof. intro H. unfold mini_. destruct (Z.ltb_spec 0 xl) as [L|L]. - apply IZR_lt in L. split. lra. apply Rmult_le_compat; lra. - destruct (Z.ltb_spec xh 0) as [K|K]. + apply IZR_lt in K. rewrite opp_IZR. split. lra. replace (X*X) with (-X*-X) by ring. apply Rmult_le_compat; lra. + split. lra. rewrite Rmult_0_l. nra. Qed.
Lemma mn2_ok a X : IZR a<=X<=IZR (a+1) -> IZR (mn2 a)<=X*X<=IZR (mx2 a).
Proof. intro H. rewrite plus_IZR in H. split. - unfold mn2. destruct (Z.leb_spec 0 a) as [L|L]. apply IZR_le in L. rewrite mult_IZR. apply Rmult_le_compat; lra. destruct (Z.leb_spec (a+1) 0) as [K|K]. apply IZR_le in K. rewrite plus_IZR in K. rewrite mult_IZR,plus_IZR. replace (X*X) with (-X*-X) by ring. replace ((IZR a+1)*(IZR a+1)) with (-(IZR a+1)*-(IZR a+1)) by ring. apply Rmult_le_compat; lra. nra.
 - unfold mx2. destruct (max_i (a*a) ((a+1)*(a+1))) as [c d]. rewrite !mult_IZR,plus_IZR in *. destruct (Rle_dec 0 X). apply Rle_trans with ((IZR a+1)*(IZR a+1)); auto. apply Rmult_le_compat; lra. apply Rle_trans with (IZR a*IZR a); auto. replace (X*X) with (-X*-X) by ring. replace (IZR a*IZR a) with (-IZR a*-IZR a) by ring. apply Rmult_le_compat; lra. Qed.
Lemma lsom_som (f:nat->Z*Z*Z*Z) i k : forall n a acc, IZR (lsom (List.map f (seq a n)) i k acc) = IZR acc+som n (fun q => IZR (terme i k (f (a+q)%nat))).
Proof. induction n as [|n IH]; intros a acc. cbn [seq List.map lsom som]. ring. cbn [seq List.map lsom]. rewrite IH,plus_IZR. rewrite Rplus_assoc. f_equal. clear IH acc. revert a. induction n as [|n IH]; intro a. cbn [som]. rewrite Nat.add_0_r. ring. cbn [som] in *. rewrite <- Rplus_assoc,IH. replace (S a+n)%nat with (a+S n)%nat by lia. ring. Qed.
Lemma lsom_som0 (f:nat->Z*Z*Z*Z) i k n : IZR (lsom (List.map f (seq 0 n)) i k 0) = som n (fun q => IZR (terme i k (f q))).
Proof. rewrite lsom_som. rewrite Rplus_0_l. apply som_ext. intros q _. reflexivity. Qed.
Lemma som_sc n (g:nat->R) : som n (fun q => 2/3*(g q/1048576)) = 2/3/1048576*som n g.
Proof. induction n as [|n IH]; cbn [som]. ring. rewrite IH. field. Qed.
Definition xsi (s:nat->Z) (c:nat->Z) (j:Z) (u:R) := IZR (s (seg_ j))/10000*u+IZR (c (seg_ j))/100000000*/u^2.
Lemma boite_b q u xl xh yl yh : boite q = (xl,xh,yl,yh) -> IZR (ju q)/200<=u<=IZR (ju q+1)/200 -> IZR xl<=1048576*xsi sx cx (ju q) u<=IZR xh /\ IZR yl<=1048576*xsi sy cy (ju q) u<=IZR yh.
Proof. intros E Hu. unfold boite in E. injection E as <- <- <- <-. assert (j0: (0<ju q)%Z) by (unfold ju; lia). split; [exact (bl (sx (seg_ (ju q))) (cx (seg_ (ju q))) (ju q) u j0 Hu)|exact (bl (sy (seg_ (ju q))) (cy (seg_ (ju q))) (ju q) u j0 Hu)]. Qed.
Lemma terme_ok i k xl xh yl yh z1 z2 e1 e2 : IZR i<=128*z1<=IZR i+1 -> IZR k<=128*z2<=IZR k+1 -> posi i k (xl,xh,yl,yh) = true -> IZR xl<=1048576*e1<=IZR xh -> IZR yl<=1048576*e2<=IZR yh ->
 0<nr (z1+e1) (z2+e2) /\ 2/3*/nr (z1+e1) (z2+e2)<=2/3*(IZR (terme i k (xl,xh,yl,yh))/1048576).
Proof. intros Hi Hk p Hx1 Hy1. unfold posi,terme in *. apply Z.ltb_lt in p. set (X := z1+e1). set (Y := z2+e2). set (xm := mini_ (i*8192+xl) ((i+1)*8192+xh)) in *. set (ym := mini_ (k*8192+yl) ((k+1)*8192+yh)) in *. set (n := Z.sqrt (xm*xm+ym*ym)) in *.
 assert (Hx: 0<=IZR xm /\ IZR xm*IZR xm<=(1048576*X)*(1048576*X)). { apply mini_ok. rewrite !plus_IZR,!mult_IZR,!plus_IZR. unfold X. lra. } assert (Hy: 0<=IZR ym /\ IZR ym*IZR ym<=(1048576*Y)*(1048576*Y)). { apply mini_ok. rewrite !plus_IZR,!mult_IZR,!plus_IZR. unfold Y. lra. }
 destruct Hx as [x0 x3]. destruct Hy as [y0 y3]. apply le_IZR in x0. apply le_IZR in y0. pose proof (Z.sqrt_spec (xm*xm+ym*ym) ltac:(nia)) as [sq _]. fold n in sq. apply IZR_le in sq. rewrite plus_IZR,!mult_IZR in sq. assert (n0: 0<IZR n) by now apply IZR_lt. pose proof (nr2 X Y) as r2. pose proof (nr0 X Y) as r0.
 assert (Nn: IZR n<=1048576*nr X Y). { apply Rsqr_incr_0; try lra. unfold Rsqr. replace (1048576*nr X Y*(1048576*nr X Y)) with (1048576*1048576*(nr X Y*nr X Y)) by ring. rewrite r2. nra. } split. nra.
 assert (tq: 1048576*1048576/IZR n<=IZR (Dz*Dz/n+1)). { pose proof (Z.mul_succ_div_gt (Dz*Dz) n p) as g. apply IZR_lt in g. rewrite !mult_IZR,succ_IZR in g. unfold Dz in *. rewrite plus_IZR. apply (Rmult_le_reg_r (IZR n)); auto. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. lra. }
 apply Rmult_le_compat_l. lra. apply Rle_trans with (1048576/IZR n). 2:{ replace (1048576/IZR n) with (1048576*1048576/IZR n/1048576) by (field; lra). apply Rmult_le_compat_r. lra. exact tq. } assert (nr X Y>0) by nra. apply (Rmult_le_reg_r (nr X Y*IZR n)). now apply Rmult_lt_0_compat. replace (/nr X Y*(nr X Y*IZR n)) with (IZR n) by (field; lra). replace (1048576/IZR n*(nr X Y*IZR n)) with (1048576*nr X Y) by (field; lra). exact Nn. Qed.
Lemma dans q : (q<190)%nat -> In (boite q) boites. Proof. intro H. unfold boites. apply in_map. apply in_seq. lia. Qed.
Lemma somme i k : IZR (lsom boites i k 0) = som 190 (fun q => IZR (terme i k (boite q))). Proof. exact (lsom_som0 boite i k 190). Qed.
Lemma fin_ (a b c sT z1 z2 m n:R) : sT*(1000000000*128)<=300*1048576*(572541700*128-m-n) -> 120015000*(128*z1)<=m -> 55240000*(128*z2)<=n -> 2/3/1048576*sT/200+(0.120015*z1+0.05524*z2)<=0.5725417. Proof. intros. lra. Qed.
Global Opaque som.
Theorem detour z1 z2 : (997/1000)^2<=z1^2+z2^2<=(1003/1000)^2 -> -(6/1000)<=z1+1732/1000*z2 ->
 exists b:nat->R, (forall q u, (q<190)%nat -> IZR (ju q)/200<=u<=IZR (ju q+1)/200 -> 0<nr (z1+xsi sx cx (ju q) u) (z2+xsi sy cy (ju q) u) /\ 2/3*/nr (z1+xsi sx cx (ju q) u) (z2+xsi sy cy (ju q) u)<=b q) /\ som 190 b/200+(0.120015*z1+0.05524*z2)<=0.5725417.
Proof. intros Hz Hd. assert (Fl: forall x, exists i, IZR i<=x<=IZR (i+1)). { intro x. destruct (archimed x) as [a b]. exists (up x-1)%Z. replace (up x-1+1)%Z with (up x) by lia. rewrite minus_IZR. lra. }
 destruct (Fl (128*z1)) as [i Hi]. destruct (Fl (128*z2)) as [k Hk]. pose proof (mn2_ok _ _ Hi) as Mi. pose proof (mn2_ok _ _ Hk) as Mk. rewrite plus_IZR in Hi,Hk.
 assert (b1: Rabs z1<=1003/1000) by (apply Rabs_le; nra). assert (b2: Rabs z2<=1003/1000) by (apply Rabs_le; nra). apply Rabs_le_between in b1. apply Rabs_le_between in b2.
 assert (Ri: (-130<=i<=129)%Z). { split. apply le_IZR. lra. apply le_IZR. lra. } assert (Rk: (-130<=k<=129)%Z). { split. apply le_IZR. lra. apply le_IZR. lra. }
 assert (Gi: forall a, (-130<=a<=129)%Z -> In a gamme). { intros a Ha. unfold gamme. apply in_map_iff. exists (Z.to_nat (a+131)). split. rewrite Z2Nat.id by lia. lia. apply in_seq. lia. }
 assert (X0: exclu i k = false). { unfold exclu. apply orb_false_iff. split. apply orb_false_iff. split. - apply Z.ltb_ge. apply le_IZR. rewrite !mult_IZR,plus_IZR. nra. - apply Z.ltb_ge. apply le_IZR. rewrite !mult_IZR,plus_IZR. nra. - apply Z.ltb_ge. apply le_IZR. rewrite plus_IZR,!mult_IZR,!plus_IZR. lra. }
 destruct (sort_ i k (Gi i Ri) (Gi k Rk) X0) as [T1 T2]. rewrite forallb_forall in T1. exists (fun q => 2/3*(IZR (terme i k (boite q))/1048576)). split.
 - intros q u Hq Hu. pose proof (T1 _ (dans q Hq)) as p. pose proof (boite_b q u) as B. destruct (boite q) as [[[xl xh] yl] yh]. destruct (B xl xh yl yh eq_refl Hu) as [B1 B2]. now apply terme_ok.
 - apply IZR_le in T2. rewrite !mult_IZR,somme in T2. rewrite !minus_IZR,!mult_IZR in T2. rewrite (som_sc 190 (fun q => IZR (terme i k (boite q)))). destruct (max_i (120015000*i) (120015000*(i+1))) as [m1_ m2_]. destruct (max_i (55240000*k) (55240000*(k+1))) as [m3_ m4_]. rewrite mult_IZR in m1_,m3_. rewrite mult_IZR,plus_IZR in m2_,m4_. eapply (fin_ 0 0 0). exact T2. lra. lra. Qed.
Global Transparent som.
