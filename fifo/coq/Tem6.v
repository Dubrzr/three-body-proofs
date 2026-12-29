(* Le mot 3, 2, 1, 2, 3 est vraiment ecrit : des comptes successifs de zeros a l'ordre des alignements, puis au mouvement de Newton. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog Champ Flot Red Zeros Poly Pas Compte Bloc1 Bloc2 Bloc3 Bloc4 Bloc5 Bloc6 Bloc7 Evt Depart Case Cas2 Pave Lien1 Lien6 Mot Bati2 Trois. Require Ham. Import ListNotations. Open Scope R_scope.
Definition egal (a b c:nat) : nat->nat->nat->bool := fun x y z => Nat.eqb x a && Nat.eqb y b && Nat.eqb z c.
Lemma egal_ok a b c x y z : egal a b c x y z = true -> x = a /\ y = b /\ z = c.
Proof. unfold egal. intro H. apply andb_prop in H. destruct H as [H H3]. apply andb_prop in H. destruct H as [H1 H2]. apply Nat.eqb_eq in H1,H2,H3. auto. Qed.
Lemma transf_eq x f A B g A' B' : depuis x f A B -> depuis x g A' B' -> forall t, 0<=t<B -> t<B' -> eq9 (f t) (g t).
Proof. intros [a [b [S E]]] [a' [b' [S' E']]] t Ht Ht' i Hi. assert (m1: Rmax A A'<0) by (apply Rmax_lub_lt; lra). assert (m2: t<Rmin B B') by (apply Rmin_glb_lt; lra).
 apply (uniB f g (Rmax A A') (Rmin B B') 0); auto; try lra. apply (solB_inc f A B); auto. apply Rmax_l. apply Rmin_l. apply (solB_inc g A' B'); auto. apply Rmax_r. apply Rmin_r. intros j Hj. rewrite E,E' by auto. reflexivity. Qed.
Lemma transf x f A B g A' B' T N : depuis x f A B -> depuis x g A' B' -> T<B -> T<B' -> cnt f T nn0 N -> cnt g T nn0 N.
Proof. intros D D' H H' C q Hq. destruct (C q Hq) as [k [Z E]]. exists k. split; auto. eapply zer_ext; [|exact Z]. intros t Ht. cbv beta. apply (transf_eq x f A B g A' B' D D'); try lra. cas q 3%nat; lia. Qed.
Lemma avant_ x f A B g A' B' T T' N N' q : depuis x f A B -> depuis x g A' B' -> 0<=T'<B' -> T<B -> cnt f T nn0 N -> cnt g T' nn0 N' -> (q<3)%nat -> (N q<N' q)%nat -> T<T'.
Proof. intros D D' H0 HB C C' Hq L. destruct (Rlt_le_dec T T') as [|K]; auto. exfalso. pose proof (transf x g A' B' f A B T' N' D' D ltac:(lra) ltac:(lra) C') as C2. destruct (C q Hq) as [k [Z E]]. destruct (C2 q Hq) as [k' [Z' E']]. destruct (zer_debut _ 0 T' T k ltac:(lra) K Z) as [k'' [Z'' L'']]. pose proof (zer_u _ _ _ _ _ Z' Z''). unfold nn0 in *. lia. Qed.
Lemma zer0_ g a b : zer g a b 0 -> forall t, a<t<=b -> g t<>0.
Proof. intros [l [L [_ H]]] t Ht Z. destruct l; [|discriminate]. exact (proj2 (H t) (conj Ht Z)). Qed.
Lemma tous_ g a b k l : zer g a b k -> NoDup l -> length l = k -> (forall u, In u l -> a<u<=b /\ g u = 0) -> forall t, a<t<=b -> g t = 0 -> In t l.
Proof. intros [z [Lz [Nz H]]] Nl Ll K t Ht Gt. assert (I: incl z l). { apply NoDup_length_incl; auto. lia. intros u Hu. apply H. now apply K. } apply I. apply H. auto. Qed.
Lemma hors (l l':list R) : NoDup l -> (length l'<length l)%nat -> exists w, In w l /\ ~In w l'.
Proof. intros N L. apply NNPP. intro H. apply (Nat.lt_irrefl (length l)). apply Nat.le_lt_trans with (length l'); auto. apply NoDup_incl_length; auto. intros w Hw. apply NNPP. intro K. apply H. now exists w. Qed.
Lemma cn f T N q k : cnt f T nn0 N -> (q<3)%nat -> N q = k -> zer (fun t => f t (2*q)%nat) 0 T k.
Proof. intros C Hq E. destruct (C q Hq) as [k' [Z E']]. unfold nn0 in E'. replace k with k' by lia. exact Z. Qed.
Lemma neuf g S S' k : 0<=S<S' -> zer g 0 S k -> zer g 0 S' (k+1) -> exists z, S<z<=S' /\ g z = 0.
Proof. intros HS [l [L [Nl H]]] [l' [L' [Nl' H']]]. destruct (hors l' l Nl') as [w [Iw Ow]]. lia. apply H' in Iw. destruct Iw as [W1 W2]. exists w. split; auto. destruct (Rle_lt_dec w S) as [G|G]; [|lra]. elim Ow. apply H. split; auto. lra. Qed.
Theorem rang6 x : Ev (egal 0 0 1) x nn0 -> Ev (egal 0 1 1) x nn0 -> Ev (egal 1 1 1) x nn0 -> Ev (egal 1 2 1) x nn0 -> Ev (egal 1 2 2) x nn0 ->
 exists f A B T c1 b1 a1 b2 c2, depuis x f A B /\ T<B /\ (0<c1 /\ c1<b1 /\ b1<a1 /\ a1<b2 /\ b2<c2 /\ c2<=T) /\ (f c1 4%nat = 0 /\ f b1 2%nat = 0 /\ f a1 0%nat = 0 /\ f b2 2%nat = 0 /\ f c2 4%nat = 0) /\
 forall t, 0<t<=T -> (f t 0%nat = 0 -> t = a1) /\ (f t 2%nat = 0 -> t = b1 \/ t = b2) /\ (f t 4%nat = 0 -> t = c1 \/ t = c2).
Proof. intros [f1 [A1 [B1 [T1 [N1 [D1 [H1 [C1 R1]]]]]]]] [f2 [A2 [B2 [T2 [N2 [D2 [H2 [C2 R2]]]]]]]] [f3 [A3 [B3 [T3 [N3 [D3 [H3 [C3 R3]]]]]]]] [f4 [A4 [B4 [T4 [N4 [D4 [H4 [C4 R4]]]]]]]] [f [A [B [T [N [D [HT [C R]]]]]]]].
 apply egal_ok in R1,R2,R3,R4,R. destruct R1 as [p1 [q1 r1]]. destruct R2 as [p2 [q2 r2]]. destruct R3 as [p3 [q3 r3]]. destruct R4 as [p4 [q4 r4]]. destruct R as [p5 [q5 r5]].
 assert (T1T: T1<T) by (apply (avant_ x f1 A1 B1 f A B T1 T N1 N 0); auto; try lra; lia). assert (T2T: T2<T) by (apply (avant_ x f2 A2 B2 f A B T2 T N2 N 0); auto; try lra; lia). assert (T3T: T3<T) by (apply (avant_ x f3 A3 B3 f A B T3 T N3 N 1); auto; try lra; lia). assert (T4T: T4<T) by (apply (avant_ x f4 A4 B4 f A B T4 T N4 N 2); auto; try lra; lia).
 assert (T12: T1<T2) by (apply (avant_ x f1 A1 B1 f2 A2 B2 T1 T2 N1 N2 1); auto; try lra; lia). assert (T23: T2<T3) by (apply (avant_ x f2 A2 B2 f3 A3 B3 T2 T3 N2 N3 0); auto; try lra; lia). assert (T34: T3<T4) by (apply (avant_ x f3 A3 B3 f4 A4 B4 T3 T4 N3 N4 1); auto; try lra; lia).
 apply (transf x f1 A1 B1 f A B) in C1; auto; try lra. apply (transf x f2 A2 B2 f A B) in C2; auto; try lra. apply (transf x f3 A3 B3 f A B) in C3; auto; try lra. apply (transf x f4 A4 B4 f A B) in C4; auto; try lra. clear D1 D2 D3 D4.
 pose proof (cn f T1 N1 1 0 C1 ltac:(lia) q1) as Z11. pose proof (cn f T1 N1 2 1 C1 ltac:(lia) r1) as Z12.
 pose proof (cn f T2 N2 0 0 C2 ltac:(lia) p2) as Z20. pose proof (cn f T2 N2 1 1 C2 ltac:(lia) q2) as Z21.
 pose proof (cn f T3 N3 0 1 C3 ltac:(lia) p3) as Z30. pose proof (cn f T3 N3 1 1 C3 ltac:(lia) q3) as Z31.
 pose proof (cn f T4 N4 1 2 C4 ltac:(lia) q4) as Z41. pose proof (cn f T4 N4 2 1 C4 ltac:(lia) r4) as Z42.
 pose proof (cn f T N 0 1 C ltac:(lia) p5) as Z50. pose proof (cn f T N 1 2 C ltac:(lia) q5) as Z51. pose proof (cn f T N 2 2 C ltac:(lia) r5) as Z52. cbn [Nat.mul Nat.add] in *. clear C C1 C2 C3 C4.
 assert (Y1: exists z, 0<z<=T1 /\ f z 4%nat = 0). { destruct Z12 as [l [L [Nl H]]]. destruct l as [|p [|]]; try discriminate. exists p. exact (proj1 (H p) (or_introl eq_refl)). } destruct Y1 as [c1 [Hc1 Gc1]].
 destruct (neuf _ T1 T2 0 ltac:(lra) Z11 Z21) as [b1 [Hb1 Gb1]]. destruct (neuf _ T2 T3 0 ltac:(lra) Z20 Z30) as [a1 [Ha1 Ga1]]. destruct (neuf _ T3 T4 1 ltac:(lra) Z31 Z41) as [b2 [Hb2 Gb2]]. destruct (neuf _ T4 T 1 ltac:(lra) Z42 Z52) as [c2 [Hc2 Gc2]].
 exists f,A,B,T,c1,b1,a1,b2,c2. split; [exact D|]. split; [lra|]. split; [lra|]. split; [auto|]. intros t Ht. split; [|split]; intro Zt.
 - assert (I: In t [a1]). { apply (tous_ _ 0 T 1 [a1] Z50); auto. repeat constructor; cbn [In]; tauto. intros u [<-|[]]; split; auto; lra. } destruct I as [<-|[]]. reflexivity.
 - assert (I: In t [b1;b2]). { apply (tous_ _ 0 T 2 [b1;b2] Z51); auto. repeat constructor; cbn [In]; intuition lra. intros u [<-|[<-|[]]]; split; auto; lra. } destruct I as [<-|[<-|[]]]; auto.
 - assert (I: In t [c1;c2]). { apply (tous_ _ 0 T 2 [c1;c2] Z52); auto. repeat constructor; cbn [In]; intuition lra. intros u [<-|[<-|[]]]; split; auto; lra. } destruct I as [<-|[<-|[]]]; auto. Qed.
Definition mot32123 := exists (m:mouvement) A B t1 t2 t3 t4 t5, A<0 /\ newton m A B /\ arret m 0 /\ ~aligne m 0 /\ (0<t1 /\ t1<t2 /\ t2<t3 /\ t3<t4 /\ t4<t5 /\ t5<B) /\ (forall t, 0<t<=t5 -> aligne m t -> t = t1 \/ t = t2 \/ t = t3 \/ t = t4 \/ t = t5) /\ milieu m 3 t1 /\ milieu m 2 t2 /\ milieu m 1 t3 /\ milieu m 2 t4 /\ milieu m 3 t5.
Theorem temoin6 x : x 0%nat<>0 -> x 2%nat<>0 -> x 4%nat<>0 -> x 1%nat = 0 -> x 3%nat = 0 -> x 5%nat = 0 -> x 6%nat = 1 -> x 7%nat = 1 -> Kx x = 0 ->
 Ev (egal 0 0 1) x nn0 -> Ev (egal 0 1 1) x nn0 -> Ev (egal 1 1 1) x nn0 -> Ev (egal 1 2 1) x nn0 -> Ev (egal 1 2 2) x nn0 -> mot32123.
Proof. intros n0 n2 n4 e1 e3 e5 e6 e7 eK E1 E2 E3 E4 E5. destruct (rang6 x E1 E2 E3 E4 E5) as [f [A [B [T [c1 [b1 [a1 [b2 [c2 [D [TB [[h1 [h2 [h3 [h4 [h5 h6]]]]] [[F1 [F2 [G2 [F3 G1]]]] Tz]]]]]]]]]]]]]. destruct D as [A0 [B0 [S E]]].
 assert (HP: forall t, 0<=t<=T -> Pk (f t)).
 { intros t Ht. destruct (Req_dec t 0) as [->|nz]. { unfold Pk,R1,R2,R3. rewrite !E by lia. assert (Q: forall a, a<>0 -> 0<a*a) by (intros a Ha; destruct (Rdichotomy _ _ Ha); nra). pose proof (Q _ n0). pose proof (Q _ n2). pose proof (Q _ n4). repeat split; lra. }
   destruct (Tz t ltac:(lra)) as [K1 [K2 K3]]. assert (Q: forall a b, (a = 0 -> b = 0 -> False) -> a*a+b*b<>0). { intros a b H Z. assert (a*a = 0 /\ b*b = 0) as [Za Zb] by (pose proof (Rle_0_sqr a); pose proof (Rle_0_sqr b); unfold Rsqr in *; lra). apply H; [apply Rmult_integral in Za|apply Rmult_integral in Zb]; tauto. }
   unfold Pk,R1,R2,R3. repeat split; apply Q; intros Ha Hb.
   - destruct (K2 Ha) as [K|K]; destruct (K3 Hb) as [K'|K']; lra. - specialize (K1 Ha). destruct (K3 Hb) as [K|K]; lra. - specialize (K1 Ha). destruct (K2 Hb) as [K|K]; lra. }
 destruct (bati f A B T S A0 ltac:(lra) TB) as [m [A' [B' [h [NW [HA [Ar [NA [H0 [HB [Mo [Su [Le Al]]]]]]]]]]]]]; auto; try (rewrite E by lia; assumption).
 { rewrite (Kx_ext _ _ E). exact eK. }
 assert (P0: 0<h c1). { rewrite <- H0. apply Mo; lra. } pose proof (Mo c1 b1 ltac:(lra) ltac:(lra)) as P1. pose proof (Mo b1 a1 ltac:(lra) ltac:(lra)) as P2. pose proof (Mo a1 b2 ltac:(lra) ltac:(lra)) as P3. pose proof (Mo b2 c2 ltac:(lra) ltac:(lra)) as P4.
 assert (P5: h c2<=h T). { destruct (Req_dec c2 T) as [->|]. lra. apply Rlt_le. apply Mo; lra. }
 exists m,A',B',(h c1),(h b1),(h a1),(h b2),(h c2). split; [exact HA|]. split; [exact NW|]. split; [exact Ar|]. split; [exact NA|]. split; [lra|]. split.
 { intros t Ht Ht2. destruct (Su t ltac:(lra)) as [s [Hs Es]]. subst t. destruct (Al s ltac:(lra) Ht2) as [q [Hq Z]]. destruct (Tz s Hs) as [K1 [K2 K3]]. cas q 3%nat; try lia; cbn [Nat.mul Nat.add] in Z. - rewrite (K1 Z). auto. - destruct (K2 Z) as [-> | ->]; auto. - destruct (K3 Z) as [-> | ->]; auto. }
 split; [apply (Le c1 2%nat); [lra|lia|exact F1]|]. split; [apply (Le b1 1%nat); [lra|lia|exact F2]|]. split; [apply (Le a1 0%nat); [lra|lia|exact G2]|]. split; [apply (Le b2 1%nat); [lra|lia|exact F3]|apply (Le c2 2%nat); [lra|lia|exact G1]]. Qed.
Lemma R0le1 : Rabs 0<=1. Proof. rewrite Rabs_R0. lra. Qed.
Theorem temoin6_si tv tw h a1 a2 a3 a4 a5 : Z.ltb 0 (zz tv) = true -> Z.ltb 0 (zz tw) = true -> cel2 (egal 0 0 1) tv h tw h a1 = true -> cel2 (egal 0 1 1) tv h tw h a2 = true -> cel2 (egal 1 1 1) tv h tw h a3 = true -> cel2 (egal 1 2 1) tv h tw h a4 = true -> cel2 (egal 1 2 2) tv h tw h a5 = true -> mot32123.
Proof. intros Hv Hw E1 E2 E3 E4 E5. pose proof u1p as U. apply Z.ltb_lt in Hv,Hw. apply IZR_lt in Hv,Hw. set (V := iz tv/u1). set (T := iz tw/u1). assert (V0: 0<V) by (now apply Rdiv_lt_0_compat). assert (T0: 0<T) by (now apply Rdiv_lt_0_compat).
 assert (G: forall dec a, cel2 dec tv h tw h a = true -> Ev dec (Red V T (x0 V T)) nn0). { intros dec a E. pose proof (cel2_ok dec tv h tw h a (fun _ => 0) (fun _ => R0le1) E) as K. cbv zeta beta in K. replace ((iz tv+iz h*0)/u1) with V in K by (unfold V; f_equal; ring). replace ((iz tw+iz h*0)/u1) with T in K by (unfold T; f_equal; ring). now apply K. }
 apply (temoin6 (Red V T (x0 V T))); try (cbn [Red x0]; try reflexivity; try ring; nra). exact (proj2 (proj2 (proj2 (Cond_x0 V T V0)))). exact (G _ _ E1). exact (G _ _ E2). exact (G _ _ E3). exact (G _ _ E4). exact (G _ _ E5). Qed.
