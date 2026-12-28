(* Un depart temoin : des comptes successifs de zeros a l'ordre des alignements, puis au mouvement de Newton qui ecrit le mot 3, 3, 2, 3, 1. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Red Zeros Bloc1 Bloc2 Bloc3 Bloc4 Bloc5 Bloc6 Bloc7 Evt Depart Case Lien1 Lien6 Mot Bati2 Trois. Require Ham. Import ListNotations. Open Scope R_scope.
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
Theorem rang x : Ev (egal 0 0 2) x nn0 -> Ev (egal 0 1 2) x nn0 -> Ev (egal 0 1 3) x nn0 -> Ev (egal 1 1 3) x nn0 ->
 exists f A B T u1 u2 z2 u3 z1, depuis x f A B /\ T<B /\ (0<u1 /\ u1<u2 /\ u2<z2 /\ z2<u3 /\ u3<z1 /\ z1<=T) /\ (f u1 4%nat = 0 /\ f u2 4%nat = 0 /\ f z2 2%nat = 0 /\ f u3 4%nat = 0 /\ f z1 0%nat = 0) /\
 forall t, 0<t<=T -> (f t 0%nat = 0 -> t = z1) /\ (f t 2%nat = 0 -> t = z2) /\ (f t 4%nat = 0 -> t = u1 \/ t = u2 \/ t = u3).
Proof. intros [f2 [A2 [B2 [T2 [N2 [D2 [H2 [C2 R2]]]]]]]] [f3 [A3 [B3 [T3 [N3 [D3 [H3 [C3 R3]]]]]]]] [f4 [A4 [B4 [T4 [N4 [D4 [H4 [C4 R4]]]]]]]] [f [A [B [T [N [D [HT [C R]]]]]]]].
 apply egal_ok in R2,R3,R4,R. destruct R2 as [a2 [b2 c2]]. destruct R3 as [a3 [b3 c3]]. destruct R4 as [a4 [b4 c4]]. destruct R as [a5 [b5 c5]].
 assert (T2T: T2<T) by (apply (avant_ x f2 A2 B2 f A B T2 T N2 N 0); auto; try lra; lia). assert (T3T: T3<T) by (apply (avant_ x f3 A3 B3 f A B T3 T N3 N 0); auto; try lra; lia). assert (T4T: T4<T) by (apply (avant_ x f4 A4 B4 f A B T4 T N4 N 0); auto; try lra; lia).
 assert (T23: T2<T3) by (apply (avant_ x f2 A2 B2 f3 A3 B3 T2 T3 N2 N3 1); auto; try lra; lia). assert (T34: T3<T4) by (apply (avant_ x f3 A3 B3 f4 A4 B4 T3 T4 N3 N4 2); auto; try lra; lia).
 apply (transf x f2 A2 B2 f A B) in C2; auto; try lra. apply (transf x f3 A3 B3 f A B) in C3; auto; try lra. apply (transf x f4 A4 B4 f A B) in C4; auto; try lra. clear D2 D3 D4.
 pose proof (cn f T2 N2 0 0 C2 ltac:(lia) a2) as Z20. pose proof (cn f T2 N2 1 0 C2 ltac:(lia) b2) as Z21. pose proof (cn f T2 N2 2 2 C2 ltac:(lia) c2) as Z22.
 pose proof (cn f T3 N3 1 1 C3 ltac:(lia) b3) as Z31. pose proof (cn f T3 N3 2 2 C3 ltac:(lia) c3) as Z32.
 pose proof (cn f T4 N4 0 0 C4 ltac:(lia) a4) as Z40. pose proof (cn f T4 N4 2 3 C4 ltac:(lia) c4) as Z42.
 pose proof (cn f T N 0 1 C ltac:(lia) a5) as Z50. pose proof (cn f T N 1 1 C ltac:(lia) b5) as Z51. pose proof (cn f T N 2 3 C ltac:(lia) c5) as Z52. cbn [Nat.mul Nat.add] in *. clear C C2 C3 C4.
 assert (U: exists u1 u2, 0<u1 /\ u1<u2 /\ u2<=T2 /\ f u1 4%nat = 0 /\ f u2 4%nat = 0).
 { destruct Z22 as [l [L [Nl H]]]. destruct l as [|p [|q [|]]]; try discriminate. inversion Nl as [|? ? K1 K2]; subst. assert (p<>q) by (intros ->; apply K1; now left). destruct (proj1 (H p) (or_introl eq_refl)) as [P1 P2]. destruct (proj1 (H q) (or_intror (or_introl eq_refl))) as [Q1 Q2]. destruct (Rtotal_order p q) as [G|[G|G]]; [exists p,q|contradiction|exists q,p]; repeat split; auto; lra. }
 destruct U as [u1 [u2 [U1 [U12 [U2 [F1 F2]]]]]].
 assert (Z2: exists z2, T2<z2<=T3 /\ f z2 2%nat = 0). { destruct Z31 as [l [L [Nl H]]]. destruct l as [|p [|]]; try discriminate. destruct (proj1 (H p) (or_introl eq_refl)) as [P1 P2]. exists p. split; auto. destruct (Rle_lt_dec p T2) as [G|G]; [|lra]. elim (zer0_ _ _ _ Z21 p); auto. lra. } destruct Z2 as [z2 [Hz2 G2]].
 assert (N12: NoDup [u1;u2]) by (repeat constructor; cbn [In]; intuition lra).
 assert (W: exists u3, T3<u3<=T4 /\ f u3 4%nat = 0). { destruct Z42 as [l [L [Nl H]]]. destruct (hors l [u1;u2] Nl) as [w [Iw Ow]]. rewrite L. cbn. lia. apply H in Iw. destruct Iw as [W1 W2]. exists w. split; auto. destruct (Rle_lt_dec w T3) as [G|G]; [|lra]. elim Ow. apply (tous_ _ 0 T3 2 [u1;u2] Z32 N12 eq_refl); auto; try lra. intros u [<-|[<-|[]]]; split; auto; lra. } destruct W as [u3 [Hu3 F3]].
 assert (Z1: exists z1, T4<z1<=T /\ f z1 0%nat = 0). { destruct Z50 as [l [L [Nl H]]]. destruct l as [|p [|]]; try discriminate. destruct (proj1 (H p) (or_introl eq_refl)) as [P1 P2]. exists p. split; auto. destruct (Rle_lt_dec p T4) as [G|G]; [|lra]. elim (zer0_ _ _ _ Z40 p); auto. lra. } destruct Z1 as [z1 [Hz1 G1]].
 exists f,A,B,T,u1,u2,z2,u3,z1. split; [exact D|]. split; [lra|]. split; [lra|]. split; [auto|]. intros t Ht. split; [|split]; intro Zt.
 - assert (I: In t [z1]). { apply (tous_ _ 0 T 1 [z1] Z50); auto. repeat constructor; cbn [In]; tauto. intros u [<-|[]]; split; auto; lra. } destruct I as [<-|[]]. reflexivity.
 - assert (I: In t [z2]). { apply (tous_ _ 0 T 1 [z2] Z51); auto. repeat constructor; cbn [In]; tauto. intros u [<-|[]]; split; auto; lra. } destruct I as [<-|[]]. reflexivity.
 - assert (I: In t [u1;u2;u3]). { apply (tous_ _ 0 T 3 [u1;u2;u3] Z52); auto. repeat constructor; cbn [In]; intuition lra. intros u [<-|[<-|[<-|[]]]]; split; auto; lra. } destruct I as [<-|[<-|[<-|[]]]]; auto. Qed.
Theorem temoin x : x 0%nat<>0 -> x 2%nat<>0 -> x 4%nat<>0 -> x 1%nat = 0 -> x 3%nat = 0 -> x 5%nat = 0 -> x 6%nat = 1 -> x 7%nat = 1 -> Kx x = 0 ->
 Ev (egal 0 0 2) x nn0 -> Ev (egal 0 1 2) x nn0 -> Ev (egal 0 1 3) x nn0 -> Ev (egal 1 1 3) x nn0 ->
 exists (m:mouvement) A B t1 t2 t3 t4 t5, A<0 /\ newton m A B /\ arret m 0 /\ ~aligne m 0 /\ (0<t1 /\ t1<t2 /\ t2<t3 /\ t3<t4 /\ t4<t5 /\ t5<B) /\ (forall t, 0<t<=t5 -> aligne m t -> t = t1 \/ t = t2 \/ t = t3 \/ t = t4 \/ t = t5) /\ milieu m 3 t1 /\ milieu m 3 t2 /\ milieu m 2 t3 /\ milieu m 3 t4 /\ milieu m 1 t5.
Proof. intros n0 n2 n4 b1 b3 b5 e6 e7 eK E1 E2 E3 E4. destruct (rang x E1 E2 E3 E4) as [f [A [B [T [u1 [u2 [z2 [u3 [z1 [D [TB [[h1 [h2 [h3 [h4 [h5 h6]]]]] [[F1 [F2 [G2 [F3 G1]]]] Tz]]]]]]]]]]]]]. destruct D as [A0 [B0 [S E]]].
 assert (HP: forall t, 0<=t<=T -> Pk (f t)).
 { intros t Ht. destruct (Req_dec t 0) as [->|nz]. { unfold Pk,R1,R2,R3. rewrite !E by lia. assert (Q: forall a, a<>0 -> 0<a*a) by (intros a Ha; destruct (Rdichotomy _ _ Ha); nra). pose proof (Q _ n0). pose proof (Q _ n2). pose proof (Q _ n4). repeat split; lra. }
   destruct (Tz t ltac:(lra)) as [K1 [K2 K3]]. assert (Q: forall a b, (a = 0 -> b = 0 -> False) -> a*a+b*b<>0). { intros a b H Z. assert (a*a = 0 /\ b*b = 0) as [Za Zb] by (pose proof (Rle_0_sqr a); pose proof (Rle_0_sqr b); unfold Rsqr in *; lra). apply H; [apply Rmult_integral in Za|apply Rmult_integral in Zb]; tauto. }
   unfold Pk,R1,R2,R3. repeat split; apply Q; intros Ha Hb.
   - specialize (K2 Ha). destruct (K3 Hb) as [K|[K|K]]; lra. - specialize (K1 Ha). destruct (K3 Hb) as [K|[K|K]]; lra. - specialize (K1 Ha). specialize (K2 Hb). lra. }
 destruct (bati f A B T S A0 ltac:(lra) TB) as [m [A' [B' [h [NW [HA [Ar [NA [H0 [HB [Mo [Su [Le Al]]]]]]]]]]]]]; auto; try (rewrite E by lia; assumption).
 { rewrite (Kx_ext _ _ E). exact eK. }
 assert (P0: 0<h u1). { rewrite <- H0. apply Mo; lra. } pose proof (Mo u1 u2 ltac:(lra) ltac:(lra)) as P1. pose proof (Mo u2 z2 ltac:(lra) ltac:(lra)) as P2. pose proof (Mo z2 u3 ltac:(lra) ltac:(lra)) as P3. pose proof (Mo u3 z1 ltac:(lra) ltac:(lra)) as P4.
 assert (P5: h z1<=h T). { destruct (Req_dec z1 T) as [->|]. lra. apply Rlt_le. apply Mo; lra. }
 exists m,A',B',(h u1),(h u2),(h z2),(h u3),(h z1). split; [exact HA|]. split; [exact NW|]. split; [exact Ar|]. split; [exact NA|]. split; [lra|]. split.
 { intros t Ht Ht2. destruct (Su t ltac:(lra)) as [s [Hs Es]]. subst t. destruct (Al s ltac:(lra) Ht2) as [q [Hq Z]]. destruct (Tz s Hs) as [K1 [K2 K3]]. cas q 3%nat; try lia; cbn [Nat.mul Nat.add] in Z. - rewrite (K1 Z). auto. - rewrite (K2 Z). auto. - destruct (K3 Z) as [-> |[-> | ->]]; auto. }
 split; [apply (Le u1 2%nat); [lra|lia|exact F1]|]. split; [apply (Le u2 2%nat); [lra|lia|exact F2]|]. split; [apply (Le z2 1%nat); [lra|lia|exact G2]|]. split; [apply (Le u3 2%nat); [lra|lia|exact F3]|apply (Le z1 0%nat); [lra|lia|exact G1]]. Qed.
