(* La chaine : n rebonds, puis la derniere rencontre. Y et Q sont les vitesses, au milieu du premier trajet, de la paire qui vient de se quitter et de la paire qui va se rencontrer. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Kep Demi Flot26 Fam26 Cote2 Carrefour Couvre Passage27 Leg27 Reg27 Vol27 Fut27 Outil27 Rebond27 Pas27 Pas27b Base27 Base27b Suite27. Import ListNotations. Open Scope R_scope.
Definition fini (m1 m2 m3 Y1 Y2 Q1 Q2:R) (T:vec) := exists r0 cc ss, 0<r0 /\ cc^2+ss^2 = 1 /\ (let z := tour r0 cc ss T in z 2%nat^2+z 3%nat^2 = Q1^2+Q2^2 /\
 (z 0%nat-m3/(m2+m3)*z 2%nat = Y1-m3/(m2+m3)*Q1 /\ z 1%nat-m3/(m2+m3)*z 3%nat = Y2-m3/(m2+m3)*Q2) /\
 (Y1*z 1%nat-Y2*z 0%nat<>0 /\ Y1*(z 1%nat-z 3%nat)-Y2*(z 0%nat-z 2%nat)<>0 /\ Q1*z 3%nat-Q2*z 2%nat<>0)).
Fixpoint Bout (n:nat) (m1 m2 m3 Y1 Y2 Q1 Q2:R) (T:vec) {struct n} : Prop := match n with
 | O => fini m1 m2 m3 Y1 Y2 Q1 Q2 T
 | S k => 0<gg Y1 Y2 Q1 Q2 /\ 0<rr_ m2 m3 Y1 Y2 Q1 Q2 /\ Bout k m3 m2 m1 (Yp1 m2 m3 Y1 Y2 Q1 Q2) (Yp2 m2 m3 Y1 Y2 Q1 Q2) (-Y1) (-Y2) (swT T) end.
Fixpoint PH (n:nat) (m1 m2 m3 Y1 Y2 Q1 Q2:R) (T:vec) {struct n} : vec->R := match n with
 | O => pho m1 m2 m3 T
 | S k => fun x => PH k m3 m2 m1 (Yp1 m2 m3 Y1 Y2 Q1 Q2) (Yp2 m2 m3 Y1 Y2 Q1 Q2) (-Y1) (-Y2) (swT T) (sg m2 m3 Y1 Y2 Q1 Q2 x) end.
Lemma fin_base m1 m2 m3 Y1 Y2 Q1 Q2 T : 0<m1 -> 0<m2 -> 0<m3 -> cr Y1 Y2 Q1 Q2<>0 -> fini m1 m2 m3 Y1 Y2 Q1 Q2 T -> exists lc, Fut m1 m2 m3 Y1 Y2 Q1 Q2 lc T (pho m1 m2 m3 T).
Proof. intros M1 M2 M3 Hc [r0 [cc [ss [r00 [Hcs H]]]]]. cbv zeta in H. set (z := tour r0 cc ss T) in *. destruct H as [Hn [[V1 V2] [C1 [C2 C3]]]]. assert (HM: 0<m2+m3) by lra.
 destruct (angle (m2+m3) Q1 Q2 (z 2%nat) (z 3%nat) HM Hn C3) as [l [l0 [E1 E2]]]. unfold cr in Hc.
 destruct (geo_ m2 m3 Q1 Q2 Y1 Y2 l Hc) as [D1 [D10 G]].
 { rewrite E1,E2. replace (Y1*(Y2-m3/(m2+m3)*Q2+m3/(m2+m3)*z 3%nat)-Y2*(Y1-m3/(m2+m3)*Q1+m3/(m2+m3)*z 2%nat)) with (Y1*z 1%nat-Y2*z 0%nat); auto. rewrite <- V1,<- V2. ring. }
 { rewrite E1,E2. replace (Y1*(Y2-m3/(m2+m3)*Q2+m3/(m2+m3)*z 3%nat-z 3%nat)-Y2*(Y1-m3/(m2+m3)*Q1+m3/(m2+m3)*z 2%nat-z 2%nat)) with (Y1*(z 1%nat-z 3%nat)-Y2*(z 0%nat-z 2%nat)); auto. rewrite <- V1,<- V2. ring. }
 assert (Q0: 0<Q1^2+Q2^2). { pose proof (pow2_ge_0 Q1). pose proof (pow2_ge_0 Q2). destruct (Rle_or_lt (Q1^2+Q2^2) 0) as [L|L]; auto. exfalso. assert (Q1 = 0) by nra. assert (Q2 = 0) by nra. subst. apply Hc. ring. }
 exists l. apply (base m1 m2 m3 M1 M2 M3 Y1 Y2 Q1 Q2 l D1 T r0 cc ss Q0 l0 D10); auto.
 - intros t Ht. exact (G D1 (conj D10 (Rle_refl _)) t Ht).
 - assert (S0: 0<(m2+m3)/(m1+m2+m3)) by (apply Rdiv_lt_0_compat; lra). assert (Vz: n2 m1 m2 m3 z = r0^2*n2 m1 m2 m3 T). { unfold n2,va,z. cbn [tour]. transitivity (r0^2*((cc^2+ss^2)*(((m2+m3)/(m1+m2+m3)*(T 0%nat-m3/(m2+m3)*T 2%nat))^2+((m2+m3)/(m1+m2+m3)*(T 1%nat-m3/(m2+m3)*T 3%nat))^2))). ring. rewrite Hcs. ring. }
   apply Rmult_lt_reg_l with (r0^2). now apply pow_lt. rewrite Rmult_0_r,<- Vz. unfold n2,va. rewrite V1,V2. set (S := (m2+m3)/(m1+m2+m3)) in *. set (a := Y1-m3/(m2+m3)*Q1). set (b := Y2-m3/(m2+m3)*Q2). assert (N: a*Q2-b*Q1<>0) by (intro E; apply Hc; rewrite <- E; unfold a,b; ring).
   replace ((S*a)^2+(S*b)^2) with (S^2*(a^2+b^2)) by ring. apply Rmult_lt_0_compat. now apply pow_lt. pose proof (pow2_ge_0 a). pose proof (pow2_ge_0 b). destruct (Rle_or_lt (a^2+b^2) 0) as [L|L]; auto. exfalso. assert (Ea: a = 0) by nra. assert (Eb: b = 0) by nra. apply N. rewrite Ea,Eb. ring.
 - fold z. intros i Hi. destruct i as [|[|[|[|i]]]]; [| | | |lia]; unfold so; cbv zeta; cbn [Nat.add ide]; rewrite ?E1,?E2; lra. Qed.
Lemma cr_suite m2 m3 Y1 Y2 Q1 Q2 : 0<rr_ m2 m3 Y1 Y2 Q1 Q2 -> cr Y1 Y2 Q1 Q2<>0 -> cr (Yp1 m2 m3 Y1 Y2 Q1 Q2) (Yp2 m2 m3 Y1 Y2 Q1 Q2) (-Y1) (-Y2)<>0.
Proof. intros Hr Hc E. apply Hc. unfold Yp1,Yp2,qr1,qr2 in E. set (R := rr_ m2 m3 Y1 Y2 Q1 Q2) in *. set (k := gg Y1 Y2 Q1 Q2/yy Y1 Y2) in *. unfold cr in *. transitivity (((Q1-2*k*Y1)/R*-Y2-(Q2-2*k*Y2)/R*-Y1)*R). field. lra. rewrite E. ring. Qed.
Theorem chaine n : forall m1 m2 m3 Y1 Y2 Q1 Q2 T, 0<m1 -> 0<m2 -> 0<m3 -> cr Y1 Y2 Q1 Q2<>0 -> Bout n m1 m2 m3 Y1 Y2 Q1 Q2 T -> exists lc, Fut m1 m2 m3 Y1 Y2 Q1 Q2 lc T (PH n m1 m2 m3 Y1 Y2 Q1 Q2 T).
Proof. induction n as [|n IH]; intros m1 m2 m3 Y1 Y2 Q1 Q2 T M1 M2 M3 Hc H. now apply fin_base. destruct H as [Hg [Hr H]]. destruct (IH m3 m2 m1 _ _ _ _ (swT T) M3 M2 M1 (cr_suite _ _ _ _ _ _ Hr Hc) H) as [lcp F]. exists (lcc m2 m3 Y1 Y2 Q1 Q2). exact (pas m1 m2 m3 Y1 Y2 Q1 Q2 M1 M2 M3 Hg Hc Hr lcp T _ F). Qed.
(* les nombres a, b, c d'un etat : a et b sont les longueurs normalisees des deux vitesses, c est constant le long de la chaine *)
Definition abc m1 m2 m3 y1 y2 q1 q2 a b c := (y1^2+y2^2)*(m2+m3) = m3*a^2 /\ (q1^2+q2^2)*(m1+m2) = m1*b^2 /\ y1*q1+y2*q2 = a*b*c.
Lemma kin_abc m1 m2 m3 y1 y2 q1 q2 a b c : 0<m1 -> 0<m2 -> 0<m3 -> abc m1 m2 m3 y1 y2 q1 q2 a b c -> kin m1 m2 m3 y1 y2 q1 q2 = m1*m3/(m1+m2+m3)*(a^2+b^2-2*c*a*b).
Proof. intros M1 M2 M3 [A [B C]]. transitivity ((m1*((y1^2+y2^2)*(m2+m3))+m3*((q1^2+q2^2)*(m1+m2))-2*m1*m3*(y1*q1+y2*q2))/(m1+m2+m3)). unfold kin. field. lra. rewrite A,B,C. field. lra. Qed.
Lemma rr_abc m1 m2 m3 y1 y2 q1 q2 a b c : 0<m2 -> 0<m3 -> 0<a -> abc m1 m2 m3 y1 y2 q1 q2 a b c -> 0<yy y1 y2 /\ rr_ m2 m3 y1 y2 q1 q2 = (2*c*b-a)/a.
Proof. intros M2 M3 a0 [A [B C]]. assert (Y: yy y1 y2 = m3*a^2/(m2+m3)) by (unfold yy; rewrite <- A; field; lra). assert (P: 0<m3*a^2) by (apply Rmult_lt_0_compat; [auto|now apply pow_lt]). split. rewrite Y. apply Rdiv_lt_0_compat; lra. unfold rr_. rewrite Y. unfold gg. rewrite C. field. repeat split; lra. Qed.
Lemma abc_suite m1 m2 m3 y1 y2 q1 q2 a b c R : 0<m1 -> 0<m2 -> 0<m3 -> 0<a -> 0<R -> abc m1 m2 m3 y1 y2 q1 q2 a b c ->
 abc m3 m2 m1 (qr1 y1 y2 q1 q2/R) (qr2 y1 y2 q1 q2/R) (-(rr_ m2 m3 y1 y2 q1 q2*y1)/R) (-(rr_ m2 m3 y1 y2 q1 q2*y2)/R) (b/R) ((2*c*b-a)/R) c.
Proof. intros M1 M2 M3 a0 R0 H. destruct (rr_abc _ _ _ _ _ _ _ _ _ _ M2 M3 a0 H) as [y0 Er]. destruct H as [A [B C]]. rewrite Er. unfold qr1,qr2. set (k := gg y1 y2 q1 q2/yy y1 y2). assert (K1: k*yy y1 y2 = gg y1 y2 q1 q2) by (unfold k; field; lra). unfold gg,yy in K1. split; [|split].
 - transitivity (((q1^2+q2^2)*(m1+m2)-4*k*((y1*q1+y2*q2)-k*(y1^2+y2^2))*(m1+m2))/R^2). field. lra. rewrite K1,B. field. lra.
 - transitivity (((2*c*b-a)/a)^2*((y1^2+y2^2)*(m2+m3))/R^2). field. lra. rewrite A. field. lra.
 - transitivity (-((2*c*b-a)/a)*((y1*q1+y2*q2)-2*(k*(y1^2+y2^2)))/R^2). field. lra. rewrite K1,C. field. lra. Qed.
Lemma kP0 m1 m2 m3 : 0<m1 -> 0<m2 -> 0<m3 -> 0<m2*m3/(m2+m3) /\ 0<m1*(m1+m2+m3)/(m2+m3) /\ 0<m2*m3/((m1+m2+m3)*(m1+m2)).
Proof. intros. repeat split; apply Rdiv_lt_0_compat; try lra; repeat apply Rmult_lt_0_compat; lra. Qed.
Theorem PH_val n : forall m1 m2 m3 Y1 Y2 Q1 Q2 T, 0<m1 -> 0<m2 -> 0<m3 -> Bout n m1 m2 m3 Y1 Y2 Q1 Q2 T -> exists K G, 0<K /\ forall x a b c, abc m1 m2 m3 (x 4%nat) (x 5%nat) (x 6%nat) (x 7%nat) a b c -> pos c a b n -> ((0<n)%nat -> 0<c) ->
 PH n m1 m2 m3 Y1 Y2 Q1 Q2 T x = K*(G*(a^2+b^2-2*c*a*b)-el c a b (S n)^2).
Proof. induction n as [|n IH]; intros m1 m2 m3 Y1 Y2 Q1 Q2 T M1 M2 M3 H.
 - destruct (kP0 m1 m2 m3 M1 M2 M3) as [k1 [k2 k3]]. exists (m2*m3/((m1+m2+m3)*(m1+m2))),((/(m1*(m1+m2+m3)/(m2+m3))-n2 m1 m2 m3 T)*(m1*m3/(m1+m2+m3))/(m2*m3/((m1+m2+m3)*(m1+m2)))). split. exact k3. intros x a b c Hx _ _. pose proof (kin_abc _ _ _ _ _ _ _ _ _ _ M1 M2 M3 Hx) as Ek. destruct Hx as [A [B C]].
   change (PH 0 m1 m2 m3 Y1 Y2 Q1 Q2 T x) with (ecz m1 m2 m3 (fin x) T). unfold ecz. rewrite <- (kin_n m1 m2 m3 M1 M2 M3 (fin x)). change (kT m1 m2 m3 (fin x)) with (kin m1 m2 m3 (x 4%nat) (x 5%nat) (x 6%nat) (x 7%nat)). rewrite Ek.
   pose proof (kin_n m1 m2 m3 M1 M2 M3 (fin x)) as E. change (kT m1 m2 m3 (fin x)) with (kin m1 m2 m3 (x 4%nat) (x 5%nat) (x 6%nat) (x 7%nat)) in E. rewrite Ek in E. change (fin x 2%nat) with (x 6%nat) in E. change (fin x 3%nat) with (x 7%nat) in E. set (I := a^2+b^2-2*c*a*b) in *. set (N := n2 m1 m2 m3 (fin x)) in *.
   assert (Q: x 6%nat^2+x 7%nat^2 = m1*b^2/(m1+m2)) by (rewrite <- B; field; lra). rewrite Q in E. cbn [el]. assert (EN: N = (m1*m3/(m1+m2+m3)*I-m2*m3/(m2+m3)*(m1*b^2/(m1+m2)))/(m1*(m1+m2+m3)/(m2+m3))) by (rewrite E; field; repeat split; lra). rewrite EN. field. repeat split; lra.
 - destruct H as [Hg [Hr H]]. destruct (IH m3 m2 m1 _ _ _ _ (swT T) M3 M2 M1 H) as [K [G [K0 HK]]]. set (R := rr_ m2 m3 Y1 Y2 Q1 Q2) in *. exists (K/R^2),G. split. apply Rdiv_lt_0_compat; [auto|now apply pow_lt]. intros x a b c Hx P Hc0. specialize (Hc0 ltac:(lia)). assert (a0: 0<a) by (apply (P 0%nat); lia). assert (b0: 0<b) by (apply (P 1%nat); lia).
   destruct (rr_abc _ _ _ _ _ _ _ _ _ _ M2 M3 a0 Hx) as [y0 Er]. assert (Hgx: 0<gg (x 4%nat) (x 5%nat) (x 6%nat) (x 7%nat)). { destruct Hx as [_ [_ C]]. unfold gg. rewrite C. repeat apply Rmult_lt_0_compat; auto. }
   destruct (so_id m2 m3 (x 4%nat) (x 5%nat) (x 6%nat) (x 7%nat) M2 M3 Hgx) as [s4 [s5 [s6 s7]]]. cbn [PH]. fold R. set (x' := sg m2 m3 Y1 Y2 Q1 Q2 x).
   assert (V4: x' 4%nat = qr1 (x 4%nat) (x 5%nat) (x 6%nat) (x 7%nat)/R) by (rewrite <- s6; reflexivity). assert (V5: x' 5%nat = qr2 (x 4%nat) (x 5%nat) (x 6%nat) (x 7%nat)/R) by (rewrite <- s7; reflexivity).
   assert (V6: x' 6%nat = -(rr_ m2 m3 (x 4%nat) (x 5%nat) (x 6%nat) (x 7%nat)*x 4%nat)/R) by (rewrite <- s4; reflexivity). assert (V7: x' 7%nat = -(rr_ m2 m3 (x 4%nat) (x 5%nat) (x 6%nat) (x 7%nat)*x 5%nat)/R) by (rewrite <- s5; reflexivity).
   pose proof (abc_suite _ _ _ _ _ _ _ _ _ _ R M1 M2 M3 a0 Hr Hx) as Hx'. rewrite <- V4,<- V5,<- V6,<- V7 in Hx'. assert (Ei: forall k, el c (b/R) ((2*c*b-a)/R) k = /R*el c a b (S k)). { intro k. change (el c a b (S k)) with (el c b (2*c*b-a) k). rewrite <- el_ech. f_equal; unfold Rdiv; ring. }
   rewrite (HK x' _ _ _ Hx'). rewrite Ei. field. lra. { intros k Hk. rewrite Ei. apply Rmult_lt_0_compat. now apply Rinv_0_lt_compat. apply P. lia. } auto. Qed.
