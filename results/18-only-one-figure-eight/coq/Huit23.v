(* D'une solution normalisee a un vrai mouvement de Newton de trois masses egales. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Mono Huit3 Huit5 Huit11 Huit13 Huit14 Huit16. Require Import Statement9. Import ListNotations. Open Scope R_scope.
Notation vec := (nat->R).
(* une equation lineaire partant de zero reste a zero *)
Lemma lin_zero (f g:R->R) A B : (forall t, A<t<B -> is_derive f t (g t*f t)) -> (forall t, A<t<B -> continuous g t) -> A<0<B -> f 0 = 0 -> forall t, A<t<B -> f t = 0.
Proof. intros D G H0 Z t Ht. set (a := Rmin 0 t). set (b := Rmax 0 t). assert (I: A<a /\ b<B /\ a<=0<=b /\ a<=t<=b) by (unfold a,b,Rmin,Rmax; destruct (Rle_dec 0 t); lra). destruct I as [i1 [i2 [i3 i4]]].
 destruct (bounded_continuity g a b (fun x Hx => G x ltac:(lra))) as [M HM]. assert (M0: 0<M). { pose proof (HM 0 i3) as Q. pose proof (Rabs_pos (g 0)). change (Rabs (g 0)<M) in Q. lra. }
 assert (Q: f t*f t<=0). { apply (gron (fun t => f t*f t) (fun t => 2*g t*(f t*f t)) (2*M) a b 0 t); auto; try lra.
  - intros u Hu. eapply dval. apply dmul; apply D; lra. ring.
  - intros u Hu. pose proof (HM u Hu) as Q. change (Rabs (g u)<M) in Q. rewrite Rabs_mult,Rabs_mult,(Rabs_right 2) by lra. rewrite (Rabs_right (f u*f u)) by (apply Rle_ge,Rle_0_sqr). apply Rmult_le_compat_r. apply Rle_0_sqr. lra.
  - rewrite Z. ring. }
 pose proof (Rle_0_sqr (f t)) as P. unfold Rsqr in P. apply Rsqr_0_uniq. unfold Rsqr. lra. Qed.
Section Z.
Variables (z:R->vec)(A B p q:R). Hypotheses (Sz:solF z A B)(AB:A<0<B)(q0:0<q)(Z0:eg12 (z 0) (depv p (q*q))).
Notation la := (q*q).
Lemma zl t : A<t<B -> z t 11%nat = la.
Proof. intro Ht. transitivity (z 0 11%nat). 2: exact (Z0 11%nat ltac:(lia)). apply (cste (fun t => z t 11%nat) A B); try assumption. intros u Hu. eapply dval. apply (Sz u Hu 11%nat). lia. reflexivity. Qed.
Lemma zc t i : A<t<B -> (i<12)%nat -> continuous (fun t => z t i) t. Proof. intros Ht Hi. eapply cont_der. now apply (Sz t Ht i). Qed.
Lemma cm (f g:R->R) t : continuous f t -> continuous g t -> continuous (fun t => f t*g t) t. Proof. intros a b. exact (continuous_mult f g t a b). Qed.
Lemma cp_ (f g:R->R) t : continuous f t -> continuous g t -> continuous (fun t => f t+g t) t. Proof. intros a b. exact (continuous_plus f g t a b). Qed.
Lemma cs_ (f g:R->R) t : continuous f t -> continuous g t -> continuous (fun t => f t-g t) t. Proof. intros a b. exact (continuous_minus f g t a b). Qed.
Lemma cc_ (c t:R) : continuous (fun _:R => c) t. Proof. apply continuous_const. Qed.
(* carres des distances *)
Definition ro (i:nat) (x:vec) : R := match i with 1%nat => x 0%nat*x 0%nat+la*(x 1%nat*x 1%nat) | 2%nat => x 2%nat*x 2%nat+la*(x 3%nat*x 3%nat) | _ => (x 0%nat+x 2%nat)*(x 0%nat+x 2%nat)+la*((x 1%nat+x 3%nat)*(x 1%nat+x 3%nat)) end.
Definition ie (i:nat) (x:vec) : R := x (7+i)%nat.
Lemma ro0 : ro 1 (z 0) = 1 /\ ro 2 (z 0) = 1 /\ ro 3 (z 0) = 4 /\ ie 1 (z 0) = 1 /\ ie 2 (z 0) = 1 /\ ie 3 (z 0) = 1/2.
Proof. unfold ro,ie. rewrite !(Z0 _) by lia. unfold depv. cbn [nth Nat.add]. repeat split; field. Qed.
Lemma inv1 i t : (i=1 \/ i=2 \/ i=3)%nat -> A<t<B -> ie i (z t)*ie i (z t)*ro i (z t) = 1.
Proof. intros Hi Ht. destruct ro0 as [r1 [r2 [r3 [e1 [e2 e3]]]]].
 set (g := fun t => -2*(ie i (z t)*ie i (z t))*(match i with 1%nat => z t 0%nat*(z t 6%nat-z t 4%nat)+la*(z t 1%nat*(z t 7%nat-z t 5%nat)) | 2%nat => -(z t 2%nat*(z t 4%nat+2*z t 6%nat)+la*(z t 3%nat*(z t 5%nat+2*z t 7%nat))) | _ => -((z t 0%nat+z t 2%nat)*(2*z t 4%nat+z t 6%nat)+la*((z t 1%nat+z t 3%nat)*(2*z t 5%nat+z t 7%nat))) end)).
 assert (Q: ie i (z t)*ie i (z t)*ro i (z t)-1 = 0); [|lra]. apply (lin_zero (fun t => ie i (z t)*ie i (z t)*ro i (z t)-1) g A B); auto.
 - intros u Hu. pose proof (fun j Hj => Sz u Hu j Hj) as D. pose proof (zl u Hu) as El.
   assert (D' : forall j, (j<11)%nat -> is_derive (fun t => z t j) u (Fh (z u) j)) by (intros; apply D; lia). clear D.
   destruct Hi as [->|[->| ->]]; unfold ie,ro,g; cbn [Nat.add].
   + eapply dval. apply dsub; [apply dmul; [apply dmul; apply (D' 8%nat); lia|apply dadd; [apply dmul; apply (D' 0%nat); lia|apply dsca,dmul; apply (D' 1%nat); lia]]|apply dcst]. unfold Fh,ie. cbn [Nat.add]. rewrite El. ring.
   + eapply dval. apply dsub; [apply dmul; [apply dmul; apply (D' 9%nat); lia|apply dadd; [apply dmul; apply (D' 2%nat); lia|apply dsca,dmul; apply (D' 3%nat); lia]]|apply dcst]. unfold Fh,ie. cbn [Nat.add]. rewrite El. ring.
   + eapply dval. apply dsub; [apply dmul; [apply dmul; apply (D' 10%nat); lia|apply dadd; [apply dmul; apply dadd; [apply (D' 0%nat)|apply (D' 2%nat)|apply (D' 0%nat)|apply (D' 2%nat)]; lia|apply dsca,dmul; apply dadd; [apply (D' 1%nat)|apply (D' 3%nat)|apply (D' 1%nat)|apply (D' 3%nat)]; lia]]|apply dcst]. unfold Fh,ie. cbn [Nat.add]. rewrite El. ring.
 - intros u Hu. unfold g,ie. assert (K: forall j, (j<12)%nat -> continuous (fun t => z t j) u) by (intros; now apply zc). assert (Op: forall f:R->R, continuous f u -> continuous (fun t => -f t) u) by (intros f Cf; exact (continuous_opp f u Cf)). assert (T: forall f1 f2:R->R, continuous f1 u -> continuous f2 u -> continuous (fun t => -2*f1 t*f2 t) u) by (intros f1 f2 C1 C2; apply (cm (fun t => -2*f1 t) f2); [apply (cm (fun _ => -2) f1); [apply cc_|exact C1]|exact C2]).
   assert (E8: continuous (fun t => z t (7+i)%nat*z t (7+i)%nat) u) by (apply cm; apply K; destruct Hi as [->|[->| ->]]; cbn; lia).
   assert (P4: forall a b c d:R->R, continuous a u -> continuous b u -> continuous c u -> continuous d u -> continuous (fun t => a t*b t+la*(c t*d t)) u) by (intros a b c d Ca Cb Cc Cd; apply (cp_ (fun t => a t*b t) (fun t => la*(c t*d t))); [now apply cm|apply (cm (fun _ => la) (fun t => c t*d t)); [apply cc_|now apply cm]]).
   assert (D2: forall f:R->R, continuous f u -> continuous (fun t => 2*f t) u) by (intros f Cf; apply (cm (fun _ => 2) f); [apply cc_|exact Cf]).
   destruct Hi as [->|[->| ->]].
   + apply (T (fun t => z t 8%nat*z t 8%nat)); [exact E8|]. apply (P4 (fun t => z t 0%nat) (fun t => z t 6%nat-z t 4%nat) (fun t => z t 1%nat) (fun t => z t 7%nat-z t 5%nat)); try (apply K; lia); apply cs_; apply K; lia.
   + apply (T (fun t => z t 9%nat*z t 9%nat)); [exact E8|]. apply (Op (fun t => z t 2%nat*(z t 4%nat+2*z t 6%nat)+la*(z t 3%nat*(z t 5%nat+2*z t 7%nat)))). apply (P4 (fun t => z t 2%nat) (fun t => z t 4%nat+2*z t 6%nat) (fun t => z t 3%nat) (fun t => z t 5%nat+2*z t 7%nat)); try (apply K; lia); (apply cp_; [apply K; lia|apply D2,K; lia]).
   + apply (T (fun t => z t 10%nat*z t 10%nat)); [exact E8|]. apply (Op (fun t => (z t 0%nat+z t 2%nat)*(2*z t 4%nat+z t 6%nat)+la*((z t 1%nat+z t 3%nat)*(2*z t 5%nat+z t 7%nat)))). apply (P4 (fun t => z t 0%nat+z t 2%nat) (fun t => 2*z t 4%nat+z t 6%nat) (fun t => z t 1%nat+z t 3%nat) (fun t => 2*z t 5%nat+z t 7%nat)); (apply cp_; [first [apply K; lia|apply D2,K; lia]|apply K; lia]).
 - destruct Hi as [->|[->| ->]]; [rewrite r1,e1|rewrite r2,e2|rewrite r3,e3]; lra. Qed.
Lemma ie_pos i t : (i=1 \/ i=2 \/ i=3)%nat -> A<t<B -> 0<ie i (z t).
Proof. intros Hi Ht. apply Rnot_le_lt. intro L. destruct ro0 as [_ [_ [_ [e1 [e2 e3]]]]]. assert (P0: 0<ie i (z 0)) by (destruct Hi as [->|[->| ->]]; rewrite ?e1,?e2,?e3; lra). assert (K: forall u, A<u<B -> continuous (fun t => ie i (z t)) u) by (intros u Hu; apply zc; auto; destruct Hi as [->|[->| ->]]; cbn; lia).
 assert (E: exists u, A<u<B /\ ie i (z u) = 0).
 { destruct (Rle_dec 0 t) as [T|T].
   - destruct (premier (fun t => -ie i (z t)) 0 t 0 T) as [u [Hu [E _]]]; try lra. intros u Hu. apply (continuous_opp (fun t => ie i (z t))). apply K. lra. exists u. split; lra.
   - destruct (Req_dec (ie i (z t)) 0) as [E|N]. exists t. auto. destruct (premier (fun t => ie i (z t)) t 0 0 ltac:(lra)) as [u [Hu [E _]]]; try lra. intros u Hu. apply K. lra. exists u. split; lra. }
 destruct E as [u [Hu E]]. pose proof (inv1 i u Hi Hu) as Q. rewrite E in Q. lra. Qed.
Lemma ro_pos i t : (i=1 \/ i=2 \/ i=3)%nat -> A<t<B -> 0<ro i (z t).
Proof. intros Hi Ht. pose proof (inv1 i t Hi Ht) as Q. pose proof (ie_pos i t Hi Ht) as P. apply (Rmult_lt_reg_l (ie i (z t)*ie i (z t))). now apply Rmult_lt_0_compat. lra. Qed.
Lemma ie_sq i t : (i=1 \/ i=2 \/ i=3)%nat -> A<t<B -> ie i (z t) = /sqrt (ro i (z t)).
Proof. intros Hi Ht. pose proof (inv1 i t Hi Ht) as Q. pose proof (ie_pos i t Hi Ht) as P. pose proof (ro_pos i t Hi Ht) as R. assert (E: ro i (z t) = /ie i (z t)*/ie i (z t)). { apply (Rmult_eq_reg_l (ie i (z t)*ie i (z t))). rewrite Q. field. lra. apply Rgt_not_eq. now apply Rmult_lt_0_compat. } rewrite E. rewrite sqrt_square. now rewrite Rinv_inv. apply Rlt_le. now apply Rinv_0_lt_compat. Qed.
(* le mouvement *)
Definition mx (i:nat) (t:R) := let g := (z t 0%nat-z t 2%nat)/3 in match i with 1%nat => g+z t 2%nat | 2%nat => g-z t 0%nat | _ => g end.
Definition my (i:nat) (t:R) := let g := (z t 1%nat-z t 3%nat)/3 in q*match i with 1%nat => g+z t 3%nat | 2%nat => g-z t 1%nat | _ => g end.
Definition mu_ (i:nat) (t:R) := match i with 1%nat => -(z t 4%nat+z t 6%nat) | 2%nat => z t 4%nat | _ => z t 6%nat end.
Definition mv (i:nat) (t:R) := q*match i with 1%nat => -(z t 5%nat+z t 7%nat) | 2%nat => z t 5%nat | _ => z t 7%nat end.
Definition mou : motion := Motion mx my mu_ mv.
Lemma d23 t : dist mou 2 3 t = sqrt (ro 1 (z t)). Proof. unfold dist,mou. cbn [x y]. unfold mx,my. cbv zeta. f_equal. unfold ro. ring. Qed.
Lemma d13 t : dist mou 1 3 t = sqrt (ro 2 (z t)). Proof. unfold dist,mou. cbn [x y]. unfold mx,my. cbv zeta. f_equal. unfold ro. ring. Qed.
Lemma d12 t : dist mou 1 2 t = sqrt (ro 3 (z t)). Proof. unfold dist,mou. cbn [x y]. unfold mx,my. cbv zeta. f_equal. unfold ro. ring. Qed.
Lemma dsy m i j t : dist m i j t = dist m j i t. Proof. unfold dist. f_equal. ring. Qed.
Theorem mou_newton : newton mou A B.
Proof. intros t Ht. assert (i1: (1=1 \/ 1=2 \/ 1=3)%nat) by auto. assert (i2: (2=1 \/ 2=2 \/ 2=3)%nat) by auto. assert (i3: (3=1 \/ 3=2 \/ 3=3)%nat) by auto.
 pose proof (sqrt_lt_R0 _ (ro_pos 1 t i1 Ht)) as p1. pose proof (sqrt_lt_R0 _ (ro_pos 2 t i2 Ht)) as p2. pose proof (sqrt_lt_R0 _ (ro_pos 3 t i3 Ht)) as p3. pose proof (ie_sq 1 t i1 Ht) as e1. pose proof (ie_sq 2 t i2 Ht) as e2. pose proof (ie_sq 3 t i3 Ht) as e3. unfold ie in e1,e2,e3. cbn [Nat.add] in e1,e2,e3.
 split. { intros i j [->|[->| ->]] [->|[->| ->]] N; try (now elim N); rewrite ?d12,?d13,?d23,?(dsy _ 2 1),?(dsy _ 3 1),?(dsy _ 3 2),?d12,?d13,?d23; lra. }
 pose proof (fun j Hj => Sz t Ht j Hj) as D. assert (Dv: forall (f:R->R) k l, is_derive f t l -> is_derive (fun u => f u/k) t (l/k)). { intros f k l Df. apply (is_derive_ext (fun u => /k*f u)). intro; change (/k*f t0 = f t0/k); unfold Rdiv; ring. eapply dval. apply dsca. exact Df. unfold Rdiv. ring. }
 intros i [->|[->| ->]]; cbn [x y vx vy mou]; unfold mx,my,mu_,mv; cbv zeta.
 - split; [|split; [|split]].
   + eapply dval. apply dadd; [apply Dv,dsub|]; apply D; lia. unfold Fh. field.
   + eapply dval. apply dsca,dadd; [apply Dv,dsub|]; apply D; lia. unfold Fh. field.
   + eapply dval. apply dopp,dadd; apply D; lia. cbn [force]. unfold pull. rewrite d12,d13. cbn [x mou]. unfold mx,Fh. cbv zeta. rewrite e1,e2,e3. field. lra.
   + eapply dval. apply dsca,dopp,dadd; apply D; lia. cbn [force]. unfold pull. rewrite d12,d13. cbn [y mou]. unfold my,Fh. cbv zeta. rewrite e1,e2,e3. field. lra.
 - split; [|split; [|split]].
   + eapply dval. apply dsub; [apply Dv,dsub|]; apply D; lia. unfold Fh. field.
   + eapply dval. apply dsca,dsub; [apply Dv,dsub|]; apply D; lia. unfold Fh. field.
   + eapply dval. apply D; lia. cbn [force]. unfold pull. rewrite (dsy _ 2 1),d12,d23. cbn [x mou]. unfold mx,Fh. cbv zeta. rewrite e1,e3. field. lra.
   + eapply dval. apply dsca,D; lia. cbn [force]. unfold pull. rewrite (dsy _ 2 1),d12,d23. cbn [y mou]. unfold my,Fh. cbv zeta. rewrite e1,e3. field. lra.
 - split; [|split; [|split]].
   + eapply dval. apply Dv,dsub; apply D; lia. unfold Fh. field.
   + eapply dval. apply dsca,Dv,dsub; apply D; lia. unfold Fh. field.
   + eapply dval. apply D; lia. cbn [force]. unfold pull. rewrite (dsy _ 3 1),(dsy _ 3 2),d13,d23. cbn [x mou]. unfold mx,Fh. cbv zeta. rewrite e1,e2. field. lra.
   + eapply dval. apply dsca,D; lia. cbn [force]. unfold pull. rewrite (dsy _ 3 1),(dsy _ 3 2),d13,d23. cbn [y mou]. unfold my,Fh. cbv zeta. rewrite e1,e2. field. lra. Qed.
Lemma mou_crossing : crossing mou 0.
Proof. unfold crossing. cbn [x y vx vy mou]. unfold mx,my,mu_,mv. cbv zeta. rewrite !(Z0 _) by lia. unfold depv. cbn [nth]. repeat split; field. Qed.
Lemma mou_aligned t : aligned mou t -> Huit6delR (z t) = 0.
Proof. unfold aligned,Huit6delR. cbn [x y mou]. unfold mx,my. cbv zeta. intro H. apply (Rmult_eq_reg_l (-q)); [|lra]. rewrite Rmult_0_r. rewrite <- H. ring. Qed.
(* le sommet *)
Lemma mou_apex t : A<t<B -> dpR (z t) = 0 -> w1R (z t) = 0 -> is2R (z t) = 0 -> is1R (z t)<>0 -> Huit6delR (z t)<>0 -> symmetric_apex mou 2 1 3 t.
Proof. intros Ht D W I N1 Nd. assert (i1: (1=1 \/ 1=2 \/ 1=3)%nat) by auto. assert (i2: (2=1 \/ 2=2 \/ 2=3)%nat) by auto. assert (i3: (3=1 \/ 3=2 \/ 3=3)%nat) by auto.
 pose proof (inv1 1 t i1 Ht) as v1. pose proof (inv1 2 t i2 Ht) as v2. pose proof (inv1 3 t i3 Ht) as v3. pose proof (ie_pos 1 t i1 Ht) as p1. pose proof (ie_pos 2 t i2 Ht) as p2. pose proof (ie_pos 3 t i3 Ht) as p3. pose proof (zl t Ht) as El.
 unfold dpR,w1R,op1R,op2R,op3R,is2R,is1R,Huit6delR,a1R,b1R,c1R,d1R in *. rewrite El in W. unfold ie in *. cbn [Nat.add] in *.
 set (a := z t 0%nat) in *. set (b := z t 1%nat) in *. set (c := z t 2%nat) in *. set (d := z t 3%nat) in *. set (u2 := z t 4%nat) in *. set (w2 := z t 5%nat) in *. set (u3 := z t 6%nat) in *. set (w3 := z t 7%nat) in *. set (e1 := z t 8%nat) in *. set (e2 := z t 9%nat) in *. set (e3 := z t 10%nat) in *.
 assert (E13: e3 = e1) by lra. rewrite E13 in v3. assert (e1p: e1*e1<>0) by (apply Rgt_not_eq; now apply Rmult_lt_0_compat).
 assert (R13: ro 1 (z t) = ro 3 (z t)) by (apply (Rmult_eq_reg_l (e1*e1)); [lra|exact e1p]).
 assert (R12: ro 1 (z t)<>ro 2 (z t)). { intro E. rewrite <- E in v2. assert (Q: ro 1 (z t)*((e1-e2)*(e1+e2)) = 0) by lra. apply Rmult_integral in Q as [Q|Q]. rewrite Q in v1. lra. apply Rmult_integral in Q as [Q|Q]; [apply N1; lra|lra]. }
 unfold ro in R13,R12. fold a b c d in R13,R12.
 set (n1 := 2*a+c) in *. set (n2 := 2*b+d) in *. set (k1 := -(u2+2*u3)) in *. set (l1 := -(w2+2*w3)) in *.
 assert (Io: n1*c+la*(n2*d) = 0) by (unfold n1,n2; lra).
 set (S := n1*u2+la*(n2*w2)). set (P := c*k1+la*(d*l1)). assert (PS: P = S) by (unfold P,S,n1,n2,k1,l1 in *; lra).
 assert (E1: 3*(u2*d-w2*c)+(n2*k1-n1*l1) = 0) by (unfold n1,n2,k1,l1 in *; lra). set (D0 := n2*c-n1*d) in *. assert (Dn: D0<>0) by (unfold D0,n1,n2; intro Z; apply Nd; lra).
 set (NN := n1*n1+la*(n2*n2)). set (QQ := c*c+la*(d*d)).
 assert (J1: NN*(u2*d-w2*c) = -(D0*S)). { assert (T: NN*(u2*d-w2*c)+D0*S = (n2*u2-n1*w2)*(n1*c+la*(n2*d))) by (unfold NN,D0,S; ring). rewrite Io in T. lra. }
 assert (J2: QQ*(n2*k1-n1*l1) = D0*P). { assert (T: QQ*(n2*k1-n1*l1)-D0*P = (d*k1-c*l1)*(n1*c+la*(n2*d))) by (unfold QQ,D0,P; ring). rewrite Io in T. lra. }
 assert (NQ: NN-3*QQ<>0). { intro Z. apply R12. unfold NN,QQ,n1,n2 in *. lra. }
 assert (S0: S = 0). { assert (T: D0*(NN*P-3*(QQ*S)) = 0). { transitivity (NN*(D0*P)+3*(QQ*(-(D0*S)))). ring. rewrite <- J1,<- J2. transitivity (NN*QQ*(3*(u2*d-w2*c)+(n2*k1-n1*l1))). ring. rewrite E1. ring. }
  apply Rmult_integral in T as [T|T]; [now elim Dn|]. rewrite PS in T. assert (T2: (NN-3*QQ)*S = 0) by lra. apply Rmult_integral in T2 as [T2|T2]; [now elim NQ|exact T2]. }
 assert (P0: P = 0) by lra. unfold symmetric_apex. rewrite (dsy _ 2 1),d12,d23. cbn [x y vx vy mou]. unfold mx,my,mu_,mv. cbv zeta. fold a b c d u2 w2 u3 w3. split; [|split].
 - f_equal. symmetry. exact R13.
 - transitivity (-S). unfold S,n1,n2. field. lra.
 - transitivity P. unfold P,k1,l1. field. exact P0. Qed.
End Z.
