(* Du douzieme au huit entier : une choregraphie avec les symetries de Chenciner et Montgomery contient un douzieme, et le douzieme la determine. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Flot Huit18 Huit20. Require Import Statement9. Open Scope R_scope.
Notation huit := figure_eight.
Lemma uni (f:R->R) t a b : is_derive f t a -> is_derive f t b -> a = b. Proof. intros A B. rewrite <- (is_derive_unique f t a A). now apply is_derive_unique. Qed.
(* f(u) = k g(w-u) : derivees opposees *)
Lemma miroir (f g:R->R) k w t a b : (forall u, f u = k*g (w-u)) -> is_derive f t a -> is_derive g (w-t) b -> a = -(k*b).
Proof. intros E Df Dg. apply (uni f t); auto. apply (is_derive_ext (fun u => k*g (w-u))). intro; now rewrite E. eapply dval. apply dsca. apply (is_derive_comp g (fun u => w-u) t b (-1)). exact Dg. auto_derive; auto; ring. change (scal (-1) b) with (-1*b). ring. Qed.
Section H.
Variables (m:motion)(X Y:R->R)(P:R). Hypothesis H : huit m X Y P.
Let P0 : 0<P. Proof. apply H. Qed.
Let S1 := proj1 (proj2 (proj2 H)). Let S2 := proj1 (proj2 (proj2 (proj2 H))). Let S3 := proj1 (proj2 (proj2 (proj2 (proj2 H)))). Let S4 := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 H))))).
Lemma perio t : X (t+P) = X t /\ Y (t+P) = Y t. Proof. destruct (S1 (t+P/2)) as [a b]. destruct (S1 t) as [c d]. replace (t+P/2+P/2) with (t+P) in a,b by field. split; lra. Qed.
Lemma impair t : X (-t) = -X t /\ Y (-t) = -Y t. Proof. destruct (S2 (t+P/2)) as [a b]. destruct (S1 t) as [c d]. replace (-(t+P/2)+P/2) with (-t) in a,b by field. split; lra. Qed.
Lemma der i t : body i -> is_derive (x m i) t (vx m i t) /\ is_derive (y m i) t (vy m i t).
Proof. intro Hi. pose proof (proj1 (proj2 H)) as N. destruct (N (t-1) (t+1) t ltac:(lra)) as [_ K]. destruct (K i Hi) as [a [b _]]. auto. Qed.
Lemma b1 : body 1. Proof. unfold body; auto. Qed. Lemma b2 : body 2. Proof. unfold body; auto. Qed. Lemma b3 : body 3. Proof. unfold body; auto. Qed.
Lemma x12 u : x m 1 u = -1*x m 2 (0-u) /\ y m 1 u = -1*y m 2 (0-u).
Proof. destruct (S4 u) as [_ [_ [_ [_ [a b]]]]]. destruct (S4 (0-u)) as [_ [_ [c [d _]]]]. rewrite a,b,c,d. destruct (impair (0-u+P/3)) as [e f]. destruct (perio (-(0-u+P/3))) as [g h]. replace (-(0-u+P/3)+P) with (u+2*P/3) in g,h by field. split; lra. Qed.
Lemma xT u : x m 1 u = 1*x m 1 (P/6-u) /\ y m 2 u = -1*y m 3 (P/6-u) /\ x m 2 u = 1*x m 3 (P/6-u) /\ y m 1 u = -1*y m 1 (P/6-u).
Proof. destruct (S4 u) as [_ [_ [a2 [b2' [a1 b1']]]]]. destruct (S4 (P/6-u)) as [a3 [b3' [_ [_ [a4 b4]]]]]. rewrite a1,b1',a2,b2',a3,b3',a4,b4.
 destruct (S2 (P/6-u)) as [c d]. replace (-(P/6-u)+P/2) with (u+P/3) in c,d by field. destruct (S2 (-u-P/6)) as [e f]. replace (-(-u-P/6)+P/2) with (u+2*P/3) in e,f by field. destruct (perio (-u-P/6)) as [g h]. replace (-u-P/6+P) with (P/6-u+2*P/3) in g,h by field. repeat split; lra. Qed.
Lemma arc : eight_arc m (-1) (P/12+1) (P/12).
Proof. assert (N: newton m (-1) (P/12+1)) by apply H. split; [lra|split; [lra|split; [lra|split; [exact N|split; [|split]]]]].
 - destruct (S4 0) as [a3 [b3' [a2 [b2' [a1 b1']]]]]. destruct (S3 0) as [c d]. destruct (impair 0) as [e f]. rewrite Ropp_0 in e,f. rewrite Rplus_0_l in *. unfold crossing. rewrite a1,a2,a3,b1',b2',b3'. rewrite !Rplus_0_l in c,d.
   assert (V: vx m 1%nat 0 = vx m 2%nat 0). { destruct (der 1%nat 0 b1) as [d1 _]. destruct (der 2%nat (0-0) b2) as [d2 _]. pose proof (miroir _ _ (-1) 0 0 _ _ (fun u => proj1 (x12 u)) d1 d2) as Q. rewrite Rminus_0_r in Q. lra. }
   assert (W: vy m 1%nat 0 = vy m 2%nat 0). { destruct (der 1%nat 0 b1) as [_ d1]. destruct (der 2%nat (0-0) b2) as [_ d2]. pose proof (miroir _ _ (-1) 0 0 _ _ (fun u => proj2 (x12 u)) d1 d2) as Q. rewrite Rminus_0_r in Q. lra. }
   assert (Sx: forall u, x m 1%nat u+x m 2%nat u+x m 3%nat u = 0 /\ y m 1%nat u+y m 2%nat u+y m 3%nat u = 0) by (intro u; destruct (S4 u) as [g3 [h3 [g2 [h2 [g1 h1]]]]]; rewrite g1,g2,g3,h1,h2,h3; destruct (S3 u) as [k l]; split; lra).
   assert (Z1: vx m 1%nat 0+vx m 2%nat 0+vx m 3%nat 0 = 0). { apply (uni (fun u => x m 1%nat u+x m 2%nat u+x m 3%nat u) 0). apply dadd; [apply dadd|]; apply der; [exact b1|exact b2|exact b3]. apply (is_derive_ext (fun _ => 0)). intro u. symmetry. apply Sx. apply dcst. }
   assert (Z2: vy m 1%nat 0+vy m 2%nat 0+vy m 3%nat 0 = 0). { apply (uni (fun u => y m 1%nat u+y m 2%nat u+y m 3%nat u) 0). apply dadd; [apply dadd|]; apply der; [exact b1|exact b2|exact b3]. apply (is_derive_ext (fun _ => 0)). intro u. symmetry. apply Sx. apply dcst. }
   repeat split; try assumption; lra.
 - left. destruct (xT (P/12)) as [e1 [e2 [e3 e4]]]. replace (P/6-P/12) with (P/12) in e1,e2,e3,e4 by field. assert (y1: y m 1%nat (P/12) = 0) by lra.
   assert (V1: vx m 1%nat (P/12) = 0). { destruct (der 1%nat (P/12) b1) as [d1 _]. destruct (der 1%nat (P/6-P/12) b1) as [d2 _]. pose proof (miroir _ _ 1 (P/6) (P/12) _ _ (fun u => proj1 (xT u)) d1 d2) as Q. replace (P/6-P/12) with (P/12) in Q by field. lra. }
   assert (V2: vy m 2%nat (P/12) = vy m 3%nat (P/12)). { destruct (der 2%nat (P/12) b2) as [_ d1]. destruct (der 3%nat (P/6-P/12) b3) as [_ d2]. pose proof (miroir _ _ (-1) (P/6) (P/12) _ _ (fun u => proj1 (proj2 (xT u))) d1 d2) as Q. replace (P/6-P/12) with (P/12) in Q by field. lra. }
   unfold symmetric_apex. split; [|split].
   + unfold dist. f_equal. rewrite e3,y1. replace (y m 3%nat (P/12)) with (-y m 2%nat (P/12)) by lra. ring.
   + rewrite V1,y1. replace (2*0-y m 2%nat (P/12)-y m 3%nat (P/12)) with 0 by lra. ring.
   + rewrite V2,e3. ring.
 - intros t Ht. apply H. lra. Qed.
End H.
