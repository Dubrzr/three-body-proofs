(* Un mouvement de Newton de trois masses egales, vu dans les onze quantites relatives. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Champ Flot Bloc4 Lien2 Trois. Import ListNotations. Open Scope R_scope.
Definition Yn (m:mouvement) (t:R) (i:nat) : R := match i with 0 => (X m 3 t-X m 2 t)%R | 1 => (Y m 3 t-Y m 2 t)%R | 2 => (X m 1 t-X m 3 t)%R | 3 => (Y m 1 t-Y m 3 t)%R | 4 => U m 2 t | 5 => V m 2 t | 6 => U m 3 t | 7 => V m 3 t | 8 => (/ecart m 2 3 t)%R | 9 => (/ecart m 1 3 t)%R | 10 => (/ecart m 1 2 t)%R | _ => 0%R end%nat.
Lemma c1 : corps 1. Proof. left. reflexivity. Qed. Lemma c2 : corps 2. Proof. right. left. reflexivity. Qed. Lemma c3 : corps 3. Proof. right. right. reflexivity. Qed.
Lemma ec_sym m i j t : ecart m i j t = ecart m j i t. Proof. unfold ecart. f_equal. ring. Qed.
Section N.
Variables (m:mouvement)(A B:R). Hypotheses (N:newton m A B)(A0:A<0)(B0:0<B)(Ar:arret m 0).
Lemma nzc t i j : A<t<B -> corps i -> corps j -> i<>j -> ecart m i j t<>0. Proof. intros Ht. apply (N t Ht). Qed.
Lemma ecp t i j : A<t<B -> corps i -> corps j -> i<>j -> 0<ecart m i j t. Proof. intros Ht Hi Hj D. pose proof (nzc t i j Ht Hi Hj D) as Q. unfold ecart in *. pose proof (sqrt_pos ((X m j t-X m i t)^2+(Y m j t-Y m i t)^2)). lra. Qed.
Lemma dX t i : A<t<B -> corps i -> is_derive (X m i) t (U m i t). Proof. intros Ht Hi. apply (N t Ht); auto. Qed.
Lemma dY t i : A<t<B -> corps i -> is_derive (Y m i) t (V m i t). Proof. intros Ht Hi. apply (N t Ht); auto. Qed.
Lemma dU t i : A<t<B -> corps i -> is_derive (U m i) t (acc m (X m) i t). Proof. intros Ht Hi. apply (N t Ht); auto. Qed.
Lemma dV t i : A<t<B -> corps i -> is_derive (V m i) t (acc m (Y m) i t). Proof. intros Ht Hi. apply (N t Ht); auto. Qed.
Lemma qmU t : A<t<B -> U m 1 t+U m 2 t+U m 3 t = 0.
Proof. intro Ht. transitivity (U m 1 0+U m 2 0+U m 3 0). apply (cste (fun t => U m 1 t+U m 2 t+U m 3 t) A B); auto; try lra. intros u Hu. eapply dval. apply dadd. apply dadd. all: try (apply dU; auto using c1,c2,c3). unfold acc,attr. rewrite (ec_sym m 2 1),(ec_sym m 3 1),(ec_sym m 3 2). field. repeat split; apply nzc; auto using c1,c2,c3. destruct (Ar 1%nat c1) as [-> _]. destruct (Ar 2%nat c2) as [-> _]. destruct (Ar 3%nat c3) as [-> _]. ring. Qed.
Lemma qmV t : A<t<B -> V m 1 t+V m 2 t+V m 3 t = 0.
Proof. intro Ht. transitivity (V m 1 0+V m 2 0+V m 3 0). apply (cste (fun t => V m 1 t+V m 2 t+V m 3 t) A B); auto; try lra. intros u Hu. eapply dval. apply dadd. apply dadd. all: try (apply dV; auto using c1,c2,c3). unfold acc,attr. rewrite (ec_sym m 2 1),(ec_sym m 3 1),(ec_sym m 3 2). field. repeat split; apply nzc; auto using c1,c2,c3. destruct (Ar 1%nat c1) as [_ ->]. destruct (Ar 2%nat c2) as [_ ->]. destruct (Ar 3%nat c3) as [_ ->]. ring. Qed.
Lemma ec2 i j t : ecart m i j t*ecart m i j t = (X m j t-X m i t)^2+(Y m j t-Y m i t)^2.
Proof. unfold ecart. apply sqrt_sqrt. pose proof (pow2_ge_0 (X m j t-X m i t)). pose proof (pow2_ge_0 (Y m j t-Y m i t)). lra. Qed.
Lemma dec t i j : A<t<B -> corps i -> corps j -> i<>j -> is_derive (ecart m i j) t (((X m j t-X m i t)*(U m j t-U m i t)+(Y m j t-Y m i t)*(V m j t-V m i t))/ecart m i j t).
Proof. intros Ht Hi Hj D. pose proof (ecp t i j Ht Hi Hj D) as P. assert (Q: 0<(X m j t-X m i t)^2+(Y m j t-Y m i t)^2) by (rewrite <- ec2; nra). unfold ecart at 1. eapply dval.
 apply (is_derive_sqrt (fun t => (X m j t-X m i t)^2+(Y m j t-Y m i t)^2) t (2*(X m j t-X m i t)*(U m j t-U m i t)+2*(Y m j t-Y m i t)*(V m j t-V m i t))). 2:exact Q.
 apply dadd. eapply dval. apply (is_derive_pow (fun t => X m j t-X m i t) 2 t (U m j t-U m i t)). apply dsub; now apply dX. simpl. ring. eapply dval. apply (is_derive_pow (fun t => Y m j t-Y m i t) 2 t (V m j t-V m i t)). apply dsub; now apply dY. simpl. ring.
 fold (ecart m i j t). field. lra. Qed.
Theorem dYn t i : A<t<B -> (i<11)%nat -> is_derive (fun t => Yn m t i) t (Gn 1 (Yn m t) i).
Proof. intros Ht Hi. pose proof (qmU t Ht) as MU. pose proof (qmV t Ht) as MV. pose proof c1 as C1. pose proof c2 as C2. pose proof c3 as C3. assert (E1: U m 1 t = -(U m 2 t+U m 3 t)) by lra. assert (E2: V m 1 t = -(V m 2 t+V m 3 t)) by lra.
 assert (n23: ecart m 2 3 t<>0) by (apply nzc; auto). assert (n13: ecart m 1 3 t<>0) by (apply nzc; auto). assert (n12: ecart m 1 2 t<>0) by (apply nzc; auto).
 cas i 11%nat; try lia; cbn [Yn Gn Nat.add].
 - eapply dval. apply dsub; apply dX; auto. ring. - eapply dval. apply dsub; apply dY; auto. ring. - eapply dval. apply dsub; apply dX; auto. rewrite E1. ring. - eapply dval. apply dsub; apply dY; auto. rewrite E2. ring.
 - eapply dval. apply dU; auto. unfold acc,attr. rewrite (ec_sym m 2 1). field. auto. - eapply dval. apply dV; auto. unfold acc,attr. rewrite (ec_sym m 2 1). field. auto.
 - eapply dval. apply dU; auto. unfold acc,attr. rewrite (ec_sym m 3 1),(ec_sym m 3 2). field. auto. - eapply dval. apply dV; auto. unfold acc,attr. rewrite (ec_sym m 3 1),(ec_sym m 3 2). field. auto.
 - eapply dval. apply dinv; [apply dec; auto|auto]. field. auto. - eapply dval. apply dinv; [apply dec; auto|auto]. rewrite E1,E2. field. auto. - eapply dval. apply dinv; [apply dec; auto|auto]. rewrite E1,E2. field. auto. Qed.
End N.
