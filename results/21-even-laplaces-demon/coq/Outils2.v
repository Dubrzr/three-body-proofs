(* Compacite sans choix ; intervalles a bornes rationnelles ; choix dans un ensemble denombrable. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical ConstructiveEpsilon Cantor. From Coquelicot Require Import Coquelicot. Import ListNotations. Open Scope R_scope.
Lemma compacite (K:nat->R->Prop) a b : (forall k, exists s, K k s) -> (forall k s, K (S k) s -> K k s) -> (forall k s, K k s -> a<=s<=b) -> (forall k s, (forall e, 0<e -> exists s', K k s' /\ Rabs (s'-s)<e) -> K k s) -> exists s, forall k, K k s.
Proof. intros Ne De Bo Cl. assert (Dj: forall j k s, (k<=j)%nat -> K j s -> K k s) by (induction j as [|j IH]; intros k s L H; [now replace k with 0%nat by lia|]; destruct (Nat.eq_dec k (S j)) as [->|n]; auto; apply IH; [lia|now apply De]).
 set (U := fun x => forall k, exists s, K k s /\ x<=s). destruct (completeness U) as [s [Us Ls]]. exists b. intros x Hx. destruct (Hx 0%nat) as [y [Ky Hy]]. pose proof (Bo _ _ Ky). lra. exists a. intro k. destruct (Ne k) as [y Ky]. exists y. split; auto. now apply (Bo k).
 exists s. intro k. apply Cl. intros e e0. assert (A: exists x, U x /\ s-e<x). { apply NNPP. intro N. assert (s<=s-e); [|lra]. apply Ls. intros x Hx. apply Rnot_lt_le. intro G. apply N. now exists x. } destruct A as [x [Ux Hx]].
 assert (B: ~U (s+e)) by (intro G; pose proof (Us _ G); lra). apply not_all_ex_not in B as [k0 B]. destruct (Ux (Nat.max k k0)) as [y [Ky Hy]]. exists y. split. apply (Dj (Nat.max k k0)); auto. lia.
 assert (y<s+e). { apply Rnot_le_lt. intro G. apply B. exists y. split; auto. apply (Dj (Nat.max k k0)); auto. lia. } apply Rabs_def1; lra. Qed.
(* le tiers exclu, sous une forme qui permet de choisir *)
Lemma decide (P:Prop) : {P}+{~P}. Proof. destruct (EM_dec P) as [H|H]. left. now apply NNPP. now right. Qed.
Lemma choisit (P:nat->Prop) : (exists n, P n) -> {n | P n}. Proof. intro H. apply constructive_indefinite_ground_description_nat; auto. intro n. apply decide. Qed.
(* les bornes rationnelles *)
Definition gau (c:nat) : R := let (i,q) := of_nat c in let (j,d) := of_nat q in INR i/INR (S d). Definition dro (c:nat) : R := let (i,q) := of_nat c in let (j,d) := of_nat q in INR j/INR (S d).
Lemma dense x y : 0<=x -> x<y -> exists i d, x<INR i/INR (S d)<y.
Proof. intros X L. destruct (nfloor_ex (/(y-x))) as [d [_ Hd]]. apply Rlt_le,Rinv_0_lt_compat. lra. set (D := INR (S d)). assert (D1: /(y-x)<D) by (unfold D; rewrite S_INR; lra). assert (D0: 0<D) by (unfold D; apply lt_0_INR; lia). assert (E: 1<D*(y-x)). { apply Rmult_lt_reg_l with (/(y-x)). apply Rinv_0_lt_compat; lra. replace (/(y-x)*(D*(y-x))) with D by (field; lra). lra. }
 destruct (nfloor_ex (x*D)) as [i [I1 I2]]. apply Rmult_le_pos; lra. exists (S i),d. fold D. split; apply Rmult_lt_reg_r with D; auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l,Rmult_1_r,?S_INR by lra. lra. nra. Qed.
Lemma code x a b y : 0<=x -> x<a -> a<=b -> b<y -> exists c, x<gau c<a /\ b<dro c<y.
Proof. intros X L1 L2 L3. destruct (dense x a X L1) as [i [d Hi]]. destruct (dense b y ltac:(lra) L3) as [j [d' Hj]]. exists (to_nat ((i*S d')%nat,to_nat ((j*S d)%nat,(S d*S d'-1)%nat))). unfold gau,dro. rewrite !cancel_of_to. replace (S (S d*S d'-1)) with (S d*S d')%nat by nia. rewrite !mult_INR. assert (P1: 0<INR (S d)) by (apply lt_0_INR; lia). assert (P2: 0<INR (S d')) by (apply lt_0_INR; lia).
 replace (INR i*INR (S d')/(INR (S d)*INR (S d'))) with (INR i/INR (S d)) by (field; lra). replace (INR j*INR (S d)/(INR (S d)*INR (S d'))) with (INR j/INR (S d')) by (field; lra). split; lra. Qed.
(* on agrandit un peu un segment sans rencontrer une liste finie de points *)
Lemma marge Z : forall x a b y, x<a -> a<=b -> b<y -> (forall z, In z Z -> ~(a<=z<=b)) -> exists x' y', x<=x'<a /\ b<y'<=y /\ forall z, In z Z -> ~(x'<=z<=y').
Proof. induction Z as [|z Z IH]; intros x a b y L1 L2 L3 N. exists x,y. split. lra. split. lra. intros z []. destruct (IH x a b y L1 L2 L3 ltac:(intros; apply N; now right)) as [x' [y' [H1 [H2 H3]]]]. pose proof (N z (or_introl eq_refl)) as Nz. destruct (Rlt_dec z a) as [La|La].
 - exists (Rmax x' ((z+a)/2)),y'. pose proof (Rmax_l x' ((z+a)/2)). pose proof (Rmax_r x' ((z+a)/2)). split. split. lra. apply Rmax_lub_lt; lra. split. lra. intros u [<-|Hu]. lra. intro G. apply (H3 u Hu). lra.
 - assert (Lb: b<z) by (apply Rnot_le_lt; intro G; apply Nz; lra). exists x',(Rmin y' ((z+b)/2)). pose proof (Rmin_l y' ((z+b)/2)). pose proof (Rmin_r y' ((z+b)/2)). split. lra. split. split. apply Rmin_glb_lt; lra. lra. intros u [<-|Hu]. lra. intro G. apply (H3 u Hu). lra. Qed.
