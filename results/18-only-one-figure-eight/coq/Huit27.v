(* Le huit entier : on deplie le douzieme par les symetries, et on obtient un mouvement defini pour tous les temps. Partie 1 : les deux renversements du temps. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Mono ProgH Huit3 Huit5 Huit11 Huit13 Huit14 Huit16 Huit22 Huit23. Import ListNotations. Open Scope R_scope.
Notation vec := (nat->R).
(* renversement a l'instant 0 : corps 1 et 2 echanges, demi-tour du plan *)
Definition AA (x:vec) : vec := fun i => match i with 0%nat => x 2%nat | 1%nat => x 3%nat | 2%nat => x 0%nat | 3%nat => x 1%nat | 4%nat => -(x 4%nat+x 6%nat) | 5%nat => -(x 5%nat+x 7%nat) | 6%nat => x 6%nat | 7%nat => x 7%nat | 8%nat => x 9%nat | 9%nat => x 8%nat | 10%nat => x 10%nat | _ => x 11%nat end.
Section Sy.
Variables al be la : R. Hypothesis N1 : al*al+la*(be*be) = 1.
Definition rx (u v:R) := al*u+la*(be*v). Definition ry (u v:R) := be*u-al*v.
(* renversement au sommet : corps 1 et 3 echanges, symetrie par rapport a l'axe *)
Definition CC (x:vec) : vec := fun i => match i with
 | 0%nat => rx (x 0%nat+x 2%nat) (x 1%nat+x 3%nat) | 1%nat => ry (x 0%nat+x 2%nat) (x 1%nat+x 3%nat) | 2%nat => -rx (x 2%nat) (x 3%nat) | 3%nat => -ry (x 2%nat) (x 3%nat)
 | 4%nat => -rx (x 4%nat) (x 5%nat) | 5%nat => -ry (x 4%nat) (x 5%nat) | 6%nat => rx (x 4%nat+x 6%nat) (x 5%nat+x 7%nat) | 7%nat => ry (x 4%nat+x 6%nat) (x 5%nat+x 7%nat)
 | 8%nat => x 10%nat | 9%nat => x 9%nat | 10%nat => x 8%nat | _ => x 11%nat end.
Definition LL (x:vec) := CC (AA x).
(* symetrie seule *)
Definition RR_ (x:vec) : vec := fun i => match i with
 | 0%nat => -rx (x 0%nat) (x 1%nat) | 1%nat => -ry (x 0%nat) (x 1%nat) | 2%nat => -rx (x 2%nat) (x 3%nat) | 3%nat => -ry (x 2%nat) (x 3%nat) | 4%nat => -rx (x 4%nat) (x 5%nat) | 5%nat => -ry (x 4%nat) (x 5%nat) | 6%nat => -rx (x 6%nat) (x 7%nat) | 7%nat => -ry (x 6%nat) (x 7%nat) | i => x i end.
Lemma rr1 u v : rx (rx u v) (ry u v) = u. Proof. unfold rx,ry. transitivity ((al*al+la*(be*be))*u). ring. rewrite N1. ring. Qed.
Lemma rr2 u v : ry (rx u v) (ry u v) = v. Proof. unfold rx,ry. transitivity ((al*al+la*(be*be))*v). ring. rewrite N1. ring. Qed.
Lemma rxl a b u v u' v' : rx (a*u+b*u') (a*v+b*v') = a*rx u v+b*rx u' v'. Proof. unfold rx. ring. Qed.
Lemma ryl a b u v u' v' : ry (a*u+b*u') (a*v+b*v') = a*ry u v+b*ry u' v'. Proof. unfold ry. ring. Qed.
Lemma prr u v u' v' : rx u v*rx u' v'+la*(ry u v*ry u' v') = u*u'+la*(v*v'). Proof. unfold rx,ry. transitivity ((al*al+la*(be*be))*(u*u'+la*(v*v'))). ring. rewrite N1. ring. Qed.
Lemma F_AA x i : (i<12)%nat -> Fh (AA x) i = -AA (Fh x) i. Proof. intro H. cas i 12%nat; try lia; unfold Fh,AA; ring. Qed.
Lemma F_CC x i : (i<12)%nat -> x 11%nat = la -> Fh (CC x) i = -CC (Fh x) i.
Proof. intros H E. cas i 12%nat; try lia; unfold Fh,CC; cbv zeta; rewrite ?E.
 1-8: unfold rx,ry; ring.
 - replace (-(rx (x 4%nat+x 6%nat) (x 5%nat+x 7%nat)--rx (x 4%nat) (x 5%nat))) with (-rx (2*x 4%nat+x 6%nat) (2*x 5%nat+x 7%nat)) by (unfold rx; ring).
   transitivity (-(x 10%nat^3*(rx (x 0%nat+x 2%nat) (x 1%nat+x 3%nat)*rx (2*x 4%nat+x 6%nat) (2*x 5%nat+x 7%nat)+la*(ry (x 0%nat+x 2%nat) (x 1%nat+x 3%nat)*ry (2*x 4%nat+x 6%nat) (2*x 5%nat+x 7%nat))))). unfold rx,ry. ring. rewrite prr. ring.
 - transitivity (-(x 9%nat^3*(rx (x 2%nat) (x 3%nat)*rx (x 4%nat+2*x 6%nat) (x 5%nat+2*x 7%nat)+la*(ry (x 2%nat) (x 3%nat)*ry (x 4%nat+2*x 6%nat) (x 5%nat+2*x 7%nat))))). unfold rx,ry. ring. rewrite prr. ring.
 - transitivity (x 8%nat^3*(rx (x 0%nat) (x 1%nat)*rx (x 6%nat-x 4%nat) (x 7%nat-x 5%nat)+la*(ry (x 0%nat) (x 1%nat)*ry (x 6%nat-x 4%nat) (x 7%nat-x 5%nat)))). unfold rx,ry. ring. rewrite prr. ring.
 - ring. Qed.
(* L repete trois fois est la symetrie, et six fois rien du tout *)
Lemma L3 x : eg12 (LL (LL (LL x))) (RR_ x).
Proof. intros i Hi. assert (N2: la*(be*be) = 1-al*al) by lra. unfold LL,CC,AA,RR_. cas i 12%nat; try lia; unfold rx,ry; try reflexivity; ring [N2]. Qed.
Lemma R2 x : eg12 (RR_ (RR_ x)) x.
Proof. intros i Hi. assert (N2: la*(be*be) = 1-al*al) by lra. unfold RR_. cas i 12%nat; try lia; unfold rx,ry; try reflexivity; ring [N2]. Qed.
Lemma AA_ext x x' : eg12 x x' -> eg12 (AA x) (AA x'). Proof. intros H i Hi. unfold eg12 in H. unfold AA. cas i 12%nat; try lia; rewrite ?H by lia; reflexivity. Qed.
Lemma CC_ext x x' : eg12 x x' -> eg12 (CC x) (CC x'). Proof. intros H i Hi. unfold eg12 in H. unfold CC. cas i 12%nat; try lia; rewrite ?H by lia; reflexivity. Qed.
Lemma LL_ext x x' : eg12 x x' -> eg12 (LL x) (LL x'). Proof. intro H. unfold LL. now apply CC_ext,AA_ext. Qed.
Lemma RR_ext x x' : eg12 x x' -> eg12 (RR_ x) (RR_ x'). Proof. intros H i Hi. unfold eg12 in H. unfold RR_. cas i 12%nat; try lia; rewrite ?H by lia; reflexivity. Qed.
Lemma AA2 x : eg12 (AA (AA x)) x. Proof. intros i Hi. unfold AA. cas i 12%nat; try lia; ring. Qed.
Lemma CC2 x : eg12 (CC (CC x)) x. Proof. intros i Hi. assert (N2: la*(be*be) = 1-al*al) by lra. unfold CC. cas i 12%nat; try lia; unfold rx,ry; try reflexivity; ring [N2]. Qed.
(* une application lineaire renverse ou conserve les solutions *)
Lemma sol_AA z A B s : solF z A B -> solF (fun t => AA (z (s-t))) (s-B) (s-A).
Proof. intros S t Ht i Hi. rewrite F_AA by auto. assert (D: forall j, (j<12)%nat -> is_derive (fun t => z (s-t) j) t (-Fh (z (s-t)) j)). { intros j Hj. eapply dval. apply (is_derive_comp (fun u => z u j) (fun t => s-t) t (Fh (z (s-t)) j) (-1)). apply S; [lra|exact Hj]. auto_derive; auto; ring. change (scal (-1) (Fh (z (s-t)) j)) with (-1*Fh (z (s-t)) j). ring. }
 unfold AA. cas i 12%nat; try lia; try (apply D; lia); (eapply dval; [apply dopp,dadd; apply D; lia|ring]). Qed.
Lemma sol_CC z A B s : solF z A B -> (forall t, A<t<B -> z t 11%nat = la) -> solF (fun t => CC (z (s-t))) (s-B) (s-A).
Proof. intros S El t Ht i Hi. rewrite F_CC by (auto; apply El; lra). assert (D: forall j, (j<12)%nat -> is_derive (fun t => z (s-t) j) t (-Fh (z (s-t)) j)). { intros j Hj. eapply dval. apply (is_derive_comp (fun u => z u j) (fun t => s-t) t (Fh (z (s-t)) j) (-1)). apply S; [lra|exact Hj]. auto_derive; auto; ring. change (scal (-1) (Fh (z (s-t)) j)) with (-1*Fh (z (s-t)) j). ring. }
 assert (Dx: forall f g a b, is_derive f t a -> is_derive g t b -> is_derive (fun t => rx (f t) (g t)) t (rx a b)) by (intros f g a b Df Dg; unfold rx; apply dadd; [now apply dsca|now apply dsca,dsca]).
 assert (Dy: forall f g a b, is_derive f t a -> is_derive g t b -> is_derive (fun t => ry (f t) (g t)) t (ry a b)) by (intros f g a b Df Dg; unfold ry; apply dsub; now apply dsca).
 unfold CC. cas i 12%nat; try lia; try (apply D; lia).
 - eapply dval. apply Dx; apply dadd; apply D; lia. unfold rx. ring.
 - eapply dval. apply Dy; apply dadd; apply D; lia. unfold ry. ring.
 - eapply dval. apply dopp,Dx; apply D; lia. unfold rx. ring.
 - eapply dval. apply dopp,Dy; apply D; lia. unfold ry. ring.
 - eapply dval. apply dopp,Dx; apply D; lia. unfold rx. ring.
 - eapply dval. apply dopp,Dy; apply D; lia. unfold ry. ring.
 - eapply dval. apply Dx; apply dadd; apply D; lia. unfold rx. ring.
 - eapply dval. apply Dy; apply dadd; apply D; lia. unfold ry. ring. Qed.
Lemma sol_LL z A B s : solF z A B -> (forall t, A<t<B -> z t 11%nat = la) -> solF (fun t => LL (z (t-s))) (A+s) (B+s).
Proof. intros S El. pose proof (sol_AA z A B 0 S) as S1. assert (E1: forall t, 0-B<t<0-A -> AA (z (0-t)) 11%nat = la) by (intros t Ht; change (z (0-t) 11%nat = la); apply El; lra). pose proof (sol_CC _ _ _ s S1 E1) as S2. intros t Ht i Hi. pose proof (S2 t ltac:(lra) i Hi) as Q. cbv beta in Q.
 apply (is_derive_ext (fun t => CC (AA (z (0-(s-t)))) i)). intro u. replace (0-(s-u)) with (u-s) by ring. reflexivity. replace (0-(s-t)) with (t-s) in Q by ring. exact Q. Qed.
End Sy.
