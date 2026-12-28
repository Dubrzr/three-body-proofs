(* Resultat XXXV. Deux chaines de vols dont les maillons sont les memes pres d'un endroit sont presque egales a cet endroit. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Point6 Boucle10.
Import ListNotations. Open Scope R_scope.
Notation nx := (fun l => l+1)%Z.
Definition emb (tm:R) (A:Z->lien) := forall l, maillon tm (lk (A l)) (lg (A l)) (lg (A (l+1)%Z)) (lN (A l)) (lT (A l)).
Section D.
Variables (tm:R)(A A':Z->lien). Hypotheses (HA:emb tm A)(HA':emb tm A').
Variables (z z':Z->v4)(s s':Z->R). Hypotheses (S:solch Z nx (fun l => lN (A l)) z s)(S':solch Z nx (fun l => lN (A' l)) z' s').
Variable R0:nat. Hypothesis same : forall l, (-Z.of_nat R0<=l<=Z.of_nat R0)%Z -> A l = A' l.
Definition pr (n:nat) (l:Z) := (forall i, Rabs (z l i-z' l i)<=2*(63/64)^n) /\ Rabs (s l-s' l)<=2*(63/64)^n.
Lemma deux_a_deux n : (n<=R0)%nat -> forall l, (-Z.of_nat (R0-n)<=l<=Z.of_nat (R0-n))%Z -> pr n l.
Proof. induction n as [|n IH]; intros Hn l Hl.
 - assert (Q: forall a b, Rabs a<=1 -> Rabs b<=1 -> Rabs (a-b)<=2*(63/64)^0). { intros a b Ha Hb. simpl. pose proof (Rabs_triang a (-b)) as t. rewrite Rabs_Ropp in t. unfold Rminus. lra. }
   split. intro i. apply Q. apply S. apply S'. apply Q. apply S. apply S'.
 - specialize (IH ltac:(lia)). set (q := 2*(63/64)^n) in *. assert (q0: 0<=q) by (unfold q; apply Rmult_le_pos; [lra|apply pow_le; lra]).
   (* un maillon commun rapproche ce qui le touche *)
   assert (P: forall l i, (-Z.of_nat (R0-n)<=l)%Z -> (l+1<=Z.of_nat (R0-n))%Z -> Rabs (own (z l) (z (l+1)%Z) (s l) i-own (z' l) (z' (l+1)%Z) (s' l) i)<=63/64*q).
   { intros m i H1 H2. rewrite <- (s_f _ _ _ _ _ S m i),<- (s_f _ _ _ _ _ S' m i). cbv beta. rewrite <- (same m) by lia. destruct (HA m) as [[L _] _]. destruct (IH m ltac:(lia)) as [a1 a2]. destruct (IH (m+1)%Z ltac:(lia)) as [b1 _].
     apply L; auto; try apply S; try apply S'. }
   unfold pr. replace (2*(63/64)^Datatypes.S n) with (63/64*q) by (unfold q; simpl; ring).
   assert (P1: forall i, Rabs (own (z l) (z (l+1)%Z) (s l) i-own (z' l) (z' (l+1)%Z) (s' l) i)<=63/64*q) by (intro i; apply P; lia).
   assert (P2: forall i, Rabs (own (z (l-1)%Z) (z l) (s (l-1)%Z) i-own (z' (l-1)%Z) (z' l) (s' (l-1)%Z) i)<=63/64*q). { intro i. pose proof (P (l-1)%Z i ltac:(lia) ltac:(lia)) as p. replace (l-1+1)%Z with l in p by lia. exact p. }
   split. intros [| | |]. exact (P1 F1). exact (P1 F2). exact (P2 F3). exact (P2 F4). exact (P1 F5). Qed.
End D.
