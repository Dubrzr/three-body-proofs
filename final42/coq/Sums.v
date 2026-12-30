(* When the suns collide, the angular momentum of a star which dances q3 or q4 may be positive, but it is smaller than the one,
   negative, of a star which waits on K. So the sum over at least two stars of equal masses, of which one at most dances, is negative. *)
From Coq Require Import Reals ZArith Lra Lia List Bool. From Bignums Require Import BigZ.
Require Import Num Prog Calc Cartes Etape Lien LienOk LienOk2 Controle ControleOk ControleOk2 Reseau Noeuds Theoreme.
Import ListNotations. Local Open Scope R_scope.
(* angular momentum q x u of the point of coordinates x in the node F *)
Definition moment (F:repere) (x:nat->R) := pt F x 0*pt F x 3-pt F x 1*pt F x 2.
Lemma moment_ok F x : length (rB F) = 4%nat -> boite 24 4 x -> inb (moment F x) (Lb F).
Proof. intros L B. assert (HK:(0<=zz 24)%Z) by (vm_compute; discriminate). unfold moment,Lb. apply moins_ok; apply (mul_ok P Sc HS HP); now apply gr_ok. Qed.
Theorem sums : forall F, In F [n_b2_53;n_b4_55] -> forall x y, boite 24 4 x -> boite 24 4 y ->
 0 < moment F x /\ moment n_hub_4 y < 0 /\ moment F x+moment n_hub_4 y < 0.
Proof.
 assert (E:forallb (fun F => (Nat.eqb (length (rB F)) 4 && pos_ (Lb F) && neg_ (plus Sc (Lb F) (Lb n_hub_4)))%bool) [n_b2_53;n_b4_55] = true) by (vm_compute; reflexivity).
 assert (E0:(Nat.eqb (length (rB n_hub_4)) 4 && neg_ (Lb n_hub_4))%bool = true) by (vm_compute; reflexivity).
 apply andb_prop in E0. destruct E0 as [L0 N0]. apply Nat.eqb_eq in L0. rewrite forallb_forall in E. intros F HF x y Bx By. specialize (E F HF).
 apply andb_prop in E. destruct E as [E N]. apply andb_prop in E. destruct E as [L1 N1]. apply Nat.eqb_eq in L1.
 pose proof (moment_ok F x L1 Bx) as M1. pose proof (moment_ok n_hub_4 y L0 By) as M0. split; [|split].
 - exact (pos_ok _ _ M1 N1). - exact (neg_ok _ _ M0 N0). - refine (neg_ok _ _ _ N). apply (plus_ok P Sc HS HP); assumption.
Qed.
Print Assumptions sums.
