(* Lien entre les controles numeriques et les reels. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Long2 Geo2 Nomb2 Orb2 Red2 Stab2 Exist2. Import ListNotations. Open Scope R_scope.
Lemma pos_ok x b : inb x b -> posB b = true -> 0<x.
Proof. intros H P. apply q_lt0 in P as [P _]. apply inb_r in H. apply Rabs_le_between in H. unfold q in *. rewrite BigZ.spec_sub,minus_IZR in P. unfold Rdiv in *. lra. Qed.
Lemma signes_ok s0 sF p pT (D:mat) : wf s0 -> wf sF -> dedans s0 p -> dedans sF pT -> (forall i j, (i<8)%nat -> (j<8)%nat -> Rabs (D i j-mB sF i j)<=q (rD sF)) -> stable s0 sF = true -> signes (eE (full p) (full pT) D).
Proof. intros W0 WF H0 HF HD H. unfold stable in H. destruct (complet (boite s0)) as [X0|] eqn:E0; [|discriminate]. destruct (complet (boite sF)) as [XT|] eqn:ET; [|discriminate]. rewrite !andb_true_iff in H. destruct H as [[[[_ L0] LT] Bo] Po]. apply Nat.eqb_eq in L0,LT.
 destruct (complet_ok p _ _ (boite_ok s0 W0 p H0) L0 E0) as [_ [_ I0]]. destruct (complet_ok pT _ _ (boite_ok sF WF pT HF) LT ET) as [_ [_ IT]].
 assert (En: forall k, (k<86)%nat -> inb (eE (full p) (full pT) D k) (envB X0 XT sF k)). { intros k Hk. unfold eE,envB. destruct (Nat.ltb_spec k 11). apply I0; auto. destruct (Nat.ltb_spec k 22). apply IT; lia. apply mk_r. apply HD. apply Nat.div_lt_upper_bound; lia. apply Nat.mod_upper_bound; lia. }
 intros k Hk. assert (I: In (nth k sgnes (Va 0)) sgnes) by (apply nth_In; exact Hk). rewrite forallb_forall in Bo,Po. apply (pos_ok _ (eB (envB X0 XT sF) (nth k sgnes (Va 0)))); [|now apply Po]. apply (eB_ok _ _ 86); auto. Qed.
