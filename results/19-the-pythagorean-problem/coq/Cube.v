(* Un troncon controle par le calcul : tout mouvement parti du premier cube arrive dans le second, sans collision. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Base Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Long2. Import ListNotations. Open Scope R_scope.
Definition cube (c:list BigZ.t) (Y:BigZ.t) (x:vec) := forall i, (i<8)%nat -> Rabs (x i-q (nz i c))<=q Y.
Definition CI := cC (prepare [] I8 0 0 0).
Lemma CI_ok : eqm CI I8 = true. Proof. vm_compute. reflexivity. Qed.
Lemma cC_dep c Y : cC (depart c Y) = CI. Proof. reflexivity. Qed.
Lemma I8_ok i j : (i<8)%nat -> (j<8)%nat -> BR I8 i j = if Nat.eqb i j then 1 else 0.
Proof. intros Hi Hj. unfold BR. cas i 8%nat; try lia; cas j 8%nat; try lia; first [exact q_Un|exact q_0]. Qed.
Lemma cube_dedans c Y x : cube c Y x -> dedans (depart c Y) x.
Proof. intros H i Hi. rewrite (ap_ext _ (fun i j => if Nat.eqb i j then 1 else 0) _ (fun k => x k-vc (depart c Y) k)); auto. rewrite ap_I by auto. apply H; auto. intros j Hj. unfold mC. rewrite cC_dep,(eqm_ok _ _ CI_ok). now apply I8_ok. Qed.
Lemma dedans_cube u c Y x : wf u -> relie u c Y = true -> dedans u x -> cube c Y x.
Proof. intros W H D i Hi. unfold relie in H. apply andb_true_iff in H as [_ H]. rewrite forallb_forall in H. specialize (H i ltac:(apply in_seq; lia)). apply q_leb in H. rewrite q_add,q_abs in H.
 destruct (w1 u W) as [_ [_ [_ [_ [Y0 _]]]]]. destruct (decomp u W (fun k => x k-vc u k) (q (cY u)) Y0 D) as [B _]. specialize (B i Hi). cbv beta in B. rewrite q_2 in H. pose proof (q_mulu (cn u) (cY u)) as M.
 assert (E: q (nz i (cc u)-nz i c)%bigZ = vc u i-q (nz i c)). { unfold vc,q. rewrite BigZ.spec_sub,minus_IZR. unfold Rdiv. ring. } rewrite E in H.
 replace (x i-q (nz i c)) with ((x i-vc u i)+(vc u i-q (nz i c))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Theorem segm_ok K l c Y c' Y' : segm K l c Y c' Y' = true -> l<>[] -> forall x, cube c Y x -> net x /\ net (flot l x) /\ arcB (full x) (duree l) (full (flot l x)) /\ cube c' Y' (flot l x).
Proof. intros H N x Hx. destruct l as [|a l]; [congruence|]. unfold segm in H. cbv zeta in H. apply andb_true_iff in H as [B H]. destruct (chaine K (a::l) (depart c Y)) as [u|] eqn:E; [|discriminate].
 assert (W: wf (depart c Y)) by now apply wf_prep. destruct (chaine_ok K l a _ u W E) as [[M _] Wu]. destruct (M x (cube_dedans c Y x Hx)) as [n1 [n2 [a1 [d1 _]]]]. split; auto. split; auto. split; auto. exact (dedans_cube u c' Y' _ Wu H d1). Qed.
