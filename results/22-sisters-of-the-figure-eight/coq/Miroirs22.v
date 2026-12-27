(* Le bloc de la lettre 3, repete aussi longtemps qu'on veut, puis la recette de l'echange : les deux ne se ressemblent pas longtemps. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Real9 Atlas9 Miroir10 Boucle10 Reseau10 Reduit10 Reduit11 Tour11 Figures11 Mots11 ReseauJ Glisse ReseauG Periode.
Import ListNotations.
Definition trou (p:et3) : nat := match p with (2,3,1)%nat | (3,2,1)%nat => 674%nat | _ => 673%nat end.
Definition essai (p:et3) : bool := let x := VE_ p in Nat.ltb (trou p) (length x) && negb (Nat.eqb (nth (trou p) x 0%nat) (nth (trou p) (V_ 3++x) 0%nat)).
Lemma essais : forallb essai [(1,2,3);(3,2,1);(1,3,2);(2,3,1);(3,1,2);(2,1,3)]%nat = true. Proof. vm_compute. reflexivity. Qed.
Lemma trou_ok p : six p -> (trou p<length (VE_ p))%nat /\ nth (trou p) (VE_ p) 0%nat<>nth (trou p) (V_ 3++VE_ p) 0%nat.
Proof. intro S. pose proof (proj1 (forallb_forall _ _) essais p S) as h. unfold essai in h. cbv zeta in h. apply andb_prop in h. destruct h as [a b]. split. now apply Nat.ltb_lt. apply Nat.eqb_neq. now destruct (Nat.eqb (nth (trou p) (VE_ p) 0%nat) (nth (trou p) (V_ 3++VE_ p) 0%nat)). Qed.
Lemma V3_len : length (V_ 3) = 537%nat. Proof. vm_compute. reflexivity. Qed.
Definition troisfois (m:nat) : list nat := rep m [3;3]%nat.
Lemma tf_len m : Nat.even (length (troisfois m)) = true. Proof. unfold troisfois. rewrite rep_len. simpl length. apply Nat.even_spec. exists m. lia. Qed.
Lemma tf_in m a : In a (troisfois m) -> a = 3%nat. Proof. unfold troisfois. induction m as [|m IH]; simpl; intuition. Qed.
Lemma tf_mots m : concat (map V_ (troisfois m)) = rep (2*m) (V_ 3).
Proof. unfold troisfois. induction m as [|m IH]. reflexivity. replace (2*S m)%nat with (S (S (2*m))) by lia. cbn [rep app map concat]. now rewrite IH. Qed.
Lemma tf_rl u m : rl (u++troisfois m) u.
Proof. unfold troisfois. induction m as [|m IH]; cbn [rep]. rewrite app_nil_r. constructor. cbn [app]. now constructor. Qed.
Lemma ecrit_tf u m p : ecrit (u++troisfois m) p = concat (map V_ u)++rep (2*m) (V_ 3)++VE_ p. Proof. unfold ecrit. rewrite map_app,concat_app,tf_mots. now rewrite app_assoc. Qed.
Open Scope R_scope.
Theorem miroirs_longs : forall (u:list nat) (p:et3) (m:nat), six p -> Nat.even (length u) = negb (paire p) -> (forall a, In a u -> a = 1%nat \/ a = 2%nat \/ a = 3%nat) ->
 exists (q:mouvement) (P:R) (v:list nat) (tau:Z->R) (e:Z->nat), mouvj 0 q /\ 0<P /\ glisse q P (sg3 p) /\
 (forall l, tau l+tm9<=tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat (length v))%Z = tau l+P) /\ (forall l, type (e l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ e l = k) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\
 (forall l, e (l+Z.of_nat (length v))%Z = sg3 p (e l)) /\ (forall i, (i<length v)%nat -> e (Z.of_nat i) = nth i v 0%nat) /\ se_reduit_p (sg3 p) v u /\
 (forall g, (1<=g)%nat -> (forall l, e (l+Z.of_nat g)%Z = e l) -> (m<=g)%nat).
Proof. intros u p m S E H. set (u' := u++troisfois (Datatypes.S m)).
 assert (E': Nat.even (length u') = negb (paire p)) by (unfold u'; rewrite app_length,Nat.even_add,tf_len,E; now destruct (paire p)).
 assert (H': forall a, In a u' -> a = 1%nat \/ a = 2%nat \/ a = 3%nat) by (intros a Ha; apply in_app_or in Ha; destruct Ha as [Ha|Ha]; [exact (H a Ha)|right; right; exact (tf_in _ _ Ha)]).
 destruct (tresses_miroir u' p S E' H') as [q [P [tau [e [G1 [G2 [G3 [G4 [G5 [G6 [G7 [G8 [G9 [G10 G11]]]]]]]]]]]]]].
 exists q,P,(ecrit u' p),tau,e. repeat (split; [assumption|]). split. eapply srp_trans. exact G11. apply rl_srp,tf_rl.
 intros g g1 Hg. destruct (trou_ok p S) as [t1 t2]. unfold u' in G10. rewrite ecrit_tf in G10. replace (2*Datatypes.S m)%nat with (Datatypes.S (2*m+1)) in G10 by lia.
 pose proof (pas_de_periode e (concat (map V_ u)) (V_ 3) (VE_ p) (2*m+1) (trou p) G10 t1 t2 g g1 Hg) as K. rewrite V3_len in K. lia. Qed.
