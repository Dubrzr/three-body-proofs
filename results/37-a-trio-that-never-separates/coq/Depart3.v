(* Les departs : quatre nombres e0, e1 (position de l'etoile 3) et e2, e3 (vitesses), sans rotation, distance des etoiles 1 et 2 stationnaire. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pas3b Pas3ok Chaine3 Fin3 Boj Serie Alg Subst Subst2 An Germ. Import ListNotations. Open Scope R_scope.
Definition depE (p E:vec) : vec := fun i => match i with
 | 0%nat => p 0%nat+E 0%nat | 1%nat => p 1%nat+E 1%nat | 2%nat => p 2%nat | 3%nat => 0
 | 4%nat => (15*(p 0%nat+E 0%nat)+23*p 2%nat)*E 2%nat | 5%nat => (15*(p 0%nat+E 0%nat)+23*p 2%nat)*E 3%nat
 | 6%nat => 0 | 7%nat => 25*(p 1%nat+E 1%nat)*E 2%nat-(25*(p 0%nat+E 0%nat)+15*p 2%nat)*E 3%nat | _ => 0 end.
Definition m0 (i j:nat) : R := IZR (nth j (nth i M0 []) 0%Z)/2^50.
Definition Eo (X:vec) : vec := fun i => m0 i 0%nat*X 0%nat+m0 i 1%nat*X 1%nat+m0 i 2%nat*X 2%nat+m0 i 3%nat*X 3%nat.
Definition st (p X:vec) : vec := depE p (Eo X).
Lemma dep_L p E : Lq (depE p E) = 0. Proof. unfold Lq,depE,X1,Y1,U1,V1. ring. Qed.
Lemma dep_s p E : depE p E 2%nat*depE p E 6%nat+depE p E 3%nat*depE p E 7%nat = 0. Proof. unfold depE. ring. Qed.
Definition X1v (p E:vec) : vec := fun i => match i with 0%nat => E 0%nat | 1%nat => E 1%nat | 4%nat => (15*p 0%nat+23*p 2%nat)*E 2%nat | 5%nat => (15*p 0%nat+23*p 2%nat)*E 3%nat | 7%nat => 25*p 1%nat*E 2%nat-(25*p 0%nat+15*p 2%nat)*E 3%nat | _ => 0 end.
Definition X2v (E:vec) : vec := fun i => match i with 4%nat => 15*(E 0%nat*E 2%nat) | 5%nat => 15*(E 0%nat*E 3%nat) | 7%nat => 25*(E 1%nat*E 2%nat-E 0%nat*E 3%nat) | _ => 0 end.
Lemma dep_ray p E s i : p 3%nat = 0 -> (forall i, (4<=i<8)%nat -> p i = 0) -> (i<8)%nat -> depE p (fun l => s*E l) i = p i+s*(X1v p E i+s*(X2v E i+s*0)).
Proof. intros H3 H Hi. pose proof (H 4%nat ltac:(lia)) as h4. pose proof (H 5%nat ltac:(lia)) as h5. pose proof (H 6%nat ltac:(lia)) as h6. pose proof (H 7%nat ltac:(lia)) as h7. cas i 8%nat; try lia; unfold depE,X1v,X2v; rewrite ?H3,?h4,?h5,?h6,?h7; ring. Qed.
Lemma dep_J3 p E : p 3%nat = 0 -> (forall i, (4<=i<8)%nat -> p i = 0) -> forall i, (i<8)%nat -> J3 (fun s => depE p (fun l => s*E l) i) (e8J p (X1v p E) (X2v E) o_ i).
Proof. intros H3 H i Hi. apply (J3_ext' (fun s => jv s (e8J p (X1v p E) (X2v E) o_ i))). intro s. rewrite dep_ray by auto. unfold jv,e8J,o_. cbn [j0 j1 j2 j3]. ring. apply J3_self. Qed.
Lemma okV_ini s X V : wf s -> length V = 8%nat -> (forall i, (i<8)%nat -> inb (X i) (nb i V)) -> okV s X (map (fun l => dot P Sc l V) (exm (cC s))) (maxv (map (fun l => dot P Sc l V) (exm (cC s)))).
Proof. intros W LV HV. set (l := map (fun r => dot P Sc r V) (exm (cC s))). pose proof (EC s W) as [LC RC]. assert (Ll: length l = 8%nat) by (unfold l; rewrite map_length; exact LC).
 assert (Hl: forall i, (i<8)%nat -> inb (ap (mC s) X i) (nb i l)). { intros i Hi. unfold l,nb. rewrite (nth_indep _ b0 (dot P Sc [] V)) by (rewrite map_length; lia). rewrite (map_nth (fun r => dot P Sc r V)). apply dot8. now apply RC. now apply rowE_mk. }
 destruct (maxv_ok l (ap (mC s) X) Ll Hl) as [m0' Hm]. exists (ap (mC s) X). split; [|split]; auto. split; auto. split; auto. intros i Hi. rewrite Rminus_diag,Rabs_R0. apply Rmult_le_pos; auto. destruct (w1 s W) as [_ [_ [_ [_ [_ [z0 _]]]]]]. exact z0. Qed.
Lemma okV_z s : wf s -> okV s o_ z8 0%bigZ.
Proof. intro W. exists o_. split; [|split]; [|reflexivity|intros i Hi; now apply z8_ok]. rewrite q_0. split; [lra|split]. intros i Hi. unfold o_. rewrite Rabs_R0. lra.
 intros i Hi. rewrite Rmult_0_r. unfold ap,o_. cbn [som]. match goal with |- Rabs ?x<=_ => replace x with 0 by ring end. rewrite Rabs_R0. lra. Qed.
Lemma q_shl350 z : q (BigZ.shiftl (BigZ.of_Z z) 350) = IZR z/2^50.
Proof. unfold q. rewrite BigZ.spec_shiftl. rewrite BigZ.spec_of_Z. change (zz 350%bigZ) with 350%Z. rewrite Z.shiftl_mul_pow2,mult_IZR by lia. replace (Num.un P) with (IZR (2^350)*IZR (2^50)). 2: { rewrite <- mult_IZR. unfold Num.un. apply (f_equal IZR). vm_compute. reflexivity. }
 assert (U: IZR (2^350)<>0) by (apply not_0_IZR; discriminate). replace (2^50) with (IZR (2^50)) by (rewrite (pow_IZR 2 50); reflexivity). assert (U': IZR (2^50)<>0) by (apply not_0_IZR; discriminate). revert U U'. generalize (IZR (2^350)). generalize (IZR (2^50)). intros u w. intros. field. auto. Qed.
Definition dv (d:list Z) : vec := fun l => IZR (nth l d 0%Z).
Lemma vect_ok a b c e i : (i<4)%nat -> q (nz i (vect [a;b;c;e])) = Eo (dv [a;b;c;e]) i.
Proof. intro H. unfold Eo,m0,dv. cas i 4%nat; try lia; unfold vect,M0; cbn [map nz nth combine fold_right fst snd]; rewrite q_shl350,!plus_IZR,!mult_IZR; unfold Rdiv; ring. Qed.
Theorem ini_ok s p a b c e : wf s -> dedans s p -> let E := Eo (dv [a;b;c;e]) in okD s (ini s (vect [a;b;c;e])) (X1v p E) (X2v E) o_.
Proof. intros W Dp E. pose proof (boite_ok s W p Dp) as Bp. assert (Be: forall i, (i<4)%nat -> inb (E i) (ex (nz i (vect [a;b;c;e])))). { intros i Hi. eapply inb_eq; [|apply ex_ok]. now apply vect_ok. }
 pose proof (Bp 0%nat ltac:(lia)) as h0. pose proof (Bp 1%nat ltac:(lia)) as h1. pose proof (Bp 2%nat ltac:(lia)) as h2. pose proof (Be 0%nat ltac:(lia)) as e0. pose proof (Be 1%nat ltac:(lia)) as e1. pose proof (Be 2%nat ltac:(lia)) as e2. pose proof (Be 3%nat ltac:(lia)) as e3.
 pose proof (b_plus _ _ _ _ (b_fab 15 _ _ h0) (b_fab 23 _ _ h2)) as k. unfold ini. cbv zeta. split; [|split]; cbn [dw1 dn1 dw2 dn2 dw3 dn3].
 - apply okV_ini; auto. intros i Hi. cas i 8%nat; try lia; unfold X1v; cbn [nb nth]; try exact (i_0 P Sc); auto. now apply b_mul. now apply b_mul. apply b_moins. apply b_mul; auto. now apply b_fab. apply b_mul; auto. apply b_plus; now apply b_fab.
 - apply okV_ini; auto. intros i Hi. cas i 8%nat; try lia; unfold X2v; cbn [nb nth]; try exact (i_0 P Sc). apply b_fab. now apply b_mul. apply b_fab. now apply b_mul. apply b_fab. apply b_moins; now apply b_mul.
 - now apply okV_z. Qed.
