(* Transformations lineaires des solutions : echelle, echange de 1 et 2, signe de la lettre 3, variables reduites. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Ech Red Zeros Bloc7 Evt. Require Ham. Import ListNotations. Open Scope R_scope.
Section T.
Variables (ka:nat->R)(pi:nat->nat)(c:R)(sg:nat->nat)(e6 e7:R).
Definition ph (y:vec) : vec := fun i => ka i*y (pi i).
Hypothesis c0 : 0<c. Hypothesis pi9 : forall i, (i<9)%nat -> (pi i<9)%nat.
Hypothesis Fph : forall y, y 6%nat = e6 -> y 7%nat = e7 -> forall i, (i<9)%nat -> F (ph y) i = ka i*F y (pi i)/c.
Hypothesis kq : forall q, (q<3)%nat -> ka (2*q)%nat<>0 /\ pi (2*q)%nat = (2*sg q)%nat /\ (sg q<3)%nat.
Lemma ph_sol f A B : solB f A B -> (forall t, A<t<B -> f t 6%nat = e6 /\ f t 7%nat = e7) -> solB (fun t => ph (f (t/c))) (c*A) (c*B).
Proof. intros S D t Ht i Hi. assert (Ht': A<t/c<B). { split; apply Rmult_lt_reg_r with c; auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l; lra. } destruct (D _ Ht') as [D6 D7]. rewrite (Fph _ D6 D7 i Hi). unfold ph.
 eapply dval. apply dsca. apply (is_derive_comp (fun t => f t (pi i)) (fun t => t/c) t (F (f (t/c)) (pi i)) (/c)). apply (S _ Ht'). now apply pi9. eapply dval. apply (dmul (fun t => t) (fun _ => /c) t 1 0). apply (is_derive_id t). apply dcst. ring. unfold scal. simpl. unfold mult. simpl. unfold Rdiv. ring. Qed.
Lemma ph_dep x f A B : x 6%nat = e6 -> x 7%nat = e7 -> depuis x f A B -> depuis (ph x) (fun t => ph (f (t/c))) (c*A) (c*B).
Proof. intros X6 X7 [a [b [S E]]]. split. nra. split. nra. split. apply ph_sol; auto. intros t Ht. rewrite (par_cst f A B S t 0 6%nat),(par_cst f A B S t 0 7%nat) by (lra || lia). rewrite !E by lia. auto. intros i Hi. unfold ph. replace (0/c) with 0 by (field; lra). now rewrite E by (now apply pi9). Qed.
Lemma ph_cnt f T N N' : cnt f T N N' -> cnt (fun t => ph (f (t/c))) (c*T) (fun q => N (sg q)) (fun q => N' (sg q)).
Proof. intros H q Hq. destruct (kq q Hq) as [K [P Sg]]. destruct (H (sg q) Sg) as [k [Z E]]. exists k. split; auto. pose proof (zer_affine _ 0 T k c 0 c0 Z) as Z2. replace (c*0+0) with 0 in Z2 by ring. rewrite Rplus_0_r in Z2. pose proof (zer_scal _ _ _ _ (ka (2*q)%nat) K Z2) as Z3. eapply zer_ext; [|exact Z3]. intros t _. cbv beta. unfold ph. rewrite P,Rminus_0_r. reflexivity. Qed.
Lemma Ev_ph (dec dec':nat->nat->nat->bool) x N : x 6%nat = e6 -> x 7%nat = e7 -> (forall M:nat->nat, dec (M 0%nat) (M 1%nat) (M 2%nat) = true -> dec' (M (sg 0%nat)) (M (sg 1%nat)) (M (sg 2%nat)) = true) -> Ev dec x N -> Ev dec' (ph x) (fun q => N (sg q)).
Proof. intros X6 X7 Hd [f [A [B [T [N' [D [HT [C E]]]]]]]]. exists (fun t => ph (f (t/c))),(c*A),(c*B),(c*T),(fun q => N' (sg q)). split. now apply ph_dep. split. nra. split. now apply ph_cnt. now apply Hd. Qed.
Lemma Inf_ph x N : x 6%nat = e6 -> x 7%nat = e7 -> (forall M:nat->nat, (M (sg 0%nat)+M (sg 1%nat)+M (sg 2%nat) = M 0%nat+M 1%nat+M 2%nat)%nat) -> Inf_ x N -> Inf_ (ph x) (fun q => N (sg q)).
Proof. intros X6 X7 Hd I T HT. assert (HT': 0<T/c) by (apply Rdiv_lt_0_compat; lra). destruct (I (T/c) HT') as [f [A [B [N' [D [HB [C E]]]]]]]. exists (fun t => ph (f (t/c))),(c*A),(c*B),(fun q => N' (sg q)). split. now apply ph_dep. split. { apply Rmult_lt_reg_r with (/c). now apply Rinv_0_lt_compat. replace (c*B*/c) with B by (field; lra). exact HB. } split. { pose proof (ph_cnt f (T/c) N N' C) as K. replace (c*(T/c)) with T in K by (field; lra). exact K. } cbv beta. now rewrite Hd. Qed.
End T.
(* echelle *)
Definition kS (l:R) (i:nat) := match i with 0|2|4 => l | 8 => (/l^2)%R | _ => 1%R end%nat.
Lemma ph_Sl l y i : (i<9)%nat -> ph (kS l) (fun i => i) y i = Sl l y i. Proof. intro Hi. unfold ph. cas i 9%nat; try lia; cbn [kS Sl]; try ring. unfold Rdiv. ring. Qed.
Lemma Fkap l y i : l<>0 -> (i<9)%nat -> F (ph (kS l) (fun i => i) y) i = kS l i*F y i/(/l^3).
Proof. intros L Hi. rewrite (F_ext _ (Sl l y)) by (intros; now apply ph_Sl). rewrite F_Sl by auto. cas i 9%nat; try lia; cbn [kS]; try (field; auto). rewrite F_par by lia. field. auto. Qed.
Lemma Ev_Sl dec l x N : 0<l -> Ev dec (Sl l x) N -> Ev dec x N.
Proof. intros L H. assert (Li: 0</l) by (now apply Rinv_0_lt_compat). apply (Ev_eq _ (ph (kS (/l)) (fun i => i) (Sl l x))). { intros i Hi. rewrite ph_Sl by auto. cas i 9%nat; try lia; cbn [Sl]; try reflexivity; field; lra. }
 apply (Ev_ph (kS (/l)) (fun i => i) (/(/l)^3) (fun q => q) (x 6%nat) (x 7%nat)) with (dec := dec) (N := N); auto. apply Rinv_0_lt_compat. now apply pow_lt. intros. apply Fkap; auto. lra. intros q Hq. repeat split; auto. cas q 3%nat; try lia; cbn [Nat.mul Nat.add kS]; lra. Qed.
Lemma Inf_Sl l x N : 0<l -> Inf_ (Sl l x) N -> Inf_ x N.
Proof. intros L H. assert (Li: 0</l) by (now apply Rinv_0_lt_compat). apply (Inf_eq (ph (kS (/l)) (fun i => i) (Sl l x))). { intros i Hi. rewrite ph_Sl by auto. cas i 9%nat; try lia; cbn [Sl]; try reflexivity; field; lra. }
 apply (Inf_ph (kS (/l)) (fun i => i) (/(/l)^3) (fun q => q) (x 6%nat) (x 7%nat)) with (N := N); auto. apply Rinv_0_lt_compat. now apply pow_lt. intros. apply Fkap; auto. lra. intros q Hq. repeat split; auto. cas q 3%nat; try lia; cbn [Nat.mul Nat.add kS]; lra. Qed.
(* echange de 1 et 2 *)
Definition pw (i:nat) := match i with 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | _ => i end%nat. Definition sw (q:nat) := match q with 0 => 1 | 1 => 0 | _ => q end%nat.
Definition Sw (y:vec) : vec := ph (fun _ => 1) pw y.
Lemma FSw y : y 6%nat = 1 -> y 7%nat = 1 -> forall i, (i<9)%nat -> F (ph (fun _ => 1) pw y) i = 1*F y (pw i)/1.
Proof. intros Y6 Y7 i Hi. rewrite !Ham.F_h; auto; try (unfold ph; cbn [pw]; lra). 2:{ cas i 9%nat; try lia; cbn [pw]; lia. } unfold ph. cas i 9%nat; try lia; cbn [pw Ham.Fh]; Ham.hd; field. Qed.
Lemma Ev_Sw (dec dec':nat->nat->nat->bool) x N : x 6%nat = 1 -> x 7%nat = 1 -> (forall a b c, dec a b c = true -> dec' b a c = true) -> Ev dec x N -> Ev dec' (Sw x) (fun q => N (sw q)).
Proof. intros X6 X7 Hd H. apply (Ev_ph (fun _ => 1) pw 1 sw 1 1) with (dec := dec); auto. lra. intros i Hi. cas i 9%nat; try lia; cbn [pw]; lia. apply FSw. intros q Hq. split. lra. cas q 3%nat; try lia; cbn [pw sw Nat.mul Nat.add]; lia. Qed.
(* signe de la lettre 3 *)
Definition kf (i:nat) := match i with 4|5 => (-1)%R | _ => 1%R end%nat.
Definition Fl (y:vec) : vec := ph kf (fun i => i) y.
Lemma FFl y : y 6%nat = 1 -> y 7%nat = 1 -> forall i, (i<9)%nat -> F (ph kf (fun i => i) y) i = kf i*F y i/1.
Proof. intros Y6 Y7 i Hi. rewrite !Ham.F_h; auto; try (unfold ph; cbn [kf]; lra). unfold ph. cas i 9%nat; try lia; cbn [kf Ham.Fh]; Ham.hd; field. Qed.
Lemma FlFl y : eq9 (Fl (Fl y)) y. Proof. intros i Hi. unfold Fl,ph. cas i 9%nat; try lia; cbn [kf]; ring. Qed.
Lemma Ev_Fl dec x N : x 6%nat = 1 -> x 7%nat = 1 -> Ev dec (Fl x) N -> Ev dec x N.
Proof. intros X6 X7 H. apply (Ev_eq _ _ _ _ (FlFl x)). apply (Ev_ph kf (fun i => i) 1 (fun q => q) 1 1) with (dec := dec) (N := N); auto; try lra. apply FFl. intros q Hq. split. cas q 3%nat; try lia; cbn [Nat.mul Nat.add kf]; lra. split; auto. unfold Fl,ph. cbn [kf]. lra. unfold Fl,ph. cbn [kf]. lra. Qed.
Lemma Inf_Fl x N : x 6%nat = 1 -> x 7%nat = 1 -> Inf_ (Fl x) N -> Inf_ x N.
Proof. intros X6 X7 H. apply (Inf_eq _ _ _ (FlFl x)). apply (Inf_ph kf (fun i => i) 1 (fun q => q) 1 1) with (N := N); auto; try lra. apply FFl. intros q Hq. split. cas q 3%nat; try lia; cbn [Nat.mul Nat.add kf]; lra. split; auto. unfold Fl,ph. cbn [kf]. lra. unfold Fl,ph. cbn [kf]. lra. Qed.
