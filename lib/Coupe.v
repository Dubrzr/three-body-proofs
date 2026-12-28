(* Justesse des coupes : la variable i devient (X i + 1)/2 ou (X i - 1)/2. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3. Import ListNotations. Open Scope R_scope.
Definition demi (s:bool) (z:R) := if s then (z+1)/2 else (z-1)/2.
Definition upd (X:nat->R) (i:nat) (z:R) : nat->R := fun j => if Nat.eqb j i then z else X j.
Lemma upd_i X i z : upd X i z i = z. Proof. unfold upd. now rewrite Nat.eqb_refl. Qed.
Lemma upd_o X i z j : j<>i -> upd X i z j = X j. Proof. intro H. unfold upd. destruct (Nat.eqb_spec j i); congruence. Qed.
Lemma demi_b s z : Rabs z<=1 -> Rabs (demi s z)<=1. Proof. intro H. apply Rabs_le_between in H. unfold demi. destruct s; apply Rabs_le; lra. Qed.
Lemma val_ext X Y n : (forall i, (i<n)%nat -> X i = Y i) -> forall p, val X n p = val Y n p.
Proof. induction n as [|n IH]; intros H p. reflexivity. induction p as [|p l IHl]. reflexivity. rewrite !val_c,IHl,(IH ltac:(intros; apply H; lia)),(H n) by lia. reflexivity. Qed.
Lemma nbr_pmap f n : forall p, iz (nbr n (pmap n f p)) = iz (nbr n p).
Proof. induction n as [|n IH]. reflexivity. induction p as [|p l IHl]. reflexivity. cbn [pmap nbr map somz] in *. rewrite !zadd,IH. f_equal. exact IHl. Qed.
Lemma half_ok c : Rabs (iz c*/2-iz (half c))<=1.
Proof. unfold half. rewrite BigZ.spec_shiftr. change (zz 1%bigZ) with 1%Z. rewrite sr by lia. change (2^1)%Z with 2%Z. pose proof (div_bas (zz c) 2 ltac:(lia)) as [A B]. unfold Rdiv in *. apply Rabs_le. lra. Qed.
Section S.
Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Lemma hs_ok n s : forall l:pt (S n), Rabs (val (upd X n (demi s (X n))) (S n) l-val X (S n) (fst (hs s l)))<=iz (snd (hs s l)).
Proof. set (X' := upd X n (demi s (X n))). assert (Xn: X' n = demi s (X n)) by apply upd_i. assert (E: forall p, val X' n p = val X n p) by (intro p; apply val_ext; intros i Hi; apply upd_o; lia).
 induction l as [|p l IH]. - cbn. rewrite Rminus_0_r,Rabs_R0. change (0<=iz 0%bigZ). rewrite z0. lra.
 - cbn [hs]. destruct (hs s l) as [r e]. cbn [fst snd] in *. set (g := padd (S n) (z_ n::r) (if s then r else pmap (S n) BigZ.opp r)). cbn [fst snd].
   assert (Vg: val X (S n) g*/2 = demi s (X n)*val X (S n) r). { unfold g. rewrite val_add,val_c,val_z. unfold demi. destruct s; rewrite ?val_opp; field. }
   rewrite zadd,nbr_pmap,val_add,!val_c,E,Xn. change (val X (S n) []) with 0. pose proof (val_f X HX half (/2) (S n) half_ok g) as Q. rewrite Vg in Q. set (t := val X (S n) (pmap (S n) half g)) in *.
   replace (val X n p+demi s (X n)*val X' (S n) l-(val X n p+X n*0+t)) with (demi s (X n)*(val X' (S n) l-val X (S n) r)+(demi s (X n)*val X (S n) r-t)) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. rewrite Rabs_mult. rewrite <- (Rmult_1_l (iz e)). apply Rmult_le_compat; auto using Rabs_pos. now apply demi_b. Qed.
Lemma psb_ok n : forall i s p, Rabs (val (upd X i (demi s (X i))) n p-val X n (fst (psb n i s p)))<=iz (snd (psb n i s p)).
Proof. induction n as [|n IH]; intros i s p. - cbn [psb fst snd val]. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0,z0. lra.
 - cbn [psb]. destruct (Nat.eqb_spec i n) as [->|N]. apply hs_ok. cbn [fst snd]. set (X' := upd X i (demi s (X i))). assert (Xn: X' n = X n) by (apply upd_o; lia). induction p as [|p l IHl].
   + cbn. rewrite Rminus_0_r,Rabs_R0. change (0<=iz 0%bigZ). rewrite z0. lra.
   + cbn [map somz]. rewrite !val_c,zadd,Xn. replace (val X' n p+X n*val X' (S n) l-(val X n (fst (psb n i s p))+X n*val X (S n) (map (fun p => fst (psb n i s p)) l))) with ((val X' n p-val X n (fst (psb n i s p)))+X n*(val X' (S n) l-val X (S n) (map (fun p => fst (psb n i s p)) l))) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat. apply IH. now apply Xm. Qed.
Context {n:nat}.
Lemma subs_ok i s y (x:tm n) : dans (upd X i (demi s (X i))) y x -> dans X y (subs i s x).
Proof. intros [C H]. unfold subs. pose proof (psb_ok n i s (co x)) as Q. destruct (psb n i s (co x)) as [q e]. cbn [fst snd] in Q. split. apply fin_coh. unfold fin; cbn [co er]. rewrite zadd. set (V := val (upd X i (demi s (X i))) n (co x)) in *. replace (y*u1-val X n q) with ((y*u1-V)+(V-val X n q)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma coupe_ok i b (s:etat n) x : formeE s -> point (upd X i (demi b (X i))) s x -> formeE (coupe i b s) /\ point X (coupe i b s) x /\ (forall y k, (k<length (vt s))%nat -> dans (upd X i (demi b (X i))) y (nth k (vt s) t0) -> dans X y (nth k (vt (coupe i b s)) t0)).
Proof. intros [LP [Lpa [LB [Lr Ln]]]] [c [w [Hc [Hw [Hx Hp]]]]]. set (X' := upd X i (demi b (X i))) in *.
 assert (G: forall (l:list (tm n)) y k, (k<length l)%nat -> dans X' y (nth k l t0) -> dans X y (nth k (map (subs i b) l) t0)). { intros l y k Hk H. rewrite (nth_indep _ t0 (subs i b t0)) by (now rewrite map_length). rewrite map_nth. now apply subs_ok. }
 split; [|split]. - unfold formeE,coupe; cbn [cP pa cB rh ns]. rewrite !map_length. auto.
 - exists c,w. unfold coupe; cbn [cP pa cB rh ns]. split; [|split; [|split]]; auto; intros k Hk; apply G; auto; lia. - intros y k Hk H. unfold coupe; cbn [vt]. now apply G. Qed.
End S.
(* tout point de la case est dans l'une des deux moities *)
Lemma moities X i : (forall j, Rabs (X j)<=1) -> exists b Y, (forall j, Rabs (Y j)<=1) /\ X = upd Y i (demi b (Y i)).
Proof. intro H. pose proof (H i) as Hi. apply Rabs_le_between in Hi. destruct (Rle_dec (X i) 0) as [n|n].
 - exists false,(upd X i (2*X i+1)). split. + intro j. destruct (Nat.eq_dec j i) as [->|N]. rewrite upd_i. apply Rabs_le. lra. rewrite upd_o by auto. auto. + apply functional_extensionality. intro j. destruct (Nat.eq_dec j i) as [->|N]. rewrite !upd_i. unfold demi. field. now rewrite !upd_o by auto.
 - exists true,(upd X i (2*X i-1)). split. + intro j. destruct (Nat.eq_dec j i) as [->|N]. rewrite upd_i. apply Rabs_le. lra. rewrite upd_o by auto. auto. + apply functional_extensionality. intro j. destruct (Nat.eq_dec j i) as [->|N]. rewrite !upd_i. unfold demi. field. now rewrite !upd_o by auto. Qed.
