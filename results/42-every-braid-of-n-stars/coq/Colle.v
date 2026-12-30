(* Recoller une infinite de morceaux de solution en une seule solution, definie pour tout E. *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.
Lemma deux (f g h:R->R) x d : is_derive f x d -> is_derive g x d -> f x = g x -> (forall s, h s = if Rlt_dec s x then f s else g s) -> is_derive h x d.
Proof.
 intros Hf Hg E Hh. apply is_derive_Reals. apply is_derive_Reals in Hf. apply is_derive_Reals in Hg. intros eps He. destruct (Hf eps He) as [d1 D1]. destruct (Hg eps He) as [d2 D2].
 assert (M:0<Rmin d1 d2) by (apply Rmin_pos; [apply d1|apply d2]). exists (mkposreal _ M). intros u Hu Hl. cbn [pos] in Hl.
 rewrite !Hh. destruct (Rlt_dec x x) as [A|_]; [lra|]. destruct (Rlt_dec (x+u) x).
 - rewrite <- E. apply D1; auto. eapply Rlt_le_trans; [exact Hl|apply Rmin_l].
 - apply D2; auto. eapply Rlt_le_trans; [exact Hl|apply Rmin_r].
Qed.
Section Colle.
Variables (F:R->(nat->R)->nat->R) (G:R->(nat->R)->Prop) (g:Z->R->nat->R) (tp:Z->R) (de:R).
Hypotheses (D0:0<de) (DS:forall k, tp k+de<=tp (k+1)%Z)
 (FE:forall E s s', (forall r, (r<4)%nat -> s r = s' r) -> forall r, (r<4)%nat -> F E s r = F E s' r)
 (H:forall k, exists dl, 0<dl /\ forall E, tp k-dl<E<tp (k+1)%Z+dl -> G E (g k E) /\ forall r, (r<4)%nat -> is_derive (fun s => g k s r) E (F E (g k E) r))
 (RC:forall k r, (r<4)%nat -> g k (tp (k+1)%Z) r = g (k+1)%Z (tp (k+1)%Z) r).
Lemma monte k n : tp k+INR n*de<=tp (k+Z.of_nat n)%Z.
Proof. induction n. rewrite Z.add_0_r. cbn [INR]. lra. replace (k+Z.of_nat (Datatypes.S n))%Z with (k+Z.of_nat n+1)%Z by lia. pose proof (DS (k+Z.of_nat n)). rewrite S_INR. lra. Qed.
Lemma croit j k : (j<k)%Z -> tp j+de<=tp k.
Proof. intro Hjk. pose proof (monte j (Z.to_nat (k-j))) as M. rewrite Z2Nat.id in M by lia. replace (j+(k-j))%Z with k in M by lia. assert (1<=INR (Z.to_nat (k-j))) by (apply (le_INR 1); lia). nra. Qed.
Lemma croit0 j k : (j<=k)%Z -> tp j<=tp k.
Proof. intro Hjk. destruct (Z.eq_dec j k) as [->|N]; [lra|]. pose proof (croit j k ltac:(lia)). lra. Qed.
Fixpoint trouve (E:R) (n:nat) (k:Z) : Z := match n with O => k | Datatypes.S n => if Rlt_dec E (tp (k+1)%Z) then k else trouve E n (k+1)%Z end.
Lemma trouve_ok E n k : tp k<=E -> E<tp (k+Z.of_nat n)%Z -> tp (trouve E n k)<=E<tp (trouve E n k+1)%Z.
Proof. revert k. induction n; intros k H1 H2. rewrite Z.add_0_r in H2. lra. cbn [trouve]. destruct (Rlt_dec E (tp (k+1)%Z)) as [L|L]. lra. apply IHn. lra. now replace (k+1+Z.of_nat n)%Z with (k+Z.of_nat (Datatypes.S n))%Z by lia. Qed.
Definition nb (E:R) := Z.to_nat (up (Rabs (E-tp 0%Z)/de)).
Definition rang (E:R) : Z := trouve E (2*nb E) (-Z.of_nat (nb E))%Z.
Lemma nb_ok E : Rabs (E-tp 0%Z)<INR (nb E)*de.
Proof. unfold nb. destruct (archimed (Rabs (E-tp 0%Z)/de)) as [A _]. assert (P:0<=Rabs (E-tp 0%Z)/de) by (apply Rmult_le_pos; [apply Rabs_pos|apply Rlt_le,Rinv_0_lt_compat,D0]). assert (0<up (Rabs (E-tp 0%Z)/de))%Z by (apply lt_IZR; lra).
 rewrite INR_IZR_INZ,Z2Nat.id by lia. apply Rmult_lt_reg_r with (/de). now apply Rinv_0_lt_compat. rewrite Rmult_assoc,Rinv_r by lra. unfold Rdiv in A. lra. Qed.
Lemma rang_ok E : tp (rang E)<=E<tp (rang E+1)%Z.
Proof. pose proof (nb_ok E) as N. set (n:=nb E) in *. unfold rang. fold n. apply trouve_ok.
 - pose proof (monte (-Z.of_nat n)%Z n) as M. replace (-Z.of_nat n+Z.of_nat n)%Z with 0%Z in M by lia. apply Rabs_def2 in N. lra.
 - replace (-Z.of_nat n+Z.of_nat (2*n))%Z with (0+Z.of_nat n)%Z by lia. pose proof (monte 0%Z n) as M. apply Rabs_def2 in N. lra. Qed.
Lemma rang_u E k : tp k<=E<tp (k+1)%Z -> rang E = k.
Proof. intro A. pose proof (rang_ok E) as B. destruct (Z.lt_total (rang E) k) as [L|[L|L]]; auto; exfalso. pose proof (croit0 (rang E+1) k ltac:(lia)). lra. pose proof (croit0 (k+1) (rang E) ltac:(lia)). lra. Qed.
Definition col (E:R) : nat->R := g (rang E) E.
Lemma col_eq k E r : (r<4)%nat -> tp k<=E<=tp (k+1)%Z -> col E r = g k E r.
Proof. intros Hr A. unfold col. destruct (Rlt_dec E (tp (k+1)%Z)) as [L|L]. rewrite (rang_u E k) by lra. reflexivity.
 assert (X: E = tp (k+1)%Z) by lra. rewrite (rang_u E (k+1)%Z). rewrite X. symmetry. now apply RC. pose proof (DS (k+1)%Z). rewrite X. lra. Qed.
Theorem col_ok E : G E (col E) /\ forall r, (r<4)%nat -> is_derive (fun s => col s r) E (F E (col E) r).
Proof. pose proof (rang_ok E) as A. set (k:=rang E) in *. assert (C: col E = g k E) by reflexivity. rewrite C. destruct (H k) as [dl [D1 D2]]. pose proof (DS k) as DK. destruct (D2 E ltac:(lra)) as [G1 G2]. split; [exact G1|]. intros r Hr.
 destruct (Rle_lt_or_eq_dec _ _ (proj1 A)) as [L|L].
 - apply is_derive_ext_loc with (fun s => g k s r); [|now apply G2]. assert (M:0<Rmin (E-tp k) (tp (k+1)%Z-E)) by (apply Rmin_pos; lra). exists (mkposreal _ M). intros s Hs. assert (Hs':Rabs (s-E)<Rmin (E-tp k) (tp (k+1)%Z-E)) by exact Hs. apply Rabs_def2 in Hs'. pose proof (Rmin_l (E-tp k) (tp (k+1)%Z-E)). pose proof (Rmin_r (E-tp k) (tp (k+1)%Z-E)). symmetry. apply col_eq; auto. lra.
 - destruct (H (k-1)%Z) as [dl' [D1' D2']]. replace (k-1+1)%Z with k in D2' by lia. pose proof (DS (k-1)%Z) as DK'. replace (k-1+1)%Z with k in DK' by lia. destruct (D2' E ltac:(lra)) as [_ G2'].
   assert (Q: forall r, (r<4)%nat -> g (k-1)%Z E r = g k E r) by (intros r' Hr'; pose proof (RC (k-1)%Z r' Hr') as Q; replace (k-1+1)%Z with k in Q by lia; now rewrite L in Q).
   apply is_derive_ext_loc with (fun s => if Rlt_dec s E then g (k-1)%Z s r else g k s r).
   + exists (mkposreal de D0). intros s Hs. assert (Hs':Rabs (s-E)<de) by exact Hs. apply Rabs_def2 in Hs'. destruct (Rlt_dec s E) as [T|T]; symmetry; apply col_eq; auto. replace (k-1+1)%Z with k by lia. lra. lra.
   + apply deux with (fun s => g (k-1)%Z s r) (fun s => g k s r); auto. rewrite <- (FE E (g (k-1)%Z E) (g k E) Q r Hr). now apply G2'. Qed.
End Colle.
