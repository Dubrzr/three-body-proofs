(* Resultat XLI. Ranger n nombres distincts, et changer l'ordre d'une somme finie. *)
From Coq Require Import Reals Lra Lia List Permutation Sorted Arith. Require Import Ecarts41. Import ListNotations. Open Scope R_scope.
Definition sl (u:nat->R) (l:list nat) := fold_right (fun k s=>u k+s) 0 l.
Lemma sl_perm u l l' : Permutation l l' -> sl u l = sl u l'.
Proof. induction 1; simpl; lra. Qed.
Lemma sl_app u l l' : sl u (l++l') = sl u l+sl u l'. Proof. induction l as [|a l IH]; simpl. ring. rewrite IH. ring. Qed.
Lemma som_sl u n : som u n = sl u (seq 0 n).
Proof. induction n as [|n IH]. reflexivity. rewrite seq_S, sl_app, <-IH. simpl. ring. Qed.
Lemma sl_map u s l : sl u (map s l) = sl (fun k=>u (s k)) l. Proof. induction l as [|a l IH]; simpl; congruence. Qed.
Lemma perm_seq (s:nat->nat) n : (forall k, (k<n)%nat -> (s k<n)%nat) -> (forall k q, (k<n)%nat -> (q<n)%nat -> s k = s q -> k = q) -> Permutation (map s (seq 0 n)) (seq 0 n).
Proof. intros H I. apply NoDup_Permutation_bis.
 - assert (G: forall l, NoDup l -> (forall k, In k l -> (k<n)%nat) -> NoDup (map s l)). { induction l as [|a l IH]; intros D B; simpl. constructor. inversion D; subst. constructor. intro F. apply in_map_iff in F. destruct F as [b [e Ib]]. apply I in e. subst b. contradiction. apply B. now right. apply B. now left. apply IH; auto. intros; apply B; now right. }
   apply G. apply seq_NoDup. intros k Hk. apply in_seq in Hk. lia.
 - rewrite map_length. lia.
 - intros b Hb. apply in_map_iff in Hb. destruct Hb as [k [<- Hk]]. apply in_seq in Hk. apply in_seq. pose proof (H k ltac:(lia)). lia. Qed.
Theorem som_perm u (s:nat->nat) n : (forall k, (k<n)%nat -> (s k<n)%nat) -> (forall k q, (k<n)%nat -> (q<n)%nat -> s k = s q -> k = q) -> som (fun k=>u (s k)) n = som u n.
Proof. intros H I. rewrite !som_sl, <-sl_map. now apply sl_perm, perm_seq. Qed.
Theorem surj (s:nat->nat) n : (forall k, (k<n)%nat -> (s k<n)%nat) -> (forall k q, (k<n)%nat -> (q<n)%nat -> s k = s q -> k = q) -> forall i, (i<n)%nat -> exists k, (k<n)%nat /\ s k = i.
Proof. intros H I i Hi. assert (F: In i (map s (seq 0 n))) by (apply (Permutation_in i (Permutation_sym (perm_seq s n H I))); apply in_seq; lia). apply in_map_iff in F. destruct F as [k [e Hk]]. apply in_seq in Hk. exists k. split; auto. lia. Qed.
Section T.
Variable th:nat->R.
Fixpoint ins a l := match l with [] => [a] | b::q => if Rle_dec (th a) (th b) then a::b::q else b::ins a q end.
Fixpoint tri l := match l with [] => [] | a::q => ins a (tri q) end.
Lemma ins_perm a l : Permutation (a::l) (ins a l).
Proof. induction l as [|b l IH]; simpl. auto. destruct (Rle_dec (th a) (th b)). auto. eapply perm_trans. apply perm_swap. now constructor. Qed.
Lemma tri_perm l : Permutation l (tri l). Proof. induction l as [|a l IH]; simpl. auto. eapply perm_trans. constructor. exact IH. apply ins_perm. Qed.
Lemma ins_trie a l : StronglySorted (fun p q=>th p<=th q) l -> StronglySorted (fun p q=>th p<=th q) (ins a l).
Proof. induction 1 as [|b l S IH F]; simpl. repeat constructor. destruct (Rle_dec (th a) (th b)). constructor. now constructor. constructor. auto. rewrite Forall_forall in *. intros z Hz. pose proof (F z Hz). lra.
 constructor. auto. rewrite Forall_forall in *. intros z Hz. apply (Permutation_in z (Permutation_sym (ins_perm a l))) in Hz. destruct Hz as [<-|Hz]. lra. auto. Qed.
Lemma tri_trie l : StronglySorted (fun p q=>th p<=th q) (tri l). Proof. induction l; simpl. constructor. now apply ins_trie. Qed.
Lemma nth_trie l d : StronglySorted (fun p q=>th p<=th q) l -> forall a b, (a<b)%nat -> (b<length l)%nat -> th (nth a l d)<=th (nth b l d).
Proof. induction 1 as [|c l S IH F]; simpl; intros a b L B. lia. destruct b as [|b]. lia. destruct a as [|a]. rewrite Forall_forall in F. apply F. apply nth_In. lia. apply IH; lia. Qed.
Theorem ranger n : (forall i k, (i<n)%nat -> (k<n)%nat -> i<>k -> th i<>th k) -> exists s:nat->nat, (forall k, (k<n)%nat -> (s k<n)%nat) /\ (forall k q, (k<n)%nat -> (q<n)%nat -> s k = s q -> k = q) /\ (forall a b, (a<b)%nat -> (b<n)%nat -> th (s a)<th (s b)).
Proof. intro D. set (l:=tri (seq 0 n)). pose proof (tri_perm (seq 0 n)) as P. fold l in P. assert (Ln: length l = n) by (rewrite <-(Permutation_length P); apply seq_length). assert (Nd: NoDup l) by (apply (Permutation_NoDup P), seq_NoDup).
 assert (B: forall k, (k<n)%nat -> (nth k l O<n)%nat). { intros k Hk. assert (I: In (nth k l O) l) by (apply nth_In; lia). apply (Permutation_in _ (Permutation_sym P)) in I. apply in_seq in I. lia. }
 assert (J: forall k q, (k<n)%nat -> (q<n)%nat -> nth k l O = nth q l O -> k = q) by (intros k q Hk Hq e; apply (proj1 (NoDup_nth l O) Nd); auto; lia).
 exists (fun k=>nth k l O). split; auto. split; auto. intros a b L Hb. pose proof (nth_trie l O (tri_trie _) a b L ltac:(lia)) as h. pose proof (D (nth a l O) (nth b l O) (B a ltac:(lia)) (B b Hb)) as d. assert (nth a l O<>nth b l O) by (intro e; apply J in e; lia). specialize (d H). lra. Qed.
End T.
