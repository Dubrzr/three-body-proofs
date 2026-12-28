(* « Assez de zeros pour conclure » : la notion, et sa stabilite (enchainement, echelle, echange de 1 et 2, signe de 3). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Ech Zeros Bloc7. Require Ham. Import ListNotations. Open Scope R_scope.
Definition cnt (f:R->vec) (T:R) (N N':nat->nat) := forall q, (q<3)%nat -> exists k, zer (fun t => f t (2*q)%nat) 0 T k /\ N' q = (N q+k)%nat.
Definition Ev (dec:nat->nat->nat->bool) (x:vec) (N:nat->nat) := exists f A B T N', depuis x f A B /\ 0<=T<B /\ cnt f T N N' /\ dec (N' 0%nat) (N' 1%nat) (N' 2%nat) = true.
Definition Inf_ (x:vec) (N:nat->nat) := forall T, 0<T -> exists f A B N', depuis x f A B /\ T<B /\ cnt f T N N' /\ (N' 0%nat+N' 1%nat+N' 2%nat<=4)%nat.
Lemma cnt_0 f N : cnt f 0 N N. Proof. intros q Hq. exists 0%nat. split. apply zer_0. intros; lra. lia. Qed.
Lemma cnt_extN f T N M N' : (forall q, (q<3)%nat -> N q = M q) -> cnt f T N N' -> cnt f T M N'. Proof. intros E H q Hq. destruct (H q Hq) as [k [Z K]]. exists k. split; auto. now rewrite <- E. Qed.
Lemma cnt_0B f x A B T N N' : depuis x f A B -> 0<=T<B -> cnt f T N N' -> True. Proof. auto. Qed.
Lemma Ev_0 dec x N : (exists h, 0<h /\ exists f, solB f (-h) h /\ eq9 (f 0) x) -> dec (N 0%nat) (N 1%nat) (N 2%nat) = true -> Ev dec x N.
Proof. intros [h [h0 [f [S E]]]] D. exists f,(-h),h,0,N. split. split; [lra|split; [lra|split; auto]]. split. lra. split; auto. apply cnt_0. Qed.
Lemma Ev_dec (d d':nat->nat->nat->bool) x N : (forall a b c, d a b c = true -> d' a b c = true) -> Ev d x N -> Ev d' x N.
Proof. intros H [f [A [B [T [N' [D [HT [C E]]]]]]]]. exists f,A,B,T,N'. auto. Qed.
Lemma Ev_eq dec x y N : eq9 x y -> Ev dec x N -> Ev dec y N.
Proof. intros H [f [A [B [T [N' [[a [b [S E]]] R]]]]]]. exists f,A,B,T,N'. split; auto. split; [auto|split; [auto|split; [auto|]]]. intros i Hi. rewrite E by auto. now apply H. Qed.
Lemma Inf_eq x y N : eq9 x y -> Inf_ x N -> Inf_ y N.
Proof. intros H I T HT. destruct (I T HT) as [f [A [B [N' [[a [b [S E]]] R]]]]]. exists f,A,B,N'. split; auto. split; [auto|split; [auto|split; [auto|]]]. intros i Hi. rewrite E by auto. now apply H. Qed.
Lemma flt_len {A} (p:A->bool) l : (length (List.filter p l)<=length l)%nat. Proof. induction l as [|a l IH]; cbn [List.filter length]. lia. destruct (p a); cbn [length]; lia. Qed.
Lemma zer_debut g a b c k : a<=b -> b<=c -> zer g a c k -> exists k', zer g a b k' /\ (k'<=k)%nat.
Proof. intros H1 H2 [l [L [N H]]]. set (p := fun t => if Rle_dec t b then true else false). exists (length (List.filter p l)). split. 2:{ rewrite <- L. apply flt_len. }
 exists (List.filter p l). split; auto. split. now apply List.NoDup_filter. intro t. rewrite List.filter_In,H. unfold p. destruct (Rle_dec t b); split; intros [Q R]; try discriminate; repeat split; try tauto; try lra. Qed.
(* enchainement *)
Lemma colleT f A B t g A' B' : solB f A B -> A<0 -> 0<=t<B -> depuis (f t) g A' B' -> exists h, solB h A (t+B') /\ (forall u, u<=t -> h u = f u) /\ (forall u i, 0<=u<B' -> (i<9)%nat -> h (t+u) i = g u i).
Proof. intros S HA Ht [a [b [Sg Eg]]]. set (e := Rmin (B-t) (-A')). assert (He: 0<e /\ e<=B-t /\ e<= -A'). { unfold e. repeat split. apply Rmin_glb_lt; lra. apply Rmin_l. apply Rmin_r. }
 exists (fun u => if Rle_dec u t then f u else g (u-t)). split. { apply (colleB f (fun u => g (u-t)) t A (t+B') e). lra. lra. apply (solB_inc f A B); auto; lra. replace (t+B') with (B'+t) by ring. pose proof (solB_dec g A' B' t Sg) as K. apply (solB_inc _ (A'+t) (B'+t)); auto; lra. intros i Hi. replace (t-t) with 0 by ring. symmetry. now apply Eg. }
 split. intros u Hu. now destruct (Rle_dec u t). intros u i Hu Hi. destruct (Rle_dec (t+u) t). assert (u = 0) by lra. subst u. rewrite Rplus_0_r. symmetry. now apply Eg. replace (t+u-t) with u by ring. reflexivity. Qed.
Lemma cnt_app f g h t T N N1 N2 : 0<=t -> 0<=T -> (forall u, u<=t -> h u = f u) -> (forall u i, 0<=u<=T -> (i<9)%nat -> h (t+u) i = g u i) -> cnt f t N N1 -> cnt g T N1 N2 -> cnt h (t+T) N N2.
Proof. intros Ht HT H1 H2 C1 C2 q Hq. destruct (C1 q Hq) as [k1 [Z1 E1]]. destruct (C2 q Hq) as [k2 [Z2 E2]]. exists (k1+k2)%nat. split. 2:lia. apply (zer_app _ 0 t (t+T)). lra. lra. - eapply zer_ext; [|exact Z1]. intros u Hu. cbv beta. now rewrite H1 by lra.
 - pose proof (zer_affine _ 0 T k2 1 t ltac:(lra) Z2) as Z. replace (1*0+t) with t in Z by ring. replace (1*T+t) with (t+T) in Z by ring. eapply zer_ext; [|exact Z]. intros u Hu. cbv beta. replace ((u-t)/1) with (u-t) by field. rewrite <- (H2 (u-t)) by (lra || lia). f_equal. ring. Qed.
Lemma Ev_flot dec x f A B t N N1 : depuis x f A B -> 0<=t<B -> cnt f t N N1 -> Ev dec (f t) N1 -> Ev dec x N.
Proof. intros [a [b [S E]]] Ht C [g [A' [B' [T [N2 [D [HT [C2 R]]]]]]]]. destruct (colleT f A B t g A' B' S a Ht D) as [h [Sh [H1 H2]]]. exists h,A,(t+B'),(t+T),N2. destruct D as [a' [b' _]]. split. { split; [auto|split; [lra|split; [exact Sh|]]]. rewrite H1 by lra. exact E. } split. lra. split; auto. apply (cnt_app f g h t T N N1 N2); auto; try lra. intros; apply H2; auto; lra. Qed.
Lemma Inf_flot x f A B t N N1 : depuis x f A B -> 0<=t<B -> cnt f t N N1 -> Inf_ (f t) N1 -> Inf_ x N.
Proof. intros [a [b [S E]]] Ht C I T HT. destruct (I T HT) as [g [A' [B' [N2 [D [HT' [C2 R]]]]]]]. destruct (colleT f A B t g A' B' S a Ht D) as [h [Sh [H1 H2]]]. destruct D as [a' [b' _]].
 (* on compte jusqu'a T seulement *)
 assert (C3: cnt h (t+T) N N2). { apply (cnt_app f g h t T N N1 N2); auto; try lra. intros; apply H2; auto; lra. }
 assert (Q: exists N3, cnt h T N N3 /\ forall q, (q<3)%nat -> (N3 q<=N2 q)%nat).
 { assert (G: forall q, (q<3)%nat -> exists k, zer (fun u => h u (2*q)%nat) 0 T k /\ (N q+k<=N2 q)%nat). { intros q Hq. destruct (C3 q Hq) as [k [Z K]]. destruct (zer_debut _ 0 T (t+T) k ltac:(lra) ltac:(lra) Z) as [k' [Z' L]]. exists k'. split; auto. lia. }
   destruct (G 0%nat ltac:(lia)) as [k0 [Z0 L0]]. destruct (G 1%nat ltac:(lia)) as [k1 [Z1 L1]]. destruct (G 2%nat ltac:(lia)) as [k2 [Z2 L2]]. exists (fun q => (N q+match q with 0 => k0 | 1 => k1 | _ => k2 end)%nat). split; intros q Hq; cas q 3%nat; try lia; [exists k0|exists k1|exists k2]; auto. }
 destruct Q as [N3 [C4 L]]. exists h,A,(t+B'),N3. split. { split; [auto|split; [lra|split; [exact Sh|]]]. rewrite H1 by lra. exact E. } split. lra. split; auto. pose proof (L 0%nat ltac:(lia)). pose proof (L 1%nat ltac:(lia)). pose proof (L 2%nat ltac:(lia)). lia. Qed.
