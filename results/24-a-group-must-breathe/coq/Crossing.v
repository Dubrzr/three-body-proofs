From Coq Require Import Reals Arith Lra Lia Classical. From Coquelicot Require Import Coquelicot. Require Import Bend Bodies Settle. Open Scope R_scope.
(* finite sums *)
Lemma sum_e n f g : (forall i, (i<n)%nat -> f i = g i) -> sum n f = sum n g.
Proof. induction n as [|n IH]; intro H; cbn. auto. rewrite IH,H; auto. Qed.
Lemma sum_p n f g : sum n (fun i => f i+g i) = sum n f+sum n g. Proof. induction n as [|n IH]; cbn. ring. rewrite IH. ring. Qed.
Lemma sum_c n c f : sum n (fun i => c*f i) = c*sum n f. Proof. induction n as [|n IH]; cbn. ring. rewrite IH. ring. Qed.
Lemma sum_0 n : sum n (fun _ => 0) = 0. Proof. induction n as [|n IH]; cbn; lra. Qed.
Lemma sum_pos n f : (forall i, (i<n)%nat -> 0<=f i) -> 0<=sum n f. Proof. induction n as [|n IH]; intro H; cbn. lra. pose proof (H n ltac:(lia)). assert (0<=sum n f) by (apply IH; intros; apply H; lia). lra. Qed.
Lemma sum_le n f g : (forall i, (i<n)%nat -> f i<=g i) -> sum n f<=sum n g. Proof. induction n as [|n IH]; intro H; cbn. lra. pose proof (H n ltac:(lia)). assert (sum n f<=sum n g) by (apply IH; intros; apply H; lia). lra. Qed.
Lemma sum_x a b (f:nat->nat->R) : sum a (fun i => sum b (fun j => f i j)) = sum b (fun j => sum a (fun i => f i j)).
Proof. induction a as [|a IH]; cbn. now rewrite sum_0. rewrite IH,<- sum_p. reflexivity. Qed.
(* a double sum over all the couples, rewritten as a sum over the pairs i<k *)
Lemma sum_pairs n (g:nat->nat->R) : sum n (fun i => sum n (fun k => g i k)) = sum n (fun k => sum k (fun i => g i k+g k i)+g k k).
Proof. induction n as [|n IH]; cbn. auto. rewrite <- IH. rewrite (sum_p n (fun i => sum n (fun k => g i k)) (fun i => g i n)),(sum_p n (fun i => g i n) (fun i => g n i)). ring. Qed.
Lemma der_sum n (f f':nat->R->R) t : (forall i, (i<n)%nat -> is_derive (f i) t (f' i t)) -> is_derive (fun t => sum n (fun i => f i t)) t (sum n (fun i => f' i t)).
Proof. induction n as [|n IH]; intro H; cbn. apply (is_derive_const (V:=R_NormedModule)). apply (is_derive_plus (fun t => sum n (fun i => f i t)) (f n)). apply IH. intros; apply H; lia. apply H; lia. Qed.
Section S.
Variables (N d:nat) (m:nat->R) (q:motion) (h:R).
Hypotheses (Hm:forall i, (i<N)%nat -> 0<m i) (HN:newton N d m q) (HC:no_collision N d q) (HE:forall t, kinetic N d m q t-potential N d m q t = -h).
Notation x := (pos q). Notation v := (vel q). Notation U := (potential N d m q). Notation K := (kinetic N d m q).
Definition acc i j t := sum N (fun k => if Nat.eqb k i then 0 else m k*(x k t j-x i t j)/dist d (x i t) (x k t)^3).
(* the moment of inertia, and its first two derivatives *)
Definition In t := sum N (fun i => m i*sum d (fun j => x i t j^2)).
Definition In1 t := sum N (fun i => m i*sum d (fun j => 2*x i t j*v i t j)).
Definition In2 t := sum N (fun i => m i*sum d (fun j => 2*v i t j^2+2*x i t j*acc i j t)).
Lemma dsq (f g:R->R) t g' : is_derive f t (g t) -> is_derive g t g' -> is_derive (fun t => f t^2) t (2*f t*g t) /\ is_derive (fun t => 2*f t*g t) t (2*g t^2+2*f t*g').
Proof. intros H H'. split; evar_last; [auto_derive; [eexists; exact H|]| |auto_derive; [split; [eexists; exact H|split; [eexists; exact H'|auto]]|]|].
 change (Derive (fun x => f x) t) with (Derive f t). rewrite (is_derive_unique _ _ _ H). reflexivity. ring.
 change (Derive (fun x => f x) t) with (Derive f t). change (Derive (fun x => g x) t) with (Derive g t). rewrite (is_derive_unique _ _ _ H),(is_derive_unique _ _ _ H'). reflexivity. ring. Qed.
Lemma dI1 t : is_derive In t (In1 t).
Proof. apply (der_sum N (fun i t => m i*sum d (fun j => x i t j^2)) (fun i t => m i*sum d (fun j => 2*x i t j*v i t j))). intros i Hi. apply (is_derive_scal (fun t => sum d (fun j => x i t j^2)) t (m i)). apply (der_sum d (fun j t => x i t j^2) (fun j t => 2*x i t j*v i t j)). intros j Hj. destruct (HN t i j Hi Hj) as [A B]. exact (proj1 (dsq (fun t => x i t j) (fun t => v i t j) t _ A B)). Qed.
Lemma dI2 t : is_derive In1 t (In2 t).
Proof. apply (der_sum N (fun i t => m i*sum d (fun j => 2*x i t j*v i t j)) (fun i t => m i*sum d (fun j => 2*v i t j^2+2*x i t j*acc i j t))). intros i Hi. apply (is_derive_scal (fun t => sum d (fun j => 2*x i t j*v i t j)) t (m i)). apply (der_sum d (fun j t => 2*x i t j*v i t j) (fun j t => 2*v i t j^2+2*x i t j*acc i j t)). intros j Hj. destruct (HN t i j Hi Hj) as [A B]. exact (proj2 (dsq (fun t => x i t j) (fun t => v i t j) t _ A B)). Qed.
Lemma dsym a b : dist d a b = dist d b a. Proof. unfold dist. f_equal. apply sum_e. intros. ring. Qed.
Lemma dist2 a b : dist d a b*dist d a b = sum d (fun j => (a j-b j)^2). Proof. unfold dist. apply sqrt_sqrt,sum_pos. intros. apply pow2_ge_0. Qed.
(* what the body k contributes to the body i in the virial *)
Definition g t i k := if Nat.eqb k i then 0 else m i*m k/dist d (x i t) (x k t)^3*sum d (fun j => x i t j*(x k t j-x i t j)).
Lemma g_pair t i k : (i<k)%nat -> (k<N)%nat -> g t i k+g t k i = -(m i*m k/dist d (x i t) (x k t)).
Proof. intros H H'. unfold g. replace (Nat.eqb k i) with false by (symmetry; apply Nat.eqb_neq; lia). replace (Nat.eqb i k) with false by (symmetry; apply Nat.eqb_neq; lia). rewrite (dsym (x k t) (x i t)). pose proof (HC t i k ltac:(lia) H' ltac:(lia)) as r0. set (r := dist d (x i t) (x k t)) in *.
 assert (E: sum d (fun j => x i t j*(x k t j-x i t j))+sum d (fun j => x k t j*(x i t j-x k t j)) = -(r*r)). { unfold r. rewrite dist2,<- sum_p. transitivity (-1*sum d (fun j => (x i t j-x k t j)^2)); [|ring]. rewrite <- sum_c. apply sum_e. intros. ring. }
 transitivity (m i*m k/r^3*(sum d (fun j => x i t j*(x k t j-x i t j))+sum d (fun j => x k t j*(x i t j-x k t j)))). field. lra. rewrite E. field. lra. Qed.
Theorem lagrange_jacobi t : In2 t = 2*(U t-2*h).
Proof. assert (E: In2 t = 4*K t+2*sum N (fun i => sum N (fun k => g t i k))).
 { unfold In2,kinetic. replace (4*(sum N (fun i => m i*sum d (fun j => v i t j^2))/2)) with (2*sum N (fun i => m i*sum d (fun j => v i t j^2))) by field. rewrite <- !sum_c,<- sum_p. apply sum_e. intros i Hi. rewrite (sum_p d (fun j => 2*v i t j^2) (fun j => 2*x i t j*acc i j t)),sum_c. rewrite Rmult_plus_distr_l. f_equal. ring.
   transitivity (2*(m i*sum d (fun j => x i t j*acc i j t))). { transitivity (m i*(2*sum d (fun j => x i t j*acc i j t))); [|ring]. f_equal. rewrite <- sum_c. apply sum_e. intros. ring. } f_equal. unfold acc.
   transitivity (m i*sum d (fun j => sum N (fun k => x i t j*(if Nat.eqb k i then 0 else m k*(x k t j-x i t j)/dist d (x i t) (x k t)^3)))). { f_equal. apply sum_e. intros. now rewrite sum_c. }
   rewrite sum_x,<- sum_c. apply sum_e. intros k Hk. unfold g. destruct (Nat.eqb k i) eqn:Q. transitivity (m i*sum d (fun _ => 0)). f_equal. apply sum_e. intros. ring. rewrite sum_0. ring.
   apply Nat.eqb_neq in Q. pose proof (HC t i k Hi Hk ltac:(auto)) as r0. set (r := dist d (x i t) (x k t)) in *. rewrite <- !sum_c. apply sum_e. intros. field. lra. }
 rewrite E,sum_pairs. assert (P: sum N (fun k => sum k (fun i => g t i k+g t k i)+g t k k) = -U t).
 { transitivity (-1*U t); [|ring]. unfold potential. rewrite <- sum_c. apply sum_e. intros k Hk. unfold g at 3. rewrite Nat.eqb_refl,Rplus_0_r,<- sum_c. apply sum_e. intros i Hi. rewrite g_pair by auto. ring. }
 rewrite P. pose proof (HE t). lra. Qed.
Lemma In_pos t : 0<=In t. Proof. apply sum_pos. intros i Hi. pose proof (Hm i Hi). apply Rmult_le_pos. lra. apply sum_pos. intros. apply pow2_ge_0. Qed.
Lemma In_le : bounded N d q -> exists C, forall t, In t<=C.
Proof. intros [B HB]. exists (sum N (fun i => m i*sum d (fun _ => B^2))). intro s. apply sum_le. intros i Hi. pose proof (Hm i Hi). apply Rmult_le_compat_l. lra. apply sum_le. intros j Hj. specialize (HB s i j Hi Hj). rewrite <- (pow2_abs (x i s j)). apply pow_incr. split; auto. apply Rabs_pos. Qed.
Lemma dcs (f:R->R) s t l : is_derive f (s*t) l -> is_derive (fun t => f (s*t)) t (s*l).
Proof. intro D. evar_last. apply (is_derive_comp f (fun t => s*t) t l s D). auto_derive; auto. ring. unfold scal; simpl; unfold mult; simpl. ring. Qed.
Theorem breath s : bounded N d q -> s = 1 \/ s = -1 -> ((forall T, exists t, T<=t /\ 2*h<U (s*t)) /\ (forall T, exists t, T<=t /\ U (s*t)<2*h)) \/ settles (fun t => In (s*t)).
Proof. intros HB Hs. destruct (In_le HB) as [C HC']. assert (s2: s*s = 1) by (destruct Hs as [-> | ->]; ring).
 assert (D1: forall t, is_derive (fun t => In (s*t)) t (s*In1 (s*t))) by (intro t; apply dcs,dI1).
 assert (D2: forall t, is_derive (fun t => s*In1 (s*t)) t (In2 (s*t))). { intro t. evar_last. apply (is_derive_scal (fun t => In1 (s*t)) t s). apply dcs,dI2. transitivity (s*s*In2 (s*t)). unfold mult; simpl. ring. rewrite s2. ring. }
 destruct (classic (exists T, forall t, T<=t -> U (s*t)<=2*h)) as [[T H]|H1].
 { right. apply (settle_down _ _ _ T 0 C D1 D2). intros t Ht. rewrite lagrange_jacobi. specialize (H t Ht). lra. intro t. split. apply In_pos. apply HC'. }
 destruct (classic (exists T, forall t, T<=t -> 2*h<=U (s*t))) as [[T H]|H2].
 { right. apply (settle_up _ _ _ D1 D2 T 0 C). intros t Ht. rewrite lagrange_jacobi. specialize (H t Ht). lra. intro t. split. apply In_pos. apply HC'. }
 left. split; intro T; apply NNPP; intro G; [apply H1|apply H2]; exists T; intros t Ht; apply Rnot_lt_le; intro L; apply G; exists t; split; auto. Qed.
Theorem below : (forall t, U t = 2*h) \/ exists t, 2*h<U t.
Proof. destruct (classic (exists t, 2*h<U t)) as [H|H]; auto. left. intro t. assert (A: forall t, U t<=2*h) by (intro s; apply Rnot_lt_le; intro G; apply H; now exists s).
 pose proof (flat_below In In1 In2 0 dI1 dI2 (fun s => ltac:(rewrite lagrange_jacobi; specialize (A s); lra)) In_pos t) as F. rewrite lagrange_jacobi in F. lra. Qed.
Theorem above : bounded N d q -> (forall t, U t = 2*h) \/ exists t, U t<2*h.
Proof. intro HB. destruct (In_le HB) as [C HC']. destruct (classic (exists t, U t<2*h)) as [H|H]; auto. left. intro t. assert (A: forall t, 2*h<=U t) by (intro s; apply Rnot_lt_le; intro G; apply H; now exists s).
 pose proof (flat_above In In1 In2 dI1 dI2 C (fun s => ltac:(rewrite lagrange_jacobi; specialize (A s); lra)) HC' t) as F. rewrite lagrange_jacobi in F. lra. Qed.
End S.
Theorem every_bounded_motion_crosses : crossing_statement.
Proof. intros N d m q h Hm HN HC HE HB. destruct (above N d m q h Hm HN HC HE HB) as [H|H]; auto. destruct (below N d m q h Hm HN HC HE) as [H'|H']; auto. Qed.
Theorem no_motion_stays_below : never_below_statement.
Proof. intros N d m q h Hm HN HC HE. exact (below N d m q h Hm HN HC HE). Qed.
Theorem again_and_again : breathing_statement.
Proof. intros N d m q h s Hm HN HC HE HB Hs. exact (breath N d m q h Hm HN HC HE s HB Hs). Qed.
