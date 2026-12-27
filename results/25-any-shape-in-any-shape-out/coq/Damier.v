(* Deux fonctions continues sur un carre, dont les signes au bord sont ceux d'un tour complet, s'annulent ensemble quelque part dans le carre.
   La preuve : on colorie les sommets d'un damier de plus en plus fin, et on compte. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Arith Classical. From Coquelicot Require Import Coquelicot.
Require Import Topo1. Import ListNotations. Open Scope R_scope.
Definition ar (x y:nat) : bool := (Nat.eqb x 0 && Nat.eqb y 1) || (Nat.eqb x 1 && Nat.eqb y 0).
Definition tri x y z := xorb (ar x y) (xorb (ar y z) (ar x z)).
Lemma t3 (Q:nat->Prop) : Q 0%nat -> Q 1%nat -> Q 2%nat -> forall x, (x<3)%nat -> Q x. Proof. intros. do 3 (destruct x as [|x]; [assumption|]). lia. Qed.
Lemma tri3 x y z : (x<3)%nat -> (y<3)%nat -> (z<3)%nat -> tri x y z = true -> (x=0\/y=0\/z=0)%nat /\ (x=1\/y=1\/z=1)%nat /\ (x=2\/y=2\/z=2)%nat.
Proof. intros Hx Hy Hz. revert x Hx y Hy z Hz. apply (t3 (fun x => forall y, (y<3)%nat -> forall z, (z<3)%nat -> tri x y z = true -> _)); apply (t3 (fun y => forall z, (z<3)%nat -> tri _ y z = true -> _)); apply (t3 (fun z => tri _ _ z = true -> _)); cbn; intro H; try discriminate; repeat split; lia. Qed.
Fixpoint xs (f:nat->bool) n := match n with O => false | S n => xorb (xs f n) (f n) end.
Lemma xs_ext f g n : (forall i, (i<n)%nat -> f i = g i) -> xs f n = xs g n.
Proof. induction n as [|n IH]; intro H; cbn [xs]; auto. rewrite IH by (intros; apply H; lia). now rewrite H by lia. Qed.
Lemma xs_x f g n : xs (fun i => xorb (f i) (g i)) n = xorb (xs f n) (xs g n).
Proof. induction n as [|n IH]; cbn [xs]; auto. rewrite IH. destruct (xs f n),(xs g n),(f n),(g n); reflexivity. Qed.
Lemma xs_t f n : xs (fun i => xorb (f i) (f (S i))) n = xorb (f 0%nat) (f n).
Proof. induction n as [|n IH]; cbn [xs]. now destruct (f 0%nat). rewrite IH. destruct (f 0%nat),(f n),(f (S n)); reflexivity. Qed.
Lemma xs_0 f n : (forall i, (i<n)%nat -> f i = false) -> xs f n = false.
Proof. intro H. rewrite (xs_ext f (fun _ => false) n H). clear H. induction n as [|n IH]; cbn [xs]; auto. now rewrite IH. Qed.
Lemma xs_s f n k : xs f (n+k) = xorb (xs f n) (xs (fun i => f (n+i)%nat) k).
Proof. induction k as [|k IH]. rewrite Nat.add_0_r. cbn [xs]. now destruct (xs f n). rewrite Nat.add_succ_r. cbn [xs]. rewrite IH. now destruct (xs f n),(xs (fun i => f (n+i)%nat) k),(f (n+k)%nat). Qed.
Section D.
Variables (l:nat->nat->nat) (N:nat).
Definition h_ i j := ar (l i j) (l (S i) j). Definition v_ i j := ar (l i j) (l i (S j)).
Definition T1 i j := tri (l i j) (l (S i) j) (l (S i) (S j)). Definition T2 i j := tri (l i j) (l i (S j)) (l (S i) (S j)).
Lemma carre i j : T1 i j = false -> T2 i j = false -> xorb (h_ i j) (h_ i (S j)) = xorb (v_ i j) (v_ (S i) j).
Proof. unfold T1,T2,tri,h_,v_. destruct (ar (l i j) (l (S i) j)),(ar (l (S i) j) (l (S i) (S j))),(ar (l i j) (l (S i) (S j))),(ar (l i j) (l i (S j))),(ar (l i (S j)) (l (S i) (S j))); cbn; congruence. Qed.
Theorem bord : (forall i j, (i<N)%nat -> (j<N)%nat -> T1 i j = false /\ T2 i j = false) -> xorb (xs (fun i => h_ i 0%nat) N) (xs (fun i => h_ i N) N) = xorb (xs (v_ 0) N) (xs (v_ N) N).
Proof. intro H. set (Hh := fun j => xs (fun i => h_ i j) N). rewrite <- (xs_x (v_ 0) (v_ N) N). change (xorb (Hh 0%nat) (Hh N) = xs (fun i => xorb (v_ 0 i) (v_ N i)) N). rewrite <- xs_t. apply xs_ext. intros j Hj. unfold Hh. rewrite <- xs_x. rewrite <- (xs_t (fun i => v_ i j) N). apply xs_ext. intros i Hi. destruct (H i j Hi Hj). now apply carre. Qed.
End D.
Lemma deux (L:nat->nat) n : (forall j, (j<=n)%nat -> (L j<2)%nat) -> xs (fun j => ar (L j) (L (S j))) n = xorb (Nat.eqb (L 0%nat) 1) (Nat.eqb (L n) 1).
Proof. intro H. rewrite <- (xs_t (fun j => Nat.eqb (L j) 1)). apply xs_ext. intros j Hj. pose proof (H j ltac:(lia)) as A. pose proof (H (S j) ltac:(lia)) as B. destruct (L j) as [|[|x]]; [| |lia]; destruct (L (S j)) as [|[|y]]; try lia; reflexivity. Qed.
Definition U2 := prod_UniformSpace R_UniformSpace R_UniformSpace.
Section F.
Variables f g : R->R->R.
Hypotheses (Cf_ : forall a b, continuous (fun q:U2 => f (fst q) (snd q)) (a,b)) (Cg_ : forall a b, continuous (fun q:U2 => g (fst q) (snd q)) (a,b)).
(* le bord du carre [-1,1] x [-1,1] *)
Hypotheses (Dr1 : forall b, -1<=b<=0 -> g 1 b<0) (Dr2 : forall b, 0<=b<=1 -> 0<f 1 b) (Ga1 : forall b, -1<=b<=0 -> f (-1) b<0) (Ga2 : forall b, 0<=b<=1 -> 0<g (-1) b)
 (Ha : forall a, -1<=a<=1 -> 0<g a 1) (Ba : forall a, -1<=a<=1 -> f a (-1)<0 /\ g a (-1)<0).
Definition lab a b : nat := if Rlt_dec (g a b) 0 then if Rlt_dec (f a b) 0 then 0%nat else 1%nat else 2%nat.
Lemma lab_ a b : (lab a b<3)%nat /\ (lab a b = 0%nat -> f a b<0 /\ g a b<0) /\ (lab a b = 1%nat -> 0<=f a b) /\ (lab a b = 2%nat -> 0<=g a b).
Proof. unfold lab. destruct (Rlt_dec (g a b) 0); [destruct (Rlt_dec (f a b) 0)|]; repeat split; intros; try discriminate; try lia; try lra. Qed.
Definition pt (n i:nat) := -1+INR i/INR n.
Lemma pt_b n i : (0<n)%nat -> (i<=2*n)%nat -> -1<=pt n i<=1.
Proof. intros Hn Hi. apply lt_0_INR in Hn. apply le_INR in Hi. rewrite mult_INR in Hi. change (INR 2) with 2 in Hi. pose proof (pos_INR i). unfold pt. assert (0<=INR i/INR n) by (apply Rmult_le_pos; [auto|apply Rlt_le,Rinv_0_lt_compat; auto]). assert (INR i/INR n<=2) by (apply Rmult_le_reg_r with (INR n); auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l by lra; lra). lra. Qed.
Lemma pt_s n i : pt n (S i) = pt n i+/INR n. Proof. unfold pt. rewrite S_INR. unfold Rdiv. ring. Qed.
Lemma pt_0 n : pt n 0 = -1. Proof. unfold pt. change (INR 0) with 0. unfold Rdiv. ring. Qed.
Lemma pt_n n : (0<n)%nat -> pt n n = 0 /\ pt n (n+n) = 1. Proof. intro Hn. apply lt_0_INR in Hn. unfold pt. rewrite plus_INR. split; field; lra. Qed.
Lemma pt_neg n i : (0<n)%nat -> (i<=n)%nat -> -1<=pt n i<=0.
Proof. intros Hn Hi. pose proof (pt_b n i Hn ltac:(lia)). split. lra. apply lt_0_INR in Hn. apply le_INR in Hi. unfold pt. assert (INR i/INR n<=1); [|lra]. apply Rmult_le_reg_r with (INR n); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. Qed.
Lemma pt_pos n i : (0<n)%nat -> (n<=i<=2*n)%nat -> 0<=pt n i<=1.
Proof. intros Hn Hi. pose proof (pt_b n i Hn ltac:(lia)). split; [|lra]. apply lt_0_INR in Hn. destruct Hi as [Hi _]. apply le_INR in Hi. unfold pt. assert (1<=INR i/INR n); [|lra]. apply Rmult_le_reg_r with (INR n); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. Qed.
Definition L_ n i j := lab (pt n i) (pt n j).
Lemma existe n : (0<n)%nat -> exists i j, (i<2*n)%nat /\ (j<2*n)%nat /\ (T1 (L_ n) i j = true \/ T2 (L_ n) i j = true).
Proof. intro Hn. apply NNPP. intro A. assert (H: forall i j, (i<2*n)%nat -> (j<2*n)%nat -> T1 (L_ n) i j = false /\ T2 (L_ n) i j = false).
 { intros i j Hi Hj. split; apply not_true_iff_false; intro B; apply A; exists i,j; auto. } pose proof (bord (L_ n) (2*n) H) as B. destruct (pt_n n Hn) as [En E2]. replace (2*n)%nat with (n+n)%nat in * by lia. pose proof (pt_0 n) as E0.
 rewrite (xs_0 (fun i => h_ (L_ n) i 0)) in B. 2: { intros i Hi. unfold h_,L_. rewrite E0. destruct (Ba (pt n i) (pt_b n i Hn ltac:(lia))) as [B1 B2]. destruct (Ba (pt n (S i)) (pt_b n (S i) Hn ltac:(lia))) as [B3 B4]. unfold lab. destruct (Rlt_dec (g (pt n i) (-1)) 0); [|lra]. destruct (Rlt_dec (f (pt n i) (-1)) 0); [|lra]. destruct (Rlt_dec (g (pt n (S i)) (-1)) 0); [|lra]. destruct (Rlt_dec (f (pt n (S i)) (-1)) 0); [|lra]. reflexivity. }
 rewrite (xs_0 (fun i => h_ (L_ n) i (n+n))) in B. 2: { intros i Hi. unfold h_,L_. rewrite E2. pose proof (Ha (pt n i) (pt_b n i Hn ltac:(lia))) as B1. unfold lab at 1. destruct (Rlt_dec (g (pt n i) 1) 0); [lra|]. reflexivity. }
 rewrite (xs_0 (v_ (L_ n) 0)) in B. 2: { intros j Hj. unfold v_,L_. rewrite E0. destruct (le_lt_dec n j) as [G|G]. pose proof (Ga2 (pt n j) (pt_pos n j Hn ltac:(lia))). unfold lab at 1. destruct (Rlt_dec (g (-1) (pt n j)) 0); [lra|]. reflexivity.
   pose proof (Ga1 (pt n j) (pt_neg n j Hn ltac:(lia))). pose proof (Ga1 (pt n (S j)) (pt_neg n (S j) Hn ltac:(lia))). unfold lab. destruct (Rlt_dec (f (-1) (pt n j)) 0); [|lra]. destruct (Rlt_dec (f (-1) (pt n (S j))) 0); [|lra]. destruct (Rlt_dec (g (-1) (pt n j)) 0),(Rlt_dec (g (-1) (pt n (S j))) 0); reflexivity. }
 rewrite xs_s in B. unfold v_ at 1 in B. rewrite (deux (fun j => L_ n (n+n) j) n) in B. 2: { intros j Hj. unfold L_. rewrite E2. pose proof (Dr1 (pt n j) (pt_neg n j Hn Hj)). unfold lab. destruct (Rlt_dec (g 1 (pt n j)) 0); [|lra]. destruct (Rlt_dec (f 1 (pt n j)) 0); lia. }
 rewrite (xs_0 (fun i => v_ (L_ n) (n+n) (n+i))) in B. 2: { intros j Hj. unfold v_,L_. rewrite E2. pose proof (Dr2 (pt n (n+j)) (pt_pos n (n+j) Hn ltac:(lia))). pose proof (Dr2 (pt n (S (n+j))) (pt_pos n (S (n+j)) Hn ltac:(lia))). unfold lab. destruct (Rlt_dec (f 1 (pt n (n+j))) 0); [lra|]. destruct (Rlt_dec (f 1 (pt n (S (n+j)))) 0); [lra|]. destruct (Rlt_dec (g 1 (pt n (n+j))) 0),(Rlt_dec (g 1 (pt n (S (n+j)))) 0); reflexivity. }
 unfold L_ in B. rewrite E2,En,E0 in B. destruct (Ba 1 ltac:(lra)) as [B1 B2]. pose proof (Dr1 0 ltac:(lra)) as B3. pose proof (Dr2 0 ltac:(lra)) as B4. unfold lab in B. destruct (Rlt_dec (g 1 (-1)) 0); [|lra]. destruct (Rlt_dec (f 1 (-1)) 0); [|lra]. destruct (Rlt_dec (g 1 0) 0); [|lra]. destruct (Rlt_dec (f 1 0) 0); [lra|]. discriminate. Qed.
(* une case du damier de finesse n, choisie par une recherche *)
Definition trouve n : nat*nat := match find (fun q => T1 (L_ n) (fst q) (snd q)||T2 (L_ n) (fst q) (snd q)) (list_prod (seq 0 (2*n)) (seq 0 (2*n))) with Some q => q | None => (0,0)%nat end.
Lemma trouve_ok n : (0<n)%nat -> let (i,j) := trouve n in (i<2*n)%nat /\ (j<2*n)%nat /\ (T1 (L_ n) i j = true \/ T2 (L_ n) i j = true).
Proof. intro Hn. unfold trouve. destruct (find _ _) as [[i j]|] eqn:E. apply find_some in E as [E1 E2]. apply in_prod_iff in E1 as [E3 E4]. apply in_seq in E3. apply in_seq in E4. apply orb_true_iff in E2. cbn [fst snd] in E2. repeat split; auto; lia.
 exfalso. destruct (existe n Hn) as [i [j [Hi [Hj H]]]]. pose proof (find_none _ _ E (i,j)) as F. cbn [fst snd] in F. assert (T1 (L_ n) i j||T2 (L_ n) i j = true) as G by (apply orb_true_iff; auto). rewrite F in G. discriminate. apply in_prod_iff. split; apply in_seq; lia. Qed.
Lemma coins n : (0<n)%nat -> let a := pt n (fst (trouve n)) in let b := pt n (snd (trouve n)) in -1<=a<=1 /\ -1<=b<=1 /\ forall c, (c<3)%nat -> exists a' b', a<=a'<=a+/INR n /\ b<=b'<=b+/INR n /\ lab a' b' = c.
Proof. intros Hn a b. pose proof (trouve_ok n Hn) as H. unfold a,b. clear a b. destruct (trouve n) as [i j]. cbn [fst snd]. destruct H as [Hi [Hj H]]. split. apply pt_b; lia. split. apply pt_b; lia. assert (P: 0</INR n) by now apply Rinv_0_lt_compat,lt_0_INR.
 assert (G: forall x y z, (x=0\/y=0\/z=0)%nat /\ (x=1\/y=1\/z=1)%nat /\ (x=2\/y=2\/z=2)%nat -> forall c, (c<3)%nat -> x=c \/ y=c \/ z=c) by (intros x y z [A [B C]]; apply t3; auto).
 assert (K: forall i' j', (i'=i\/i'=S i) -> (j'=j\/j'=S j) -> pt n i<=pt n i'<=pt n i+/INR n /\ pt n j<=pt n j'<=pt n j+/INR n) by (intros i' j' [->| ->] [->| ->]; rewrite ?pt_s; lra).
 intros c Hc. destruct H as [H|H]; apply tri3 in H; try apply lab_; destruct (G _ _ _ H c Hc) as [E|[E|E]].
 - exists (pt n i),(pt n j). destruct (K i j); auto. - exists (pt n (S i)),(pt n j). destruct (K (S i) j); auto. - exists (pt n (S i)),(pt n (S j)). destruct (K (S i) (S j)); auto.
 - exists (pt n i),(pt n j). destruct (K i j); auto. - exists (pt n i),(pt n (S j)). destruct (K i (S j)); auto. - exists (pt n (S i)),(pt n (S j)). destruct (K (S i) (S j)); auto. Qed.
Lemma boule (F:R->R->R) a b : continuous (fun q:U2 => F (fst q) (snd q)) (a,b) -> 0<F a b -> exists d, 0<d /\ forall a' b', Rabs (a'-a)<d -> Rabs (b'-b)<d -> 0<F a' b'.
Proof. intros C P. destruct (proj1 (filterlim_locally _ (F a b)) C (mkposreal _ P)) as [d Hd]. exists d. split. apply cond_pos. intros a' b' H1 H2. specialize (Hd (a',b') (conj H1 H2)). change (Rabs (F a' b'-F a b)<F a b) in Hd. apply Rabs_lt_between in Hd. lra. Qed.
Theorem zero_commun : exists a b, -1<=a<=1 /\ -1<=b<=1 /\ f a b = 0 /\ g a b = 0.
Proof. set (x := fun n => pt (S n) (fst (trouve (S n)))). set (y := fun n => pt (S n) (snd (trouve (S n)))). assert (B: forall n, -1<=x n<=1 /\ -1<=y n<=1) by (intro n; destruct (coins (S n) ltac:(lia)) as [A [B _]]; split; [exact A|exact B]).
 destruct (accu x y (-1) 1 (-1) 1 (fun n => proj1 (B n)) (fun n => proj2 (B n))) as [a [b AC]]. exists a,b.
 assert (Bd: forall z c, (forall e, 0<e -> exists n, Rabs (z n-c)<e) -> (forall n:nat, -1<=z n<=1) -> -1<=c<=1). { intros z c H K. split; apply Rnot_lt_le; intro G. destruct (H (-1-c) ltac:(lra)) as [n Hn]. specialize (K n). apply Rabs_lt_between in Hn. lra. destruct (H (c-1) ltac:(lra)) as [n Hn]. specialize (K n). apply Rabs_lt_between in Hn. lra. }
 split. apply (Bd x). intros e He. destruct (AC e 0%nat He) as [n [_ [H _]]]. now exists n. intro n. apply B. split. apply (Bd y). intros e He. destruct (AC e 0%nat He) as [n [_ [_ H]]]. now exists n. intro n. apply B.
 assert (Pr: forall d c, 0<d -> (c<3)%nat -> exists a' b', Rabs (a'-a)<d /\ Rabs (b'-b)<d /\ lab a' b' = c).
 { intros d c d0 Hc. destruct (nfloor_ex (2/d)) as [N [_ HN]]. apply Rlt_le,Rmult_lt_0_compat; [lra|now apply Rinv_0_lt_compat]. destruct (AC (d/2) (S N) ltac:(lra)) as [n [Hn [H1 H2]]]. destruct (coins (S n) ltac:(lia)) as [_ [_ H3]]. destruct (H3 c Hc) as [a' [b' [A1 [A2 A3]]]]. exists a',b'. fold (x n) in A1. fold (y n) in A2.
   assert (Q: /INR (S n)<d/2). { assert (I: 2/d<INR (S n)). { eapply Rlt_le_trans. exact HN. rewrite <- S_INR. apply le_INR. lia. } assert (J: 0<2/d) by (apply Rmult_lt_0_compat; [lra|now apply Rinv_0_lt_compat]). replace (d/2) with (/(2/d)) by (field; lra). apply Rinv_lt_contravar; auto. apply Rmult_lt_0_compat; lra. }
   apply Rabs_lt_between in H1. apply Rabs_lt_between in H2. repeat split; auto; apply Rabs_def1; lra. }
 assert (Op: forall F:U2->R, forall q, continuous F q -> continuous (fun q => -F q) q) by (intros F q C; apply (continuous_opp (V:=R_NormedModule) F q C)).
 split; apply Rle_antisym; apply Rnot_lt_le; intro G.
 - destruct (boule f a b (Cf_ a b) G) as [d [d0 Hd]]. destruct (Pr d 0%nat d0 ltac:(lia)) as [a' [b' [H1 [H2 H3]]]]. specialize (Hd a' b' H1 H2). destruct (lab_ a' b') as [_ [H4 _]]. destruct (H4 H3). lra.
 - destruct (boule (fun a b => -f a b) a b (Op _ _ (Cf_ a b)) ltac:(lra)) as [d [d0 Hd]]. destruct (Pr d 1%nat d0 ltac:(lia)) as [a' [b' [H1 [H2 H3]]]]. specialize (Hd a' b' H1 H2). destruct (lab_ a' b') as [_ [_ [H4 _]]]. specialize (H4 H3). lra.
 - destruct (boule g a b (Cg_ a b) G) as [d [d0 Hd]]. destruct (Pr d 0%nat d0 ltac:(lia)) as [a' [b' [H1 [H2 H3]]]]. specialize (Hd a' b' H1 H2). destruct (lab_ a' b') as [_ [H4 _]]. destruct (H4 H3). lra.
 - destruct (boule (fun a b => -g a b) a b (Op _ _ (Cg_ a b)) ltac:(lra)) as [d [d0 Hd]]. destruct (Pr d 2%nat d0 ltac:(lia)) as [a' [b' [H1 [H2 H3]]]]. specialize (Hd a' b' H1 H2). destruct (lab_ a' b') as [_ [_ [_ H4]]]. specialize (H4 H3). lra. Qed.
End F.
