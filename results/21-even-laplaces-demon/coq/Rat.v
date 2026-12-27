(* Les fractions rationnelles d'une variable, sur un intervalle : operations, racines en nombre fini, signe constant loin des racines. *)
From Coq Require Import Reals Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot. Import ListNotations. Open Scope R_scope.
Fixpoint pe (P:list R) (s:R) : R := match P with [] => 0 | a::P => a+s*pe P s end.
Fixpoint padd (P Q:list R) : list R := match P,Q with [],_ => Q | _,[] => P | a::P,b::Q => (a+b)::padd P Q end.
Definition psc (c:R) (P:list R) := map (Rmult c) P.
Fixpoint pmu (P Q:list R) : list R := match P with [] => [] | a::P => padd (psc a Q) (0::pmu P Q) end.
Lemma pe_add P : forall Q s, pe (padd P Q) s = pe P s+pe Q s.
Proof. induction P as [|a P IH]; intros [|b Q] s; cbn [padd pe]; try ring. rewrite IH. ring. Qed.
Lemma pe_sc c P s : pe (psc c P) s = c*pe P s. Proof. induction P as [|a P IH]; cbn [psc map pe]. ring. fold (psc c P). rewrite IH. ring. Qed.
Lemma pe_mu P Q s : pe (pmu P Q) s = pe P s*pe Q s. Proof. induction P as [|a P IH]; cbn [pmu pe]. ring. rewrite pe_add,pe_sc. cbn [pe]. rewrite IH. ring. Qed.
Lemma pe_c P s : continuous (pe P) s.
Proof. induction P as [|a P IH]; cbn [pe]. apply continuous_const. apply (continuous_plus (fun _ => a) (fun s => s*pe P s)). apply continuous_const. apply (continuous_mult (fun s => s) (pe P)). apply continuous_id. exact IH. Qed.
Lemma padd_len P : forall Q, length (padd P Q) = Nat.max (length P) (length Q).
Proof. induction P as [|a P IH]; intros [|b Q]; cbn [padd length]; auto. rewrite IH. lia. Qed.
Lemma fact P z : exists Q, length Q = pred (length P) /\ forall s, pe P s-pe P z = (s-z)*pe Q s.
Proof. induction P as [|a P [Q [L E]]]. exists []. split; auto. intro s. simpl. ring. exists (padd P (psc z Q)). split. rewrite padd_len. unfold psc. rewrite map_length,L. simpl. lia. intro s. rewrite pe_add,pe_sc. cbn [pe]. replace (a+s*pe P s-(a+z*pe P z)) with ((s-z)*pe P s+z*(pe P s-pe P z)) by ring. rewrite E. ring. Qed.
Lemma racines P : (forall s, pe P s = 0) \/ exists Z, forall s, pe P s = 0 -> In s Z.
Proof. remember (length P) as n eqn:En. assert (L: (length P<=n)%nat) by lia. clear En. revert P L. induction n as [|n IH]; intros P L. destruct P; [now left|simpl in L; lia].
 destruct (classic (exists z, pe P z = 0)) as [[z Hz]|N]; [|right; exists []; intros s Hs; apply N; now exists s]. destruct (fact P z) as [Q [LQ E]]. destruct (IH Q ltac:(lia)) as [A|[Z HZ]].
 - left. intro s. specialize (E s). rewrite A,Hz in E. lra. - right. exists (z::Z). intros s Hs. specialize (E s). rewrite Hs,Hz in E. assert (M: (s-z)*pe Q s = 0) by lra. apply Rmult_integral in M as [M|M]. left. lra. right. now apply HZ. Qed.
(* f est une fraction rationnelle, definie partout, sur l'intervalle [a, b] *)
Definition Rat (f:R->R) (a b:R) := exists P Q, forall s, a<=s<=b -> pe Q s<>0 /\ f s = pe P s/pe Q s.
Lemma rat_inc f a b a' b' : a<=a' -> b'<=b -> Rat f a b -> Rat f a' b'. Proof. intros H K [P [Q E]]. exists P,Q. intros s Hs. apply E. lra. Qed.
Lemma rat_ext f g a b : (forall s, a<=s<=b -> g s = f s) -> Rat f a b -> Rat g a b. Proof. intros H [P [Q E]]. exists P,Q. intros s Hs. rewrite H by auto. now apply E. Qed.
Lemma rat_c c a b : Rat (fun _ => c) a b. Proof. exists [c],[1]. intros s _. simpl. split. lra. field; lra. Qed.
Lemma rat_id a b : Rat (fun s => s) a b. Proof. exists [0;1],[1]. intros s _. simpl. split. lra. field; lra. Qed.
Lemma rat_p f g a b : Rat f a b -> Rat g a b -> Rat (fun s => f s+g s) a b.
Proof. intros [P [Q E]] [P' [Q' E']]. exists (padd (pmu P Q') (pmu P' Q)),(pmu Q Q'). intros s Hs. destruct (E s Hs) as [n1 ->],(E' s Hs) as [n2 ->]. rewrite pe_add,!pe_mu. split. now apply Rmult_integral_contrapositive_currified. field. auto. Qed.
Lemma rat_m f g a b : Rat f a b -> Rat g a b -> Rat (fun s => f s*g s) a b.
Proof. intros [P [Q E]] [P' [Q' E']]. exists (pmu P P'),(pmu Q Q'). intros s Hs. destruct (E s Hs) as [n1 ->],(E' s Hs) as [n2 ->]. rewrite !pe_mu. split. now apply Rmult_integral_contrapositive_currified. field. auto. Qed.
Lemma rat_o f g a b : Rat f a b -> Rat g a b -> Rat (fun s => f s-g s) a b.
Proof. intros H K. apply (rat_ext (fun s => f s+(-1)*g s)). intros; ring. apply rat_p; auto. apply (rat_m (fun _ => -1) g); auto. apply rat_c. Qed.
(* une fraction rationnelle est nulle, ou n'a qu'un nombre fini de zeros ; loin d'eux, son inverse est une fraction rationnelle et son signe ne change pas *)
Lemma zeros f a b : Rat f a b -> (forall s, a<=s<=b -> f s = 0) \/ exists Z, forall s, a<=s<=b -> f s = 0 -> In s Z.
Proof. intros [P [Q E]]. destruct (racines P) as [A|[Z HZ]]. left. intros s Hs. destruct (E s Hs) as [_ ->]. rewrite A. unfold Rdiv. ring. right. exists Z. intros s Hs F0. destruct (E s Hs) as [n1 F1]. rewrite F0 in F1. apply HZ. apply Rmult_eq_reg_r with (/pe Q s). unfold Rdiv in F1. lra. now apply Rinv_neq_0_compat. Qed.
Lemma rat_i f a b : Rat f a b -> (forall s, a<=s<=b -> f s<>0) -> Rat (fun s => /f s) a b.
Proof. intros [P [Q E]] N. exists Q,P. intros s Hs. destruct (E s Hs) as [n1 F1]. specialize (N s Hs). assert (n2: pe P s<>0) by (intro Z; apply N; rewrite F1,Z; unfold Rdiv; ring). split; auto. rewrite F1. field. auto. Qed.
Lemma rat_cont f a b s : Rat f a b -> a<s<b -> continuous f s.
Proof. intros [P [Q E]] Hs. destruct (E s ltac:(lra)) as [n1 _]. apply (continuous_ext_loc _ (fun s => pe P s/pe Q s)). assert (d0: 0<Rmin (s-a) (b-s)) by (apply Rmin_pos; lra). exists (mkposreal _ d0). intros y Hy. change (Rabs (y-s)<Rmin (s-a) (b-s)) in Hy. pose proof (Rmin_l (s-a) (b-s)). pose proof (Rmin_r (s-a) (b-s)). apply Rabs_lt_between in Hy. symmetry. apply E. lra.
 unfold Rdiv. apply (continuous_mult (pe P) (fun s => /pe Q s)). apply pe_c. apply (continuous_comp (pe Q) Rinv). apply pe_c. now apply continuous_Rinv. Qed.
Lemma signe f a b : a<b -> Rat f a b -> (forall s, a<=s<=b -> f s<>0) -> (forall s, a<=s<=b -> f s<0) \/ (forall s, a<=s<=b -> ~f s<0).
Proof. intros ab [P [Q E]] N. destruct (classic (exists s, a<=s<=b /\ f s<0)) as [[u [Hu Fu]]|A]; [|right; intros s Hs F1; apply A; now exists s]. left. intros s Hs. apply Rnot_le_lt. intro F1. assert (F2: 0<f s) by (specialize (N s Hs); lra).
 set (g := fun s => pe P s*pe Q s). assert (Sg: forall s, a<=s<=b -> g s = f s*(pe Q s*pe Q s)) by (intros x Hx; destruct (E x Hx) as [n1 ->]; unfold g; field; auto). assert (Cg: forall x, continuous g x) by (intro x; apply (continuous_mult (pe P) (pe Q)); apply pe_c).
 assert (Q2: forall x, a<=x<=b -> 0<pe Q x*pe Q x) by (intros x Hx; destruct (E x Hx) as [n1 _]; destruct (Rdichotomy _ _ n1); nra).
 assert (Gu: g u<0) by (rewrite Sg by auto; specialize (Q2 u Hu); nra). assert (Gs: 0<g s) by (rewrite Sg by auto; specialize (Q2 s Hs); nra).
 destruct (IVT_gen g u s 0) as [x [Hx Ex]]. intro x. apply continuity_pt_filterlim. apply Cg. unfold Rmin,Rmax. destruct (Rle_dec (g u) (g s)); lra. assert (Hx2: a<=x<=b) by (unfold Rmin,Rmax in Hx; destruct (Rle_dec u s); lra). rewrite Sg in Ex by auto. specialize (Q2 x Hx2). specialize (N x Hx2). apply Rmult_integral in Ex as [Ex|Ex]; [auto|lra]. Qed.
