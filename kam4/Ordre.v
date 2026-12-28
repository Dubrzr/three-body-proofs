(* Un petit calcul des grandeurs : mo k m j = Y^k s^m x^j, avec Y grand, 0 < s <= 1, 0 <= x <= 1. Chaque borne s'ecrit ainsi. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2. Import ListNotations. Open Scope R_scope.
Definition mo (Y s x:R) (k m j:nat) : R := Y^k*s^m*x^j.
Definition s2 {A} (f:nat->A->R) (p:A) := f 0%nat p+f 1%nat p.
Definition s4 {A} (f:nat->A->R) (p:A) := f 0%nat p+f 1%nat p+f 2%nat p+f 3%nat p.
Section O.
Variables (Y s xi:R). Hypotheses (HY:4<=Y)(Hs:0<s<=1)(Hx:0<=xi<=1).
Notation mo := (mo Y s xi).
Lemma pw1 y n m : 0<=y<=1 -> (n<=m)%nat -> 0<=y^m<=y^n. Proof. intros H L. split. apply pow_le; lra. replace m with (n+(m-n))%nat by lia. rewrite pow_add. rewrite <- (Rmult_1_r (y^n)) at 2. apply Rmult_le_compat_l. apply pow_le; lra. rewrite <- (pow1 (m-n)). apply pow_incr; lra. Qed.
Lemma mo0 k m j : 0<=mo k m j. Proof. unfold Ordre.mo. repeat apply Rmult_le_pos; apply pow_le; lra. Qed.
Lemma mo_le k m j k' m' j' : (k<=k')%nat -> (m'<=m)%nat -> (j'<=j)%nat -> mo k m j<=mo k' m' j'.
Proof. intros H1 H2 H3. unfold Ordre.mo. apply Rmult_le_compat; [apply Rmult_le_pos; apply pow_le; lra|apply pow_le; lra| |apply pw1; auto]. apply Rmult_le_compat; [apply pow_le; lra|apply pow_le; lra| |apply pw1; auto; lra]. apply Rle_pow; auto. lra. Qed.
Lemma mo_mul k m j k' m' j' : mo k m j*mo k' m' j' = mo (k+k') (m+m') (j+j'). Proof. unfold Ordre.mo. rewrite !pow_add. ring. Qed.
Lemma mo_S k m j : Y*mo k m j = mo (S k) m j. Proof. unfold Ordre.mo. cbn [pow]. ring. Qed.
Lemma mo_4 k m j : 4*mo k m j<=mo (S k) m j. Proof. rewrite <- mo_S. apply Rmult_le_compat_r. apply mo0. lra. Qed.
Lemma mo_1 : 1 = mo 0 0 0. Proof. unfold Ordre.mo. cbn. ring. Qed. Lemma mo_Y : Y = mo 1 0 0. Proof. unfold Ordre.mo. cbn. ring. Qed.
Section A.
Context {P:Type} {b:(P->R)->R->Prop}. Hypothesis A : calg b.
Lemma O_w f k m j k' m' j' : b f (mo k m j) -> (k<=k')%nat -> (m'<=m)%nat -> (j'<=j)%nat -> b f (mo k' m' j'). Proof. intros H H1 H2 H3. apply (b_le A _ (mo k m j)); auto. now apply mo_le. Qed.
Lemma O_m f g k m j k' m' j' : b f (mo k m j) -> b g (mo k' m' j') -> b (fun p => f p*g p) (mo (k+k') (m+m') (j+j')). Proof. intros H K. rewrite <- mo_mul. now apply (ca_mul _ A). Qed.
Lemma O_p f g k m j : b f (mo k m j) -> b g (mo k m j) -> b (fun p => f p+g p) (mo (S k) m j). Proof. intros H K. apply (b_le A _ (mo k m j+mo k m j)). pose proof (mo_4 k m j). pose proof (mo0 k m j). lra. now apply (ca_add _ A). Qed.
Lemma O_n f g k m j : b f (mo k m j) -> b g (mo k m j) -> b (fun p => f p-g p) (mo (S k) m j). Proof. intros H K. apply (b_le A _ (mo k m j+mo k m j)). pose proof (mo_4 k m j). pose proof (mo0 k m j). lra. now apply (b_sub A). Qed.
Lemma O_o f k m j : b f (mo k m j) -> b (fun p => -f p) (mo k m j). Proof. apply (b_opp A). Qed.
Lemma O_2 (f:nat->P->R) k m j : (forall c, (c<2)%nat -> b (f c) (mo k m j)) -> b (s2 f) (mo (S k) m j). Proof. intro H. unfold s2. apply O_p; apply H; lia. Qed.
Lemma O_4 (f:nat->P->R) k m j : (forall c, (c<4)%nat -> b (f c) (mo k m j)) -> b (s4 f) (mo (S k) m j).
Proof. intro H. unfold s4. apply (b_le A _ (mo k m j+mo k m j+mo k m j+mo k m j)). pose proof (mo_4 k m j). lra. apply (ca_add _ A (fun p => f 0%nat p+f 1%nat p+f 2%nat p)); [|apply H; lia]. apply (ca_add _ A (fun p => f 0%nat p+f 1%nat p)); [|apply H; lia]. apply (ca_add _ A); apply H; lia. Qed.
End A.
(* coefficients vus comme fonctions, derivees, petits diviseurs *)
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Notation bd := (@bd L cb).
Lemma bd_co r f M : cb f M -> bd r (fun p => f (fst p)) M.
Proof. intro H. exists (fun n => match n with O => [Tm (0,0)%Z f (fun _ => 0) M] | _ => [] end). split; [|split].
 - intros [|n]; [|apply okl_n]. apply okl_c; [|apply okl_n]. exists M,0. cbn [ta tb tm]. split. exact H. split. apply (b_0 C). lra.
 - intro p. match goal with |- ser ?g _ => apply (ser_val g (g 0%nat)); [apply (ser_un g); reflexivity|] end. unfold evl,ev,ph. cbn. rewrite !Rmult_0_l,!Rplus_0_r,cos_0. ring.
 - exists M. split; [|lra]. match goal with |- ser ?g _ => apply (ser_val g (g 0%nat)); [apply (ser_un g); reflexivity|] end. unfold wl,nf. cbn. rewrite Rmult_0_r,exp_0. ring. Qed.
Lemma bd_r r r' f M : 0<=r'<=r -> bd r f M -> bd r' f M.
Proof. intros Hr [q [O [HF [W [HW E]]]]]. exists q. split; auto. split; auto. assert (B: forall n, wl r' (q n)<=wl r (q n)). { intro n. specialize (O n). induction (q n) as [|t l IH]; cbn [wl fold_right]. lra. fold (wl r' l) (wl r l). apply Rplus_le_compat. apply Rmult_le_compat_l. apply (okt0 C),O. now left. assert (E1: r'*nf (tk t)<=r*nf (tk t)) by (apply Rmult_le_compat_r; [apply nf0|lra]). destruct E1 as [E1| ->]. now apply Rlt_le,exp_increasing. lra. apply IH. intros u Hu. apply O. now right. }
 destruct (ser_ex (fun n => wl r' (q n)) (fun n => wl r (q n)) W) as [Z [HZ BZ]]; auto. intro n. rewrite Rabs_right. apply B. apply Rle_ge,(wl0 C),O. exists Z. split; auto. pose proof (Rle_abs Z). lra. Qed.
Definition vc (c:nat) : R*R := match c with O => (1,0) | _ => (0,1) end.
Definition isd (c:nat) (F G:L*(R*R)->R) := forall l x t, is_derive (fun t => F (l,along x (vc c) t)) t (G (l,along x (vc c) t)).
Lemma vc1 c : Rabs (fst (vc c))<=1 /\ Rabs (snd (vc c))<=1. Proof. destruct c; cbn; rewrite ?Rabs_R1,?Rabs_R0; lra. Qed.
Lemma along2 x v t u : along (along x v t) v u = along x v (t+u). Proof. unfold along. cbn. f_equal; ring. Qed.
Lemma along0 x v : along x v 0 = x. Proof. unfold along. destruct x. cbn. f_equal; ring. Qed.
Lemma O_d r d c F k m j : 0<d<=r -> /d<=Y -> bd r F (mo k m j) -> exists G, bd (r-d) G (mo (S k) m j) /\ isd c F G.
Proof. intros Hd HdY H. destruct (vc1 c) as [v1 v2]. destruct (bd_der C r d F _ (vc c) Hd v1 v2 H) as [G [HG DG]]. exists G. split. eapply (b_le_ (cb:=cb)); [|exact HG]. rewrite <- mo_S. apply Rmult_le_compat_r; auto. apply mo0.
 intros l x0 t. pose proof (DG l (along x0 (vc c) t)) as D. apply (is_derive_ext (fun u => (fun h => F (l,along (along x0 (vc c) t) (vc c) h)) (u-t))). intro u. cbv beta. rewrite along2. do 3 f_equal. ring.
 replace (G (l,along x0 (vc c) t)) with (1*G (l,along x0 (vc c) t)) by ring. apply (is_derive_comp (fun h => F (l,along (along x0 (vc c) t) (vc c) h)) (fun u => u-t)). now rewrite Rminus_eq_0. auto_derive; auto; ring. Qed.
Lemma isd_uni c F G G' : isd c F G -> isd c F G' -> forall p, G p = G' p.
Proof. intros H K [l x0]. specialize (H l x0 0). specialize (K l x0 0). rewrite along0 in H,K. rewrite <- (is_derive_unique _ _ _ H). now apply is_derive_unique. Qed.
Lemma isd_ext c F F' G G' : (forall p, F p = F' p) -> (forall p, G p = G' p) -> isd c F G -> isd c F' G'. Proof. intros E E' H l x0 t. rewrite <- E'. apply (is_derive_ext (fun t => F (l,along x0 (vc c) t))); auto. Qed.
Lemma isd_p c F G F' G' : isd c F G -> isd c F' G' -> isd c (fun p => F p+F' p) (fun p => G p+G' p). Proof. intros H K l x0 t. apply (is_derive_plus (V:=R_NormedModule) (fun t => F (l,along x0 (vc c) t)) (fun t => F' (l,along x0 (vc c) t))); auto. Qed.
Lemma isd_n c F G F' G' : isd c F G -> isd c F' G' -> isd c (fun p => F p-F' p) (fun p => G p-G' p). Proof. intros H K l x0 t. apply (is_derive_minus (V:=R_NormedModule) (fun t => F (l,along x0 (vc c) t)) (fun t => F' (l,along x0 (vc c) t))); auto. Qed.
(* parite : la derivee d'une fonction paire autour d'un point est impaire autour de ce point *)
Lemma isd_par c F G (w:L->R*R) e : isd c F G -> (forall l x, F (l,ref (w l) x) = e*F (l,x)) -> forall l x, G (l,ref (w l) x) = -e*G (l,x).
Proof. intros H E l x0. pose proof (H l (ref (w l) x0) 0) as D1. pose proof (H l x0 0) as D2. rewrite along0 in D1,D2.
 assert (D3: is_derive (fun t => F (l,along (ref (w l) x0) (vc c) t)) 0 (-e*G (l,x0))). { apply (is_derive_ext (fun t => e*(fun u => F (l,along x0 (vc c) u)) (-t))). intro t. cbv beta. rewrite <- E. do 3 f_equal. unfold ref,along. cbn. f_equal; ring. replace (-e*G (l,x0)) with (e*(-1*G (l,x0))) by ring. apply (is_derive_scal (fun t => (fun u => F (l,along x0 (vc c) u)) (-t))). apply (is_derive_comp (fun u => F (l,along x0 (vc c) u)) (fun t => -t)). now rewrite Ropp_0. auto_derive; auto; ring. }
 rewrite <- (is_derive_unique _ _ _ D1). now apply is_derive_unique. Qed.
Lemma ref0 x0 : ref (0,0) x0 = neg x0. Proof. unfold ref,neg. cbn. f_equal; ring. Qed.
End O.
