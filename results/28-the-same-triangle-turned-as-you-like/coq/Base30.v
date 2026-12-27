(* Trois corps dans le plan, en positions relatives : a = q1-q2, b = q3-q2.  Les trois cotes, l'energie cinetique, le potentiel (avec une petite force forte dl), les accelerations. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26. Open Scope R_scope.
Ltac eqR := match goal with |- @eq _ ?a ?b => change (@eq R a b) end.
Definition s1 (e:nat) (x:nat->R) := match e with 0%nat => x 0%nat | 1%nat => x 2%nat | _ => x 0%nat-x 2%nat end.
Definition s2 (e:nat) (x:nat->R) := match e with 0%nat => x 1%nat | 1%nat => x 3%nat | _ => x 1%nat-x 3%nat end.
Definition ns e x := nr (s1 e x) (s2 e x).
Lemma t3 (P:nat->Prop) : P 0%nat -> P 1%nat -> P 2%nat -> forall e, (e<3)%nat -> P e. Proof. intros A B C [|[|[|e]]] H; auto; lia. Qed.
Lemma q4 (P:nat->Prop) : P 0%nat -> P 1%nat -> P 2%nat -> P 3%nat -> forall e, (e<4)%nat -> P e. Proof. intros A B C D [|[|[|[|e]]]] H; auto; lia. Qed.
Lemma ns0 e x : 0<=ns e x. Proof. apply nr0. Qed.
Lemma ns2 e x : ns e x*ns e x = s1 e x^2+s2 e x^2. Proof. apply nr2. Qed.
Definition ext4 (x y:nat->R) := forall i, (i<4)%nat -> x i = y i.
Lemma s_ext e x y : ext4 x y -> s1 e x = s1 e y /\ s2 e x = s2 e y /\ ns e x = ns e y.
Proof. intro H. assert (A: s1 e x = s1 e y) by (destruct e as [|[|e]]; cbn [s1]; rewrite ?(H 0%nat),?(H 2%nat) by lia; auto). assert (B: s2 e x = s2 e y) by (destruct e as [|[|e]]; cbn [s2]; rewrite ?(H 1%nat),?(H 3%nat) by lia; auto). split; auto. split; auto. unfold ns. now rewrite A,B. Qed.
Section M.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Definition mu (e:nat) := match e with 0%nat => m1*m2 | 1%nat => m2*m3 | _ => m1*m3 end.
Definition Ms := m1+m2+m3.
Lemma mu0 e : 0<mu e. Proof. destruct e as [|[|e]]; cbn [mu]; now apply Rmult_lt_0_compat. Qed.
Lemma Ms0 : 0<Ms. Proof. unfold Ms. lra. Qed.
Definition tr (f:nat->R) := f 0%nat+f 1%nat+f 2%nat.
Lemma tr_un f e : (forall e, (e<3)%nat -> 0<=f e) -> (e<3)%nat -> f e<=tr f.
Proof. intros H. pose proof (H 0%nat ltac:(lia)). pose proof (H 1%nat ltac:(lia)). pose proof (H 2%nat ltac:(lia)). revert e. unfold tr. apply t3; lra. Qed.
Lemma tr_le f g : (forall e, (e<3)%nat -> f e<=g e) -> tr f<=tr g. Proof. intro H. unfold tr. pose proof (H 0%nat ltac:(lia)). pose proof (H 1%nat ltac:(lia)). pose proof (H 2%nat ltac:(lia)). lra. Qed.
Lemma tr_pos f : (forall e, (e<3)%nat -> 0<=f e) -> 0<=tr f. Proof. intro H. unfold tr. pose proof (H 0%nat ltac:(lia)). pose proof (H 1%nat ltac:(lia)). pose proof (H 2%nat ltac:(lia)). lra. Qed.
Definition Dq (x y:nat->R) := tr (fun e => mu e*(s1 e x*s1 e y+s2 e x*s2 e y))/Ms.
Definition Kq (x:nat->R) := tr (fun e => mu e*(s1 e x^2+s2 e x^2))/(2*Ms).
Definition phi dl (n:R) := /n^3+2*dl*/n^4.
Definition W dl x := tr (fun e => mu e*(/ns e x+dl*/ns e x^2)).
Definition acc dl (x:nat->R) (i:nat) := let f e := phi dl (ns e x) in match i with
 | 0%nat => -(m1+m2)*(f 0%nat*x 0%nat)-m3*(f 2%nat*(x 0%nat-x 2%nat))-m3*(f 1%nat*x 2%nat)
 | 1%nat => -(m1+m2)*(f 0%nat*x 1%nat)-m3*(f 2%nat*(x 1%nat-x 3%nat))-m3*(f 1%nat*x 3%nat)
 | 2%nat => m1*(f 2%nat*(x 0%nat-x 2%nat))-(m2+m3)*(f 1%nat*x 2%nat)-m1*(f 0%nat*x 0%nat)
 | _ => m1*(f 2%nat*(x 1%nat-x 3%nat))-(m2+m3)*(f 1%nat*x 3%nat)-m1*(f 0%nat*x 1%nat) end.
Definition dW dl x y := -tr (fun e => mu e*(phi dl (ns e x)*(s1 e x*s1 e y+s2 e x*s2 e y))).
Lemma Dacc dl x y : Dq (acc dl x) y = dW dl x y.
Proof. pose proof Ms0 as H. unfold Dq,dW,tr. cbn [s1 s2 mu acc]. generalize (phi dl (ns 0 x)) (phi dl (ns 1 x)) (phi dl (ns 2 x)). intros f0 f1 f2. unfold Ms in *. field. lra. Qed.
Lemma Kq0 x : 0<=Kq x.
Proof. unfold Kq. apply Rmult_le_pos; [|apply Rlt_le,Rinv_0_lt_compat; pose proof Ms0; lra]. apply tr_pos. intros e _. apply Rmult_le_pos. apply Rlt_le,mu0. nra. Qed.
Lemma Kq_lin x y t z : (forall i, (i<4)%nat -> z i = x i+t*y i) -> Kq z = Kq x+t*Dq x y+t^2*Kq y.
Proof. intro H. pose proof Ms0. unfold Kq,Dq,tr. cbn [s1 s2]. rewrite !H by lia. field. unfold Ms in *. lra. Qed.
Lemma Dq_xx x : Dq x x = 2*Kq x. Proof. pose proof Ms0. unfold Kq,Dq,tr. field. lra. Qed.
Lemma Kq_s e x : (e<3)%nat -> mu e*(s1 e x^2+s2 e x^2)<=2*Ms*Kq x.
Proof. intro H. pose proof Ms0. unfold Kq. replace (2*Ms*(tr (fun e => mu e*(s1 e x^2+s2 e x^2))/(2*Ms))) with (tr (fun e => mu e*(s1 e x^2+s2 e x^2))) by (field; lra). apply (tr_un (fun e => mu e*(s1 e x^2+s2 e x^2))); auto. intros. apply Rmult_le_pos. apply Rlt_le,mu0. nra. Qed.
Lemma Kq_n e x : (e<3)%nat -> ns e x^2<=2*Ms/mu e*Kq x.
Proof. intro H. pose proof (Kq_s e x H). pose proof (mu0 e). replace (ns e x^2) with (ns e x*ns e x) by ring. rewrite ns2. apply (Rmult_le_reg_l (mu e)); auto. replace (mu e*(2*Ms/mu e*Kq x)) with (2*Ms*Kq x) by (field; lra). lra. Qed.
Lemma Dq_nul x : (forall y, Dq x y = 0) -> forall i, (i<4)%nat -> x i = 0.
Proof. intro H. pose proof (H x) as E. rewrite Dq_xx in E. assert (K: Kq x = 0) by lra. pose proof (Kq_s 0 x ltac:(lia)) as A. pose proof (Kq_s 1 x ltac:(lia)) as B. rewrite K in A,B. pose proof (mu0 0). pose proof (mu0 1). cbn [s1 s2] in A,B.
 assert (x 0%nat^2+x 1%nat^2 <= 0) by nra. assert (x 2%nat^2+x 3%nat^2<=0) by nra. apply q4; nra. Qed.
Lemma W_ext dl x y : ext4 x y -> W dl x = W dl y. Proof. intro H. unfold W,tr. destruct (s_ext 0 x y H) as [_ [_ ->]]. destruct (s_ext 1 x y H) as [_ [_ ->]]. now destruct (s_ext 2 x y H) as [_ [_ ->]]. Qed.
Lemma Kq_ext x y : ext4 x y -> Kq x = Kq y. Proof. intro H. unfold Kq,tr. destruct (s_ext 0 x y H) as [-> [-> _]]. destruct (s_ext 1 x y H) as [-> [-> _]]. now destruct (s_ext 2 x y H) as [-> [-> _]]. Qed.
Lemma acc_ext dl x y : ext4 x y -> forall i, (i<4)%nat -> acc dl x i = acc dl y i. Proof. intros H. unfold acc. destruct (s_ext 0 x y H) as [_ [_ ->]]. destruct (s_ext 1 x y H) as [_ [_ ->]]. destruct (s_ext 2 x y H) as [_ [_ ->]]. apply q4; rewrite !H by lia; reflexivity. Qed.
(* la derivee du potentiel le long d'un chemin *)
Lemma dns (x:R->nat->R) (x':nat->R) e t : (forall i, (i<4)%nat -> is_derive (fun t => x t i) t (x' i)) -> is_derive (fun t => s1 e (x t)) t (s1 e x') /\ is_derive (fun t => s2 e (x t)) t (s2 e x').
Proof. intro H. destruct e as [|[|e]]; cbn [s1 s2]; split; try (apply H; lia); apply (is_derive_minus (V:=R_NormedModule)); apply H; lia. Qed.
Lemma dW_ dl (x:R->nat->R) (x':nat->R) t : (forall i, (i<4)%nat -> is_derive (fun t => x t i) t (x' i)) -> (forall e, (e<3)%nat -> 0<ns e (x t)) -> is_derive (fun t => W dl (x t)) t (dW dl (x t) x').
Proof. intros H P. assert (Q: forall e, (e<3)%nat -> is_derive (fun t => mu e*(/ns e (x t)+dl*/ns e (x t)^2)) t (-(mu e*(phi dl (ns e (x t))*(s1 e (x t)*s1 e x'+s2 e (x t)*s2 e x'))))).
 { intros e He. destruct (dns x x' e t H) as [A B]. pose proof (dnr _ _ t _ _ A B (P e He)) as D. fold (ns e (x t)) in D. pose proof (P e He) as p0. evar_last. apply (is_derive_scal (fun t => /ns e (x t)+dl*/ns e (x t)^2) t (mu e)).
   apply (is_derive_plus (V:=R_NormedModule)). apply (is_derive_inv (fun t => ns e (x t))). exact D. lra. apply (is_derive_scal (fun t => /ns e (x t)^2) t dl). apply (is_derive_inv (fun t => ns e (x t)^2)). apply (is_derive_pow (fun t => ns e (x t)) 2). exact D. apply pow_nonzero. lra.
   unfold phi,plus; simpl. change (nr (s1 e (x t)) (s2 e (x t))) with (ns e (x t)). field. lra. }
 unfold W,dW,tr. evar_last. apply (is_derive_plus (V:=R_NormedModule)). apply (is_derive_plus (V:=R_NormedModule)). apply (Q 0%nat ltac:(lia)). apply (Q 1%nat ltac:(lia)). apply (Q 2%nat ltac:(lia)). unfold plus; simpl. eqR. ring. Qed.
Lemma dK_ (v:R->nat->R) (v':nat->R) t : (forall i, (i<4)%nat -> is_derive (fun t => v t i) t (v' i)) -> is_derive (fun t => Kq (v t)) t (Dq (v t) v').
Proof. intro H. pose proof Ms0 as m0. assert (Q: forall e, (e<3)%nat -> is_derive (fun t => mu e*(s1 e (v t)^2+s2 e (v t)^2)) t (2*(mu e*(s1 e (v t)*s1 e v'+s2 e (v t)*s2 e v')))).
 { intros e He. destruct (dns v v' e t H) as [A B]. evar_last. apply (is_derive_scal (fun t => s1 e (v t)^2+s2 e (v t)^2) t (mu e)). apply (is_derive_plus (V:=R_NormedModule)). apply (dcar (fun t => s1 e (v t))). exact A. apply (dcar (fun t => s2 e (v t))). exact B. unfold plus; simpl. eqR. ring. }
 unfold Kq,Dq,tr. apply (is_derive_ext (fun t => /(2*Ms)*(mu 0*(s1 0 (v t)^2+s2 0 (v t)^2)+mu 1*(s1 1 (v t)^2+s2 1 (v t)^2)+mu 2*(s1 2 (v t)^2+s2 2 (v t)^2)))). intro; cbv beta; unfold Rdiv; eqR; ring. evar_last. apply is_derive_scal. apply (is_derive_plus (V:=R_NormedModule)). apply (is_derive_plus (V:=R_NormedModule)). apply (Q 0%nat ltac:(lia)). apply (Q 1%nat ltac:(lia)). apply (Q 2%nat ltac:(lia)). unfold plus; simpl. eqR. field. lra. Qed.
Lemma W0 dl x : 0<=dl -> (forall e, (e<3)%nat -> 0<ns e x) -> forall e, (e<3)%nat -> 0<mu e*/ns e x /\ mu e*/ns e x<=W dl x /\ mu e*(dl*/ns e x^2)<=W dl x.
Proof. intros D P e He. assert (Q: forall e, (e<3)%nat -> 0<mu e*/ns e x /\ 0<=mu e*(dl*/ns e x^2)). { intros f Hf. pose proof (P f Hf) as p. pose proof (mu0 f). assert (0</ns f x) by now apply Rinv_0_lt_compat. assert (0</ns f x^2) by (apply Rinv_0_lt_compat; nra). split. nra. apply Rmult_le_pos. lra. nra. }
 assert (L: mu e*(/ns e x+dl*/ns e x^2)<=W dl x). { apply (tr_un (fun e => mu e*(/ns e x+dl*/ns e x^2))); auto. intros f Hf. destruct (Q f Hf). lra. } destruct (Q e He). split; auto. split; lra. Qed.
End M.
