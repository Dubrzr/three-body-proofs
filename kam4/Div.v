(* Derivee des sommes d'ondes, et petits diviseurs : couper une fonction en deux fonctions paires (ou impaires), l'une autour de 0, l'autre autour de -om/2. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv. Import ListNotations. Open Scope R_scope.
Lemma ph_nf k v : Rabs (fst v)<=1 -> Rabs (snd v)<=1 -> Rabs (ph k v)<=nf k.
Proof. intros H K. unfold ph,nf. rewrite plus_IZR,!abs_IZR. eapply Rle_trans. apply Rabs_triang. rewrite !Rabs_mult. pose proof (Rabs_pos (IZR (fst k))). pose proof (Rabs_pos (IZR (snd k))). assert (Rabs (IZR (fst k))*Rabs (fst v)<=Rabs (IZR (fst k))*1) by (apply Rmult_le_compat_l; auto). assert (Rabs (IZR (snd k))*Rabs (snd v)<=Rabs (IZR (snd k))*1) by (apply Rmult_le_compat_l; auto). lra. Qed.
Lemma dpe (K:R) n (y:R) : is_derive (fun x => K*exp x-x^(S n)) y (K*exp y-INR (S n)*y^n).
Proof. auto_derive. auto. change (match n with 0%nat => 1 | S _ => INR n+1 end) with (INR (S n)). ring. Qed.
(* x^n <= n! e^x *)
Lemma pow_exp n : forall x, 0<=x -> x^n<=INR (fact n)*exp x.
Proof. induction n as [|n IH]; intros x Hx. cbn. pose proof (exp_ineq1_le x). lra.
 (* la fonction (n+1)! e^x - x^(n+1) est croissante et positive en 0 *)
 destruct (Req_dec x 0) as [->|N]. rewrite pow_ne_zero by lia. apply Rmult_le_pos. apply pos_INR. apply Rlt_le,exp_pos.
 destruct (MVT_gen (fun x => INR (fact (S n))*exp x-x^(S n)) 0 x (fun x => INR (fact (S n))*exp x-INR (S n)*x^n)) as [c [Hc E]].
 - intros y _. apply dpe.
 - intros y _. apply derivable_continuous_pt. exists (INR (fact (S n))*exp y-INR (S n)*y^n). apply is_derive_Reals. apply dpe.
 - rewrite Rmin_left,Rmax_right in Hc by lra. rewrite pow_ne_zero in E by lia. rewrite exp_0,Rmult_1_r in E. specialize (IH c ltac:(lra)). assert (F: INR (fact (S n)) = INR (S n)*INR (fact n)) by (rewrite <- mult_INR; reflexivity). assert (P: 0<=INR (fact (S n))*exp c-INR (S n)*c^n). { rewrite F. replace (INR (S n)*INR (fact n)*exp c-INR (S n)*c^n) with (INR (S n)*(INR (fact n)*exp c-c^n)) by ring. apply Rmult_le_pos. apply pos_INR. lra. }
   assert (0<=(INR (fact (S n))*exp c-INR (S n)*c^n)*(x-0)) by (apply Rmult_le_pos; lra). pose proof (pos_INR (fact (S n))). lra. Qed.
Section F.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Notation term := (@term L). Notation bd := (@bd L cb). Notation okl := (@okl L cb). Notation okt := (@okt L cb).
(* une transformation faite sur chaque onde *)
Lemma map_ok (f:term->term) s : (forall t, okt t -> okt (f t)) -> okl s -> okl (map f s). Proof. intros H K t Ht. apply in_map_iff in Ht as [u [<- Hu]]. auto. Qed.
Lemma map_wl (f:term->term) r r' K s : (forall t, okt t -> tm (f t)*exp (r'*nf (tk (f t)))<=K*(tm t*exp (r*nf (tk t)))) -> okl s -> wl r' (map f s)<=K*wl r s.
Proof. intros H. induction s as [|t s IH]; intro O; cbn [map wl fold_right]. lra. fold (wl r' (map f s)) (wl r s). rewrite Rmult_plus_distr_l. apply Rplus_le_compat. apply H,O. now left. apply IH. intros u Hu. apply O. now right. Qed.
Lemma map_som (f:term->term) r r' K s W : 0<=r -> 0<=r' -> (forall t, okt t -> okt (f t)) -> (forall t, okt t -> tm (f t)*exp (r'*nf (tk (f t)))<=K*(tm t*exp (r*nf (tk t)))) -> (forall n, okl (s n)) -> ser (fun n => wl r (s n)) W ->
 exists G, (forall p, ser (fun n => evl (map f (s n)) p) (G p)) /\ bd r' G (K*W).
Proof. intros r0 r0' H1 H2 O HW. assert (O': forall n, okl (map f (s n))) by (intro n; now apply map_ok). pose proof (ser_scal K _ _ HW) as HKW. assert (B: forall n, wl r' (map f (s n))<=K*wl r (s n)) by (intro n; now apply map_wl).
 exists (fun p => Series (fun n => evl (map f (s n)) p)). assert (Q: forall p, ser (fun n => evl (map f (s n)) p) (Series (fun n => evl (map f (s n)) p))). { intro p. destruct (ser_ex (fun n => evl (map f (s n)) p) (fun n => K*wl r (s n)) (K*W)) as [v [Hv _]]; auto. intro n. eapply Rle_trans; [|apply B]. now apply (evl_wl C). unfold ser in *. rewrite (is_series_unique _ _ Hv). exact Hv. }
 split. exact Q. exists (fun n => map f (s n)). split; auto. split; auto. destruct (ser_ex (fun n => wl r' (map f (s n))) (fun n => K*wl r (s n)) (K*W)) as [Z [HZ BZ]]; auto. intro n. rewrite Rabs_right. apply B. apply Rle_ge. now apply (wl0 C). exists Z. split; auto. pose proof (Rle_abs Z). lra. Qed.
(* derivee dans la direction v *)
Definition dt (v:R*R) (t:term) : term := Tm (tk t) (fun l => ph (tk t) v*tb t l) (fun l => -ph (tk t) v*ta t l) (nf (tk t)*tm t).
Definition along (x v:R*R) (t:R) : R*R := (fst x+t*fst v,snd x+t*snd v).
Lemma ph_al k x v t : ph k (along x v t) = ph k x+t*ph k v. Proof. unfold ph,along. cbn [fst snd]. ring. Qed.
Lemma dt_ok v t : Rabs (fst v)<=1 -> Rabs (snd v)<=1 -> okt t -> okt (dt v t).
Proof. intros H K [m [n [Ha [Hb E]]]]. pose proof (ph_nf (tk t) v H K) as Q. pose proof (ca_pos _ C _ _ Ha). pose proof (ca_pos _ C _ _ Hb). exists (Rabs (ph (tk t) v)*n),(Rabs (ph (tk t) v)*m). cbn [ta tb tm dt]. split. now apply (b_scal C). split. rewrite <- (Rabs_Ropp (ph (tk t) v)). now apply (b_scal C). rewrite <- Rmult_plus_distr_l. apply Rmult_le_compat; try lra. apply Rabs_pos. Qed.
Lemma dt_ev v s l x t : is_derive (fun t => evl s (l,along x v t)) t (evl (map (dt v) s) (l,along x v t)).
Proof. induction s as [|u s IH]; cbn [map]. unfold evl. cbn. apply (is_derive_const (V:=R_NormedModule)). unfold evl. cbn [fold_right]. fold (evl (map (dt v) s) (l,along x v t)). apply (is_derive_plus (V:=R_NormedModule) (fun t => ev u (l,along x v t)) (fun t => evl s (l,along x v t))); auto. unfold ev,dt. cbn [fst snd ta tb tk]. rewrite ph_al. apply (is_derive_ext (fun t => ta u l*cos (ph (tk u) x+t*ph (tk u) v)+tb u l*sin (ph (tk u) x+t*ph (tk u) v))). intro z. now rewrite ph_al. auto_derive. auto. ring. Qed.
Lemma dt_wl v r d t : 0<d -> okt t -> tm (dt v t)*exp ((r-d)*nf (tk (dt v t)))<=/d*(tm t*exp (r*nf (tk t))).
Proof. intros d0 O. cbn [tm tk dt]. set (N := nf (tk t)). pose proof (okt0 C _ O) as m0. replace (r*N) with ((r-d)*N+d*N) by ring. rewrite exp_plus. pose proof (exp_ineq1_le (d*N)) as Q. pose proof (exp_pos ((r-d)*N)) as e0. assert (N<=/d*exp (d*N)). { apply Rmult_le_reg_l with d; auto. rewrite <- Rmult_assoc,Rinv_r by lra. lra. }
 replace (N*tm t*exp ((r-d)*N)) with ((tm t*exp ((r-d)*N))*N) by ring. replace (/d*(tm t*(exp ((r-d)*N)*exp (d*N)))) with ((tm t*exp ((r-d)*N))*(/d*exp (d*N))) by ring. apply Rmult_le_compat_l; auto. apply Rmult_le_pos; auto. lra. Qed.
Theorem bd_der r d F M v : 0<d<=r -> Rabs (fst v)<=1 -> Rabs (snd v)<=1 -> bd r F M -> exists G, bd (r-d) G (/d*M) /\ forall l x, is_derive (fun t => F (l,along x v t)) 0 (G (l,x)).
Proof. intros Hd H K [s [O [HF [W [HW E]]]]]. destruct (map_som (dt v) r (r-d) (/d) s W) as [G [HG BG]]; auto; try lra. intros t. now apply dt_ok. intros t. apply dt_wl. lra. assert (d0: 0</d) by (apply Rinv_0_lt_compat; lra).
 exists G. split. apply (b_le_ _ _ (/d*W)); auto. apply Rmult_le_compat_l; lra. intros l x.
 apply (ser_der (fun n t => evl (s n) (l,along x v t)) (fun n t => evl (map (dt v) (s n)) (l,along x v t)) (fun n => /d*wl r (s n)) (/d*W)). intros n t. apply dt_ev. intros n t. eapply Rle_trans. apply (evl_wl C (r-d)). lra. apply map_ok; auto. intros u. now apply dt_ok. apply map_wl; auto. intros u. apply dt_wl. lra. now apply ser_scal. intro t. apply HF.
 replace x with (along x v 0) at 1 by (unfold along; rewrite !Rmult_0_l,!Rplus_0_r; now destruct x). apply HG. Qed.
End F.
