(* Petits diviseurs : toute somme d'ondes F s'ecrit u1-u0, avec u0 paire autour de 0 et u1 paire autour de -om/2 ;
   et, a une moyenne h pres, v1-v0 avec v0 impaire autour de 0 et v1 impaire autour de -om/2. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div. Import ListNotations. Open Scope R_scope.
Definition kz (k:freq) : bool := ((fst k =? 0) && (snd k =? 0))%Z.
Lemma kz_t k : kz k = true -> k = (0,0)%Z. Proof. unfold kz. intro H. apply andb_prop in H as [H K]. apply Z.eqb_eq in H,K. destruct k; cbn in *; now subst. Qed.
Lemma kz_f k : kz k = false -> k<>(0,0)%Z /\ 1<=nf k.
Proof. unfold kz,nf. intro H. destruct k as [a b]; cbn [fst snd] in *. split. intro E. injection E as -> ->. discriminate. apply IZR_le. apply andb_false_iff in H as [H|H]; apply Z.eqb_neq in H; lia. Qed.
Definition neg (x:R*R) : R*R := (-fst x,-snd x).
Definition ref (w x:R*R) : R*R := (-fst x-fst w,-snd x-snd w).
Lemma ph_neg k x : ph k (neg x) = -ph k x. Proof. unfold ph,neg. cbn. ring. Qed.
Lemma ph_ref k w x : ph k (ref w x) = -ph k x-ph k w. Proof. unfold ph,ref. cbn. ring. Qed.
Section S.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Notation term := (@term L). Notation bd := (@bd L cb). Notation okl := (@okl L cb). Notation okt := (@okt L cb).
Variables (om:L->R*R)(Gm:R)(tau:nat).
Definition ct (k:freq) (l:L) := cos (ph k (om l)/2)/sin (ph k (om l)/2).
Hypotheses (Ht:(1<=tau)%nat)(G0:0<=Gm)(Hs:forall k l, k<>(0,0)%Z -> sin (ph k (om l)/2)<>0)(Hc:forall k, k<>(0,0)%Z -> cb (ct k) (Gm*nf k^tau)).
Definition cs (k:freq) := 1+Gm*nf k^tau.
Definition nul (k:freq) : term := Tm k (fun _ => 0) (fun _ => 0) 0.
Definition e0 (t:term) : term := if kz (tk t) then nul (tk t) else Tm (tk t) (fun l => -(tb t l*ct (tk t) l)-ta t l) (fun _ => 0) (cs (tk t)*tm t).
Definition e1 (t:term) : term := if kz (tk t) then Tm (tk t) (ta t) (fun _ => 0) (tm t) else Tm (tk t) (fun l => -(tb t l*ct (tk t) l)) (tb t) (cs (tk t)*tm t).
Definition o0 (t:term) : term := if kz (tk t) then nul (tk t) else Tm (tk t) (fun _ => 0) (fun l => ta t l*ct (tk t) l-tb t l) (cs (tk t)*tm t).
Definition o1 (t:term) : term := if kz (tk t) then nul (tk t) else Tm (tk t) (ta t) (fun l => ta t l*ct (tk t) l) (cs (tk t)*tm t).
Definition Kd (d:R) := (1+Gm)*(INR (fact tau)*/d^tau).
Lemma nul_ok k : okt (nul k). Proof. exists 0,0. cbn. split. apply (b_0 C). split. apply (b_0 C). lra. Qed.
Lemma fac1 : 1<=INR (fact tau). Proof. replace 1 with (INR 1) by reflexivity. apply le_INR. pose proof (lt_O_fact tau). lia. Qed.
Lemma dt1 d : 0<d<=1 -> 1<=/d^tau. Proof. intro H. assert (P: 0<d^tau) by (apply pow_lt; lra). assert (Q: d^tau<=1). { rewrite <- (pow1 tau). apply pow_incr. lra. } rewrite <- Rinv_1. now apply Rinv_le_contravar. Qed.
Lemma Kd1 d : 0<d<=1 -> 1<=Kd d. Proof. intro H. unfold Kd. pose proof fac1. pose proof (dt1 d H). assert (1*1<=INR (fact tau)*/d^tau) by (apply Rmult_le_compat; lra). assert (1*1<=(1+Gm)*(INR (fact tau)*/d^tau)) by (apply Rmult_le_compat; lra). lra. Qed.
Lemma cs_wl r d k : 0<d<=1 -> 1<=nf k -> cs k*exp ((r-d)*nf k)<=Kd d*exp (r*nf k).
Proof. intros d0 n1. unfold cs,Kd. set (N := nf k) in *. replace (r*N) with ((r-d)*N+d*N) by ring. rewrite exp_plus. pose proof (exp_pos ((r-d)*N)) as e. assert (P: 0<d^tau) by (apply pow_lt; lra). pose proof (pow_exp tau (d*N) ltac:(apply Rmult_le_pos; lra)) as Q. rewrite Rpow_mult_distr in Q.
 assert (Q2: N^tau<=INR (fact tau)*/d^tau*exp (d*N)). { apply Rmult_le_reg_l with (d^tau); auto. replace (d^tau*(INR (fact tau)*/d^tau*exp (d*N))) with (INR (fact tau)*exp (d*N)) by (field; lra). exact Q. } assert (N1: 1<=N^tau). { rewrite <- (pow1 tau). apply pow_incr. lra. }
 apply Rle_trans with ((1+Gm)*N^tau*exp ((r-d)*N)). apply Rmult_le_compat_r. lra. assert (0<=Gm*N^tau) by (apply Rmult_le_pos; lra). lra. replace ((1+Gm)*(INR (fact tau)*/d^tau)*(exp ((r-d)*N)*exp (d*N))) with ((1+Gm)*(INR (fact tau)*/d^tau*exp (d*N))*exp ((r-d)*N)) by ring. apply Rmult_le_compat_r. lra. apply Rmult_le_compat_l; lra. Qed.
Ltac wl4 := intros t O; pose proof (okt0 C _ O) as m0; match goal with |- context [tm (?f t)] => unfold f end; destruct (kz (tk t)) eqn:Z; cbn [nul tk tm].
Lemma w4 (f:term->term) r d t : 0<d<=1 -> okt t -> tk (f t) = tk t -> (kz (tk t) = true -> tm (f t)<=tm t) -> (kz (tk t) = false -> tm (f t) = cs (tk t)*tm t) -> tm (f t)*exp ((r-d)*nf (tk (f t)))<=Kd d*(tm t*exp (r*nf (tk t))).
Proof. intros d0 O Ek H1 H2. rewrite Ek. pose proof (okt0 C _ O) as m0. pose proof (Kd1 d d0) as K1. destruct (kz (tk t)) eqn:Z.
 - specialize (H1 eq_refl). apply kz_t in Z. rewrite Z. unfold nf. cbn. rewrite !Rmult_0_r,exp_0,!Rmult_1_r. assert (1*tm t<=Kd d*tm t) by (apply Rmult_le_compat_r; auto). lra.
 - rewrite (H2 eq_refl). destruct (kz_f _ Z) as [_ n1]. pose proof (cs_wl r d (tk t) d0 n1) as Q. replace (cs (tk t)*tm t*exp ((r-d)*nf (tk t))) with (tm t*(cs (tk t)*exp ((r-d)*nf (tk t)))) by ring. replace (Kd d*(tm t*exp (r*nf (tk t)))) with (tm t*(Kd d*exp (r*nf (tk t)))) by ring. now apply Rmult_le_compat_l. Qed.
Lemma oks (t:term) : okt t -> okt (e0 t) /\ okt (e1 t) /\ okt (o0 t) /\ okt (o1 t).
Proof. intros [m [n [Ha [Hb E]]]]. pose proof (ca_pos _ C _ _ Ha) as m0. pose proof (ca_pos _ C _ _ Hb) as n0. unfold e0,e1,o0,o1. destruct (kz (tk t)) eqn:Z.
 - split. apply nul_ok. split. exists m,0. cbn [ta tb tm]. split; auto. split. apply (b_0 C). lra. split; apply nul_ok.
 - destruct (kz_f _ Z) as [nz n1]. pose proof (Hc _ nz) as Q. pose proof (ca_pos _ C _ _ Q) as q0. set (g := Gm*nf (tk t)^tau) in *. pose proof (ca_mul _ C _ _ _ _ Ha Q) as P1. pose proof (ca_mul _ C _ _ _ _ Hb Q) as P2. assert (B: cs (tk t)*tm t>=(1+g)*(m+n)). { apply Rle_ge. unfold cs. fold g. apply Rmult_le_compat_l; lra. } assert (0<=g*m) by now apply Rmult_le_pos. assert (0<=g*n) by now apply Rmult_le_pos.
   split; [|split; [|split]].
   + exists (n*g+m),0. cbn [ta tb tm]. split. apply (b_sub C); auto. now apply (b_opp C). split. apply (b_0 C). lra.
   + exists (n*g),n. cbn [ta tb tm]. split. now apply (b_opp C). split; auto. lra.
   + exists 0,(m*g+n). cbn [ta tb tm]. split. apply (b_0 C). split. now apply (b_sub C). lra.
   + exists m,(m*g). cbn [ta tb tm]. split; auto. split; auto. lra. Qed.
Lemma tk4 t : tk (e0 t) = tk t /\ tk (e1 t) = tk t /\ tk (o0 t) = tk t /\ tk (o1 t) = tk t. Proof. unfold e0,e1,o0,o1. now destruct (kz (tk t)). Qed.
Lemma sum4 (t:term) p : ev (e1 t) p-ev (e0 t) p = ev t p /\ ev (o1 t) p-ev (o0 t) p = ev t p-(if kz (tk t) then ta t (fst p) else 0).
Proof. unfold e0,e1,o0,o1,ev. destruct (kz (tk t)) eqn:Z; cbn [nul ta tb tk]. apply kz_t in Z. rewrite Z. unfold ph. cbn [fst snd]. rewrite !Rmult_0_l,!Rplus_0_r,?cos_0,?sin_0. split; ring. split; ring. Qed.
Lemma sym4 (t:term) l x : ev (e0 t) (l,neg x) = ev (e0 t) (l,x) /\ ev (e1 t) (l,ref (om l) x) = ev (e1 t) (l,x) /\ ev (o0 t) (l,neg x) = -ev (o0 t) (l,x) /\ ev (o1 t) (l,ref (om l) x) = -ev (o1 t) (l,x).
Proof. unfold e0,e1,o0,o1,ev. destruct (kz (tk t)) eqn:Z; cbn [nul ta tb tk fst snd]; rewrite ?ph_neg,?ph_ref.
 - apply kz_t in Z. rewrite Z. unfold ph. cbn [fst snd]. rewrite !Rmult_0_l,!Rplus_0_r. replace (-0-0) with 0 by ring. rewrite ?Ropp_0,?cos_0,?sin_0. repeat split; ring.
 - destruct (kz_f _ Z) as [nz _]. pose proof (Hs (tk t) l nz) as S0. unfold ct. set (y := ph (tk t) x). set (f := ph (tk t) (om l)/2) in *. replace (ph (tk t) (om l)) with (2*f) by (unfold f; field). rewrite cos_neg,sin_neg.
   assert (c1: cos (-y-2*f)*cos f = cos (y+f)-sin (y+2*f)*sin f). { replace (-y-2*f) with (-(y+2*f)) by ring. rewrite cos_neg. replace (y+f) with ((y+2*f)-f) by ring. rewrite cos_minus. ring. } assert (s1: sin (-y-2*f) = -sin (y+2*f)) by (rewrite <- sin_neg; f_equal; ring).
   assert (c2: cos y*cos f = cos (y+f)+sin y*sin f) by (rewrite cos_plus; ring). assert (c3: cos (-y-2*f) = cos (y+2*f)) by (rewrite <- cos_neg; f_equal; ring).
   repeat split; try (field; exact S0).
   + apply Rmult_eq_reg_r with (sin f); auto. rewrite s1. replace ((-(tb t l*(cos f/sin f))*cos (-y-2*f)+tb t l*-sin (y+2*f))*sin f) with (-tb t l*(cos (-y-2*f)*cos f)-tb t l*sin (y+2*f)*sin f) by (field; exact S0). replace ((-(tb t l*(cos f/sin f))*cos y+tb t l*sin y)*sin f) with (-tb t l*(cos y*cos f)+tb t l*sin y*sin f) by (field; exact S0). rewrite c1,c2. ring.
   + apply Rmult_eq_reg_r with (sin f); auto. rewrite s1,c3. replace ((ta t l*cos (y+2*f)+ta t l*(cos f/sin f)*-sin (y+2*f))*sin f) with (-ta t l*(sin (y+2*f)*cos f-cos (y+2*f)*sin f)) by (field; exact S0). rewrite <- sin_minus. replace (-(ta t l*cos y+ta t l*(cos f/sin f)*sin y)*sin f) with (-ta t l*(sin y*cos f+cos y*sin f)) by (field; exact S0). rewrite <- sin_plus. replace (y+2*f-f) with (y+f) by ring. ring. Qed.
Lemma suml (s:list term) p : evl (map e1 s) p-evl (map e0 s) p = evl s p /\ evl (map o1 s) p-evl (map o0 s) p = evl s p-fold_right (fun t a => (if kz (tk t) then ta t (fst p) else 0)+a) 0 s.
Proof. induction s as [|t s [IH1 IH2]]; cbn [map]; unfold evl; cbn [fold_right]. split; ring. fold (evl (map e1 s) p) (evl (map e0 s) p) (evl (map o1 s) p) (evl (map o0 s) p) (evl s p). destruct (sum4 t p) as [A B]. split; lra. Qed.
Lemma syml (s:list term) l x : evl (map e0 s) (l,neg x) = evl (map e0 s) (l,x) /\ evl (map e1 s) (l,ref (om l) x) = evl (map e1 s) (l,x) /\ evl (map o0 s) (l,neg x) = -evl (map o0 s) (l,x) /\ evl (map o1 s) (l,ref (om l) x) = -evl (map o1 s) (l,x).
Proof. induction s as [|t s [I1 [I2 [I3 I4]]]]; cbn [map]; unfold evl; cbn [fold_right]. repeat split; ring. fold (evl (map e1 s) (l,ref (om l) x)) (evl (map e0 s) (l,neg x)) (evl (map o1 s) (l,ref (om l) x)) (evl (map o0 s) (l,neg x)) (evl (map e1 s) (l,x)) (evl (map e0 s) (l,x)) (evl (map o1 s) (l,x)) (evl (map o0 s) (l,x)). destruct (sym4 t l x) as [A [B [D E]]]. rewrite A,B,D,E,I1,I2,I3,I4. repeat split; ring. Qed.
Lemma okw (f:term->term) r d : f = e0 \/ f = e1 \/ f = o0 \/ f = o1 -> 0<d<=1 -> (forall t, okt t -> okt (f t)) /\ (forall t, okt t -> tm (f t)*exp ((r-d)*nf (tk (f t)))<=Kd d*(tm t*exp (r*nf (tk t)))).
Proof. intros Hf d0. split. intros t O. destruct (oks t O) as [A [B [D E]]]. destruct Hf as [->|[->|[->| ->]]]; auto. intros t O. destruct (tk4 t) as [A [B [D E]]]. pose proof (okt0 C _ O) as m0.
 destruct Hf as [->|[->|[->| ->]]]; apply w4; auto; intro Z; unfold e0,e1,o0,o1; rewrite Z; cbn [nul tm]; auto; lra. Qed.
Theorem SDe r d F M : 0<d<=r -> d<=1 -> bd r F M -> exists u0 u1, bd (r-d) u0 (Kd d*M) /\ bd (r-d) u1 (Kd d*M) /\ (forall p, u1 p-u0 p = F p) /\ (forall l x, u0 (l,neg x) = u0 (l,x)) /\ (forall l x, u1 (l,ref (om l) x) = u1 (l,x)).
Proof. intros Hd d1 [s [O [HF [W [HW E]]]]]. assert (D: 0<d<=1) by lra. destruct (okw e0 r d ltac:(auto) D) as [a1 a2]. destruct (okw e1 r d ltac:(auto) D) as [b1 b2]. pose proof (Kd1 d D) as K1.
 destruct (map_som C e0 r (r-d) (Kd d) s W) as [u0 [H0 B0]]; auto; try lra. destruct (map_som C e1 r (r-d) (Kd d) s W) as [u1 [H1 B1]]; auto; try lra. assert (Q: Kd d*W<=Kd d*M) by (apply Rmult_le_compat_l; lra).
 exists u0,u1. split. now apply (b_le_ _ _ _ _ Q). split. now apply (b_le_ _ _ _ _ Q). split; [|split].
 - intro p. apply (ser_uni (fun n => evl (s n) p)); auto. apply (ser_ext (fun n => evl (map e1 (s n)) p-evl (map e0 (s n)) p)). intro n. apply suml. now apply ser_moins.
 - intros l x. apply (ser_uni (fun n => evl (map e0 (s n)) (l,neg x))); auto. apply (ser_ext (fun n => evl (map e0 (s n)) (l,x))); auto. intro n. symmetry. apply syml.
 - intros l x. apply (ser_uni (fun n => evl (map e1 (s n)) (l,ref (om l) x))); auto. apply (ser_ext (fun n => evl (map e1 (s n)) (l,x))); auto. intro n. symmetry. apply syml. Qed.
Theorem SDo r d F M : 0<d<=r -> d<=1 -> bd r F M -> exists h, cb h M /\ exists v0 v1, bd (r-d) v0 (Kd d*M) /\ bd (r-d) v1 (Kd d*M) /\ (forall p, v1 p-v0 p = F p-h (fst p)) /\ (forall l x, v0 (l,neg x) = -v0 (l,x)) /\ (forall l x, v1 (l,ref (om l) x) = -v1 (l,x)).
Proof. intros Hd d1 [s [O [HF [W [HW E]]]]]. assert (D: 0<d<=1) by lra. destruct (okw o0 r d ltac:(auto) D) as [a1 a2]. destruct (okw o1 r d ltac:(auto) D) as [b1 b2]. pose proof (Kd1 d D) as K1.
 destruct (map_som C o0 r (r-d) (Kd d) s W) as [v0 [H0 B0]]; auto; try lra. destruct (map_som C o1 r (r-d) (Kd d) s W) as [v1 [H1 B1]]; auto; try lra. assert (Q: Kd d*W<=Kd d*M) by (apply Rmult_le_compat_l; lra).
 set (hs := fun n l => fold_right (fun t a => (if kz (tk t) then ta t l else 0)+a) 0 (s n)).
 assert (Hb: forall n, cb (hs n) (wl r (s n))). { intro n. unfold hs. apply (b_list C (s n) (fun t l => if kz (tk t) then ta t l else 0) (fun t => tm t*exp (r*nf (tk t)))). intros t It. pose proof (O n t It) as Ot. pose proof (okt0 C _ Ot) as m0. assert (e1': 1<=exp (r*nf (tk t))) by (apply exp1; apply Rmult_le_pos; [lra|apply nf0]). assert (tm t*1<=tm t*exp (r*nf (tk t))) by (apply Rmult_le_compat_l; auto). destruct (kz (tk t)). destruct Ot as [m [n' [Ha [Hb' E']]]]. pose proof (ca_pos _ C _ _ Hb'). apply (b_le C (ta t) m); auto. lra. apply (b_le C (fun _ => 0) 0). lra. apply (b_0 C). }
 assert (Hv: forall l, ser (fun n => hs n l) (Series (fun n => hs n l))). { intro l. destruct (ser_ex (fun n => hs n l) (fun n => wl r (s n)) W) as [v [Hv _]]; auto. intro n. apply (ca_abs _ C _ _ l (Hb n)). unfold ser in *. now rewrite (is_series_unique _ _ Hv). }
 exists (fun l => Series (fun n => hs n l)). split. apply (b_le C _ W); auto. now apply (ca_ser _ C hs (fun n => wl r (s n))).
 exists v0,v1. split. now apply (b_le_ _ _ _ _ Q). split. now apply (b_le_ _ _ _ _ Q). split; [|split].
 - intro p. apply (ser_uni (fun n => evl (s n) p-hs n (fst p))). apply (ser_ext (fun n => evl (map o1 (s n)) p-evl (map o0 (s n)) p)). intro n. apply suml. now apply ser_moins. now apply ser_moins.
 - intros l x. apply (ser_uni (fun n => evl (map o0 (s n)) (l,neg x))); auto. apply (ser_ext (fun n => (-1)*evl (map o0 (s n)) (l,x))). intro n. replace (evl (map o0 (s n)) (l,neg x)) with (-evl (map o0 (s n)) (l,x)) by (symmetry; apply syml). ring. replace (-v0 (l,x)) with ((-1)*v0 (l,x)) by ring. now apply ser_scal.
 - intros l x. apply (ser_uni (fun n => evl (map o1 (s n)) (l,ref (om l) x))); auto. apply (ser_ext (fun n => (-1)*evl (map o1 (s n)) (l,x))). intro n. replace (evl (map o1 (s n)) (l,ref (om l) x)) with (-evl (map o1 (s n)) (l,x)) by (symmetry; apply syml). ring. replace (-v1 (l,x)) with ((-1)*v1 (l,x)) by ring. now apply ser_scal. Qed.
End S.
