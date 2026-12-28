(* Solutions voisines : dependance continue par rapport au depart, avec existence jusqu'au meme instant. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Exist Bloc7 Evt Mono. Import ListNotations. Open Scope R_scope.
Local Strategy opaque [evR ev]. Local Strategy expand [champ].
Definition brnv (M:R) (x:vec) := forall i, (i<9)%nat -> Rabs (x i)<=M.
Lemma F_lip M : 0<=M -> exists K, 0<=K /\ forall x y D, 0<=D -> brnv M x -> brnv M y -> (forall i, (i<9)%nat -> Rabs (x i-y i)<=D) -> forall i, (i<9)%nat -> Rabs (F x i-F y i)<=K*D.
Proof. intro M0. destruct (ev_lip p_base 9 M opB M0) as [M' [K [_ [K0 L]]]]. exists K. split; auto. intros x y D D0 Hx Hy Hd i Hi.
 assert (Cx: F x i = champ p_base (oo o_base) (fun i _ => x i) i false) by (symmetry; exact (champ_base (fun i _ => x i) i false Hi)).
 assert (Cy: F y i = champ p_base (oo o_base) (fun i _ => y i) i false) by (symmetry; exact (champ_base (fun i _ => y i) i false Hi)).
 rewrite Cx,Cy. clear Cx Cy. unfold champ. exact (L (fun i _ => x i) (fun i _ => y i) D D0 (fun i s H => Hx i H) (fun i s H => Hy i H) (fun i s H => Hd i H) (oo o_base i) false (ooB i Hi)). Qed.
(* Gronwall, forme quantitative *)
Definition ecartq (f g:R->vec) (t:R) := som 9 (fun i => (f t i-g t i)^2).
Lemma ecartq_i f g t i : (i<9)%nat -> (f t i-g t i)^2<=ecartq f g t.
Proof. intro Hi. unfold ecartq. apply (som_un 9 (fun i => (f t i-g t i)^2) i); auto. intros; apply pow2_ge_0. Qed.
Lemma ecartq_p f g t : 0<=ecartq f g t. Proof. apply som_pos. intros; apply pow2_ge_0. Qed.
Lemma gronq f g A B K T : 0<=K -> A<0 -> 0<=T<B -> solB f A B -> solB g A B -> (forall t D, 0<=t<=T -> 0<=D -> (forall i, (i<9)%nat -> Rabs (f t i-g t i)<=D) -> forall i, (i<9)%nat -> Rabs (F (f t) i-F (g t) i)<=K*D) -> ecartq f g T<=ecartq f g 0*exp (18*K*T).
Proof. intros K0 A0 HT Sf Sg L. set (C := 18*K). set (dE := fun t => som 9 (fun i => 2*(f t i-g t i)*(F (f t) i-F (g t) i))).
 assert (DE: forall t, 0<=t<=T -> is_derive (ecartq f g) t (dE t)). { intros t Ht. apply (som_der 9 (fun t i => (f t i-g t i)^2)). intros i Hi. eapply dval. apply (is_derive_pow (fun t => f t i-g t i) 2 t (F (f t) i-F (g t) i)). apply dsub; [apply Sf|apply Sg]; auto; lra. simpl. ring. }
 assert (BD: forall t, 0<=t<=T -> dE t<=C*ecartq f g t).
 { intros t Ht. set (D := sqrt (ecartq f g t)). assert (D0: 0<=D) by apply sqrt_pos. assert (DD: D*D = ecartq f g t) by (apply sqrt_sqrt,ecartq_p).
   assert (Pd: forall i, (i<9)%nat -> Rabs (f t i-g t i)<=D). { intros i Hi. unfold D. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. pose proof (ecartq_i f g t i Hi). simpl in *. lra. }
   pose proof (L t D Ht D0 Pd) as Lc. unfold dE. eapply Rle_trans; [apply (som_le 9 _ (fun _ => 2*K*(D*D)))|rewrite som_cst,DD; unfold C; right; simpl; ring]. intros i Hi.
   eapply Rle_trans; [apply Rle_abs|]. rewrite !Rabs_mult,(Rabs_right 2) by lra. replace (2*K*(D*D)) with (2*D*(K*D)) by ring. apply Rmult_le_compat; auto using Rabs_pos. apply Rmult_le_pos; [lra|apply Rabs_pos]. apply Rmult_le_compat_l; [lra|]. apply (Pd i Hi). }
 assert (G: ecartq f g T*exp (-C*T)<=ecartq f g 0*exp (-C*0)).
 { apply (monoi (fun t => ecartq f g t*exp (-C*t)) (fun t => dE t*exp (-C*t)+ecartq f g t*(-C*exp (-C*t)))). lra.
   - intros t Ht. apply (dmul (ecartq f g) (fun t => exp (-C*t))). now apply DE. eapply dval. apply (is_derive_comp exp (fun t => -C*t) t (exp (-C*t)) (-C)). apply is_derive_exp. eapply dval. apply (dmul (fun _ => -C) (fun t => t)). apply dcst. apply (is_derive_id (K:=R_AbsRing)). change (@one R_AbsRing) with 1. ring. unfold scal; simpl; unfold mult; simpl. ring.
   - intros t Ht. pose proof (BD t Ht). pose proof (exp_pos (-C*t)). nra. }
 rewrite Rmult_0_r,exp_0,Rmult_1_r in G. replace (ecartq f g T) with (ecartq f g T*exp (-C*T)*exp (C*T)). 2:{ rewrite Rmult_assoc,<- exp_plus. replace (-C*T+C*T) with 0 by ring. rewrite exp_0. ring. } apply Rmult_le_compat_r; auto. apply Rlt_le,exp_pos. Qed.
Lemma ecartq_c f g A B t : solB f A B -> solB g A B -> A<t<B -> continuous (ecartq f g) t.
Proof. intros Sf Sg Ht. apply (ex_derive_continuous (ecartq f g)). exists (som 9 (fun i => 2*(f t i-g t i)*(F (f t) i-F (g t) i))). apply (som_der 9 (fun t i => (f t i-g t i)^2)). intros i Hi. eapply dval. apply (is_derive_pow (fun t => f t i-g t i) 2 t (F (f t) i-F (g t) i)). apply dsub; [apply Sf|apply Sg]; auto. simpl. ring. Qed.
(* prolongement d'une solution bornee *)
Lemma prolonge M h1 : (forall x:vec, brnv M x -> exists f, solB f (-h1) h1 /\ forall i, (i<9)%nat -> f 0 i = x i) -> 0<h1 -> forall x f A B T, depuis x f A B -> 0<=T<B -> brnv M (f T) -> exists k, depuis x k A (T+h1) /\ forall u, u<=T -> k u = f u.
Proof. intros Ex h0 x f A B T [A0 [B0 [S E]]] HT HM. destruct (Ex (f T) HM) as [g [Sg Eg]]. destruct (colleT f A B T g (-h1) h1 S A0 HT) as [k [Sk [K1 K2]]]. split; [lra|split; [lra|split; auto]]. exists k. split; auto. split; [auto|split; [lra|split; auto]]. intros i Hi. rewrite K1 by lra. now apply E. Qed.
Lemma local9 M : 0<=M -> exists h, 0<h /\ forall x:vec, brnv M x -> exists f, solB f (-h) h /\ forall i, (i<9)%nat -> f 0 i = x i. Proof. exact (existe M). Qed.
Theorem proche f A B x0 T eta : depuis x0 f A B -> 0<=T<B -> 0<eta -> exists d, 0<d /\ forall x:vec, (forall i, (i<9)%nat -> Rabs (x i-x0 i)<=d) -> exists g A' B', depuis x g A' B' /\ T<B' /\ forall u i, 0<=u<=T -> (i<9)%nat -> Rabs (g u i-f u i)<=eta.
Proof. intros [A0 [B0 [S E]]] HT He. destruct (majn 9 (fun t i _ => f t i) 0 T ltac:(lra)) as [M [M0 HM]]. { intros t i s Ht Hi. eapply cont_der. apply (S t ltac:(lra) i Hi). }
 set (e := Rmin eta 1). assert (e0: 0<e /\ e<=eta /\ e<=1) by (unfold e; split; [apply Rmin_glb_lt; lra|split; [apply Rmin_l|apply Rmin_r]]). destruct (F_lip (M+1) ltac:(lra)) as [K [K0 L]]. destruct (local9 (M+1) ltac:(lra)) as [h1 [h0 Ex]].
 set (G := exp (18*K*T)). assert (G1: 1<=G). { unfold G. rewrite <- exp_0. assert (Q: 0<=18*K*T) by (repeat apply Rmult_le_pos; lra). destruct Q as [Q|Q]; [apply Rlt_le,exp_increasing; auto|rewrite <- Q; lra]. }
 set (d := e/(4*G)). assert (d0: 0<d) by (apply Rdiv_lt_0_compat; lra). assert (Ed: d*(4*G) = e) by (unfold d; field; lra). exists d. split; auto. intros x Hx.
 set (s := h1/2). assert (GG: forall n, exists g A' B', depuis x g A' B' /\ Rmin (INR n*s) T<B' /\ forall u, 0<=u<=Rmin (INR n*s) T -> ecartq g f u<e*e).
 { assert (I0: forall g:R->vec, (forall i, (i<9)%nat -> g 0 i = x i) -> ecartq g f 0<=9*(d*d)). { intros g Hg. unfold ecartq. eapply Rle_trans; [apply (som_le 9 _ (fun _ => d*d))|rewrite som_cst; simpl; lra]. intros i Hi. rewrite Hg,(E i Hi) by auto. pose proof (Hx i Hi) as Q. apply Rabs_le_between in Q. nra. }
   assert (I1: 9*(d*d)*G<e*e). { rewrite <- Ed. nra. }
   induction n as [|n [g [A' [B' [D [HB HI]]]]]].
   - assert (Bx: brnv (M+1) x). { intros i Hi. replace (x i) with ((x i-x0 i)+x0 i) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite <- (E i Hi). pose proof (HM 0 ltac:(lra) i false Hi) as Q. pose proof (Hx i Hi) as Q2. rewrite <- (E i Hi) in Q2. cbv beta in Q. assert (d<=1) by nra. lra. }
     destruct (Ex x Bx) as [g [Sg Eg]]. exists g,(-h1),h1. simpl. rewrite Rmult_0_l,Rmin_left by lra. split. split; [lra|split; [lra|split; auto]]. split; auto. intros u Hu. replace u with 0 by lra. pose proof (I0 g Eg). nra.
   - set (t := Rmin (INR n*s) T) in *. assert (T1: 0<=t<=T). { unfold t. split; [apply Rmin_glb; [apply Rmult_le_pos; [apply pos_INR|unfold s; lra]|lra]|apply Rmin_r]. }
     assert (Vb: forall g u, 0<=u<=T -> ecartq g f u<=e*e -> brnv (M+1) (g u)). { intros g' u Hu Q i Hi. pose proof (ecartq_i g' f u i Hi) as Q1. assert (Q2: Rabs (g' u i-f u i)<=e) by (apply Rabs_le; simpl in Q1; split; nra). replace (g' u i) with ((g' u i-f u i)+f u i) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (HM u Hu i false Hi) as Q3. cbv beta in Q3. lra. }
     destruct (prolonge (M+1) h1 Ex h0 x g A' B' t D ltac:(lra) (Vb g t ltac:(lra) (Rlt_le _ _ (HI t ltac:(lra))))) as [k [Dk Kk]]. exists k,A',(t+h1). set (t2 := Rmin (INR (Datatypes.S n)*s) T).
     assert (T2: t<=t2<t+h1 /\ t2<=T). { unfold t2,t. rewrite S_INR. split. split. apply Rle_min_compat_r. unfold s. lra. unfold Rmin. destruct (Rle_dec ((INR n+1)*s) T),(Rle_dec (INR n*s) T); unfold s in *; nra. apply Rmin_r. }
     split; auto. split. lra. destruct Dk as [a' [b' [Sk Ek]]]. intros u Hu. apply Rnot_le_lt. intro N. set (a := Rmax A' A). set (b := Rmin (t+h1) B). assert (ab: a<0 /\ T2 = T2 /\ t2<b) by (unfold a,b; split; [apply Rmax_lub_lt; lra|split; [auto|apply Rmin_glb_lt; lra]]). destruct ab as [a1 [_ b1]].
     assert (Sk': solB k a b) by (apply (solB_inc k A' (t+h1)); auto; [apply Rmax_l|apply Rmin_l]). assert (Sf': solB f a b) by (apply (solB_inc f A B); auto; [apply Rmax_r|apply Rmin_r]).
     destruct (premier (ecartq k f) 0 u (e*e)) as [v [Hv [Ev Bv]]]; auto. lra. intros w Hw. apply (ecartq_c k f a b); auto; lra. pose proof (I0 k Ek). nra.
     assert (Q: ecartq k f v<=ecartq k f 0*exp (18*K*v)). { apply (gronq k f a b K v); auto; try lra. intros w D' Hw D0' HD i Hi. apply (L (k w) (f w) D'); auto. apply Vb. lra. destruct (Req_dec w v) as [->|nw]. lra. apply Rlt_le,Bv. lra. intros i' Hi'. pose proof (HM w ltac:(lra) i' false Hi') as Q3. cbv beta in Q3. lra. }
     assert (exp (18*K*v)<=G). { unfold G. assert (Q1: 18*K*v<=18*K*T) by (apply Rmult_le_compat_l; [apply Rmult_le_pos; lra|lra]). destruct Q1 as [Q1|Q1]; [apply Rlt_le,exp_increasing; auto|rewrite Q1; lra]. } pose proof (I0 k Ek) as J. pose proof (ecartq_p k f 0). pose proof (exp_pos (18*K*v)). assert (ecartq k f 0*exp (18*K*v)<=9*(d*d)*G) by (apply Rmult_le_compat; lra). lra. }
 destruct (INR_archimed s T ltac:(unfold s; lra)) as [n Hn]. destruct (GG n) as [g [A' [B' [D [HB HI]]]]]. rewrite Rmin_right in * by lra. exists g,A',B'. split; auto. split; auto. intros u i Hu Hi. pose proof (ecartq_i g f u i Hi) as Q1. pose proof (HI u Hu). apply Rle_trans with e; [|lra]. apply Rabs_le. simpl in Q1. split; nra. Qed.
