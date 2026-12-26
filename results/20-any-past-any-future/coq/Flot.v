(* Le mouvement, pour tous les temps, d'une equation polynomiale dont on sait d'avance que les solutions restent bornees ; unicite, continuite. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local. Import ListNotations. Open Scope R_scope.
Definition puro o := match o with Mx _ _|My _ _ => false | _ => true end.
Lemma ev_pur p : forallb puro p = true -> forall (e e':env R) s s', (forall i, e i s = e' i s') -> forall i, evR p e i s = evR p e' i s'.
Proof. induction p as [|o p IH]; intros H e e' s s' E i. apply E. cbn [forallb] in H. apply andb_true_iff in H as [H1 H2]. unfold evR. cbn [ev]. apply IH; auto. intros [|j]; cbn [cs]; auto. destruct o; try discriminate; cbn [opA]; now rewrite ?E. Qed.
(* une fonction positive dont la derivee est majoree par K fois elle-meme croit au plus comme une exponentielle *)
Lemma gron2 (En dE:R->R) K a b t0 t1 : 0<=K -> a<=t0<=b -> a<=t1<=b -> (forall t, a<=t<=b -> is_derive En t (dE t)) -> (forall t, a<=t<=b -> Rabs (dE t)<=K*En t) -> En t1<=En t0*exp (K*Rabs (t1-t0)).
Proof. intros K0 H0 H1 DE BD. assert (EX: forall k t, is_derive (fun t => exp (k*(t-t0))) t (k*exp (k*(t-t0)))) by (intros; auto_derive; auto; unfold Rminus; ring).
 assert (PM: forall k t, a<=t<=b -> is_derive (fun t => En t*exp (k*(t-t0))) t ((dE t+k*En t)*exp (k*(t-t0)))). { intros k t Ht. evar_last. apply (is_derive_mult En (fun t => exp (k*(t-t0))) t _ _ (DE t Ht) (EX k t)). intros; apply Rmult_comm. unfold plus,mult; simpl. ring. }
 assert (Fin: forall k, En t1*exp (-k)<=En t0 -> En t1<=En t0*exp k). { intros k H. apply Rmult_le_reg_r with (exp (-k)). apply exp_pos. rewrite Rmult_assoc,<- exp_plus. replace (k+-k) with 0 by ring. rewrite exp_0. lra. }
 destruct (Rle_dec t0 t1) as [L|L].
 - rewrite (Rabs_right (t1-t0)) by lra. apply Fin. pose proof (mono_neg (fun t => En t*exp (-K*(t-t0))) (fun t => (dE t+-K*En t)*exp (-K*(t-t0))) t0 t1 L ltac:(intros t Ht; apply PM; lra)) as Q. cbv beta in Q. replace (-K*(t0-t0)) with 0 in Q by ring. rewrite exp_0,Rmult_1_r in Q. replace (-(K*(t1-t0))) with (-K*(t1-t0)) by ring. apply Q. intros t Ht. pose proof (BD t ltac:(lra)) as b0. apply Rabs_le_between in b0. pose proof (exp_pos (-K*(t-t0))). nra.
 - rewrite (Rabs_left (t1-t0)) by lra. apply Fin. pose proof (mono_neg (fun t => -(En t*exp (K*(t-t0)))) (fun t => -((dE t+K*En t)*exp (K*(t-t0)))) t1 t0 ltac:(lra) ltac:(intros t Ht; apply (is_derive_opp (fun t => En t*exp (K*(t-t0)))); apply PM; lra)) as Q. cbv beta in Q. replace (K*(t0-t0)) with 0 in Q by ring. rewrite exp_0,Rmult_1_r in Q. replace (-(K*-(t1-t0))) with (K*(t1-t0)) by ring.
   assert (P: -En t0<=-(En t1*exp (K*(t1-t0)))). { apply Q. intros t Ht. pose proof (BD t ltac:(lra)) as b0. apply Rabs_le_between in b0. pose proof (exp_pos (K*(t-t0))). nra. } lra. Qed.
Section Fl.
Variables (d:nat)(p:list op)(out:nat->nat).
Hypothesis Op : okp d p. Hypothesis Oo : forall i, (i<d)%nat -> (out i<length p+d)%nat. Hypothesis Pu : forallb puro p = true.
Notation vec := (nat->R).
Definition ch (x:vec) i := champ p out (fun i _ => x i) i false.
Definition sv (f:R->vec) A B := forall t, A<t<B -> forall i, (i<d)%nat -> is_derive (fun t => f t i) t (ch (f t) i).
Definition eqd (x y:vec) := forall i, (i<d)%nat -> x i = y i.
Lemma sv_sol f A B : sv f A B <-> sol d p out (fun t i _ => f t i) A B.
Proof. split; intros H t Ht i. intros s Hi. replace (champ p out (fun i _ => f t i) i s) with (ch (f t) i). now apply H. unfold ch,champ. now apply ev_pur. intro Hi. now apply (H t Ht i false). Qed.
Lemma sv_inc f A B A' B' : A<=A' -> B'<=B -> sv f A B -> sv f A' B'. Proof. intros H K S t Ht. apply S. lra. Qed.
Lemma sv_u f g A B t0 : sv f A B -> sv g A B -> A<t0<B -> eqd (f t0) (g t0) -> forall t, A<t<B -> eqd (f t) (g t).
Proof. intros Sf Sg H0 E t Ht i Hi. apply sv_sol in Sf. apply sv_sol in Sg. exact (unicite d p out Op Oo _ _ A B t0 Sf Sg H0 (fun i s Hi => E i Hi) t Ht i false Hi). Qed.
Lemma sv_dec f A B T : sv f A B -> sv (fun t => f (t-T)) (A+T) (B+T).
Proof. intro H. apply sv_sol in H. apply (sol_dec d p out _ _ _ T) in H. apply sv_sol. exact H. Qed.
Lemma sv_ext f g A B : (forall t, A<t<B -> eqd (f t) (g t)) -> sv f A B -> sv g A B.
Proof. intros E H. apply sv_sol. apply sv_sol in H. apply (sol_ext d p out Op Oo (fun t i _ => f t i)); auto. intros t Ht i s Hi. now apply E. Qed.
Lemma sv_colle f g T A B e : 0<e -> A<T<B -> sv f A (T+e) -> sv g (T-e) B -> eqd (f T) (g T) -> exists k, sv k A B /\ (forall t, t<=T -> k t = f t) /\ (forall t, T<t -> k t = g t).
Proof. intros e0 HT Sf Sg E. exists (fun t => if Rle_dec t T then f t else g t). split; [|split; intros t Ht; destruct (Rle_dec t T); auto; lra]. apply sv_sol in Sf. apply sv_sol in Sg. pose proof (colle_sol d p out Op Oo _ _ T A B e e0 HT Sf Sg (fun i s Hi => E i Hi)) as K. apply sv_sol.
 eapply (sol_ext d p out Op Oo); [|exact K]. intros t Ht i s Hi. cbv beta. destruct (Rle_dec t T); reflexivity. Qed.
Lemma sv_loc M : 0<=M -> exists h, 0<h /\ forall x, (forall i, (i<d)%nat -> Rabs (x i)<=M) -> exists f, sv f (-h) h /\ eqd (f 0) x.
Proof. intro M0. destruct (existe_local d p out Op Oo M M0) as [h [h0 H]]. exists h. split; auto. intros x Hx. destruct (H (fun i _ => x i)) as [z [S Z]]. intros i s Hi. now apply Hx. exists (fun t i => z t i false). split. 2: intros i Hi; now apply Z.
 intros t Ht i Hi. evar_last. apply (S t Ht i false Hi). unfold ch,champ. now apply ev_pur. Qed.
Variable Inv : vec->Prop.
Hypothesis AP : forall R0 T, 0<=R0 -> 0<T -> exists M, 0<=M /\ forall x, Inv x -> (forall i, (i<d)%nat -> Rabs (x i)<=R0) -> forall f A B, -T<=A -> A<0<B -> B<=T -> sv f A B -> eqd (f 0) x -> forall t, A<t<B -> forall i, (i<d)%nat -> Rabs (f t i)<=M.
Lemma taille (x:vec) : exists R0, 0<=R0 /\ forall i, (i<d)%nat -> Rabs (x i)<=R0.
Proof. exists (som d (fun i => Rabs (x i))). split. apply som_pos; intros; apply Rabs_pos. intros i Hi. apply (som_un d (fun i => Rabs (x i))); auto. intros; apply Rabs_pos. Qed.
Theorem existe_T x T : Inv x -> 0<T -> exists f, sv f (-T) T /\ eqd (f 0) x.
Proof. intros Ix T0. destruct (taille x) as [R0 [R0p Hx]]. destruct (AP R0 T R0p T0) as [M [M0 HM]]. specialize (HM x Ix Hx). destruct (sv_loc (M+R0) ltac:(lra)) as [h [h0 Lo]].
 assert (G: forall n, exists f, sv f (-(Rmin T (h+INR n*(h/2)))) (Rmin T (h+INR n*(h/2))) /\ eqd (f 0) x).
 { induction n as [|n IH].
   - destruct (Lo x) as [f [S E]]. intros i Hi. pose proof (Hx i Hi). lra. exists f. split; auto. eapply sv_inc; [| |exact S]; pose proof (Rmin_r T (h+INR 0*(h/2))); simpl INR in *; lra.
   - destruct IH as [f [S E]]. rewrite S_INR. pose proof (pos_INR n) as Pn. set (a := h+INR n*(h/2)) in *. assert (Ha: h<=a) by (unfold a; assert (0<=INR n*(h/2)) by (apply Rmult_le_pos; lra); lra). replace (h+(INR n+1)*(h/2)) with (a+h/2) by (unfold a; ring).
     destruct (Rle_dec T a) as [L|L]. rewrite Rmin_left in S by lra. rewrite Rmin_left by lra. now exists f. rewrite Rmin_right in S by lra.
     assert (B1: forall t, -a<t<a -> forall i, (i<d)%nat -> Rabs (f t i)<=M) by (apply (HM f (-a) a); auto; lra).
     destruct (Lo (f (a-h/2))) as [g [Sg Eg]]. intros i Hi. pose proof (B1 (a-h/2) ltac:(lra) i Hi). lra.
     destruct (Lo (f (-(a-h/2)))) as [g' [Sg' Eg']]. intros i Hi. pose proof (B1 (-(a-h/2)) ltac:(lra) i Hi). lra.
     destruct (sv_colle f (fun t => g (t-(a-h/2))) (a-h/2) (-a) (a+h/2) (h/2)) as [k [Sk [K1 K2]]]; try lra. eapply sv_inc; [| |exact S]; lra. eapply sv_inc; [| |apply (sv_dec g _ _ (a-h/2) Sg)]; lra.
     { intros i Hi. replace (a-h/2-(a-h/2)) with 0 by ring. symmetry. now apply Eg. }
     destruct (sv_colle (fun t => g' (t-(-(a-h/2)))) k (-(a-h/2)) (-(a+h/2)) (a+h/2) (h/2)) as [k' [Sk' [K1' K2']]]; try lra. eapply sv_inc; [| |apply (sv_dec g' _ _ (-(a-h/2)) Sg')]; lra. eapply sv_inc; [| |exact Sk]; lra.
     { intros i Hi. replace (-(a-h/2)-(-(a-h/2))) with 0 by ring. rewrite (K1 (-(a-h/2)) ltac:(lra)). now apply Eg'. }
     exists k'. split. eapply sv_inc; [| |exact Sk']; pose proof (Rmin_r T (a+h/2)); lra. intros i Hi. rewrite (K2' 0 ltac:(lra)),(K1 0 ltac:(lra)). now apply E. }
 destruct (nfloor_ex (T/(h/2))) as [n [_ Hn]]. apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]. destruct (G (S n)) as [f [Sf E]]. assert (Q: T<h+INR (Datatypes.S n)*(h/2)). { rewrite S_INR. apply (Rmult_lt_compat_r (h/2)) in Hn; [|lra]. unfold Rdiv at 1 in Hn. rewrite Rmult_assoc,Rinv_l in Hn by lra. lra. }
 rewrite Rmin_left in Sf by lra. now exists f. Qed.
Definition fl (x:vec) (t:R) (i:nat) : R := iota (fun y => exists f, sv f (-(Rabs t+1)) (Rabs t+1) /\ eqd (f 0) x /\ y = f t i).
Lemma fl_eq x f T t i : Inv x -> sv f (-T) T -> eqd (f 0) x -> -T<t<T -> (i<d)%nat -> fl x t i = f t i.
Proof. intros Ix S E Ht Hi. set (phi := fun y => exists f, sv f (-(Rabs t+1)) (Rabs t+1) /\ eqd (f 0) x /\ y = f t i). pose proof (Rabs_pos t) as At. assert (Lt: -(Rabs t+1)<t<Rabs t+1) by (split; [pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra|pose proof (Rle_abs t); lra]).
 assert (U: forall y y', phi y -> phi y' -> y = y'). { intros y y' [g [Sg [Eg ->]]] [g' [Sg' [Eg' ->]]]. apply (sv_u g g' (-(Rabs t+1)) (Rabs t+1) 0); auto. lra. intros j Hj. rewrite (Eg j Hj). symmetry. now apply Eg'. }
 destruct (existe_T x (Rabs t+1) Ix ltac:(lra)) as [g [Sg Eg]]. assert (Q: phi (iota phi)). { apply (iota_correct (V:=R_CompleteNormedModule) phi). exists (g t i). split. now exists g. intros y Hy. apply U; auto. now exists g. }
 change (fl x t i) with (iota phi). destruct Q as [k [Sk [Ek ->]]]. set (T' := Rmin T (Rabs t+1)). assert (T1: T'<=T /\ T'<=Rabs t+1 /\ -T'<t<T'). { unfold T'. split. apply Rmin_l. split. apply Rmin_r. unfold Rmin. destruct (Rle_dec T (Rabs t+1)); lra. }
 apply (sv_u k f (-T') T' 0); try lra; auto. eapply sv_inc; [| |exact Sk]; lra. eapply sv_inc; [| |exact S]; lra. intros j Hj. rewrite (Ek j Hj). symmetry. now apply E. Qed.
Theorem fl_sv x A B : Inv x -> sv (fl x) A B.
Proof. intros Ix. set (T := Rabs A+Rabs B+1). assert (T0: 0<T /\ -T<A /\ B<T). { unfold T. pose proof (Rabs_pos A). pose proof (Rabs_pos B). pose proof (Rle_abs B). pose proof (Rle_abs (-A)). rewrite Rabs_Ropp in *. lra. } destruct (existe_T x T Ix ltac:(lra)) as [f [S E]].
 apply (sv_inc _ (-T) T); try lra. apply (sv_ext f); auto. intros t Ht i Hi. symmetry. now apply (fl_eq x f T). Qed.
Lemma fl_0 x : Inv x -> eqd (fl x 0) x.
Proof. intros Ix i Hi. destruct (existe_T x 1 Ix ltac:(lra)) as [f [S E]]. rewrite (fl_eq x f 1 0 i); auto. lra. Qed.
Lemma fl_u x f A B : Inv x -> sv f A B -> A<0<B -> eqd (f 0) x -> forall t, A<t<B -> eqd (fl x t) (f t).
Proof. intros Ix S H0 E t Ht. apply (sv_u (fl x) f A B 0); auto. now apply fl_sv. intros i Hi. rewrite (E i Hi). now apply fl_0. Qed.
Theorem fl_cont R0 T : 0<=R0 -> 0<T -> exists K, 0<=K /\ forall x y D, Inv x -> Inv y -> (forall i, (i<d)%nat -> Rabs (x i)<=R0) -> (forall i, (i<d)%nat -> Rabs (y i)<=R0) -> 0<=D -> (forall i, (i<d)%nat -> Rabs (x i-y i)<=D) ->
 forall t, -T<=t<=T -> forall i, (i<d)%nat -> Rabs (fl x t i-fl y t i)<=K*D.
Proof. intros R1 T0. destruct (AP R0 (T+1) R1 ltac:(lra)) as [M [M0 HM]]. destruct (ev_lip p d M Op M0) as [M' [K [_ [Kp L]]]]. set (K' := INR d*(2*K)). assert (K'0: 0<=K') by (unfold K'; apply Rmult_le_pos; [apply pos_INR|lra]).
 exists (sqrt (INR d*exp (K'*T))). split. apply sqrt_pos. intros x y D Ix Iy Bx By D0 Hd.
 assert (Cz: forall x, Inv x -> (forall i, (i<d)%nat -> Rabs (x i)<=R0) -> forall t, -T<=t<=T -> forall i, (i<d)%nat -> Rabs (fl x t i)<=M). { intros w Iw Bw t Ht i Hi. apply (HM w Iw Bw (fl w) (-(T+1)) (T+1)); auto; try lra. now apply fl_sv. now apply fl_0. }
 set (di := fun t i => fl x t i-fl y t i). set (dc := fun t i => ch (fl x t) i-ch (fl y t) i). set (En := fun t => som d (fun i => di t i^2)). set (dE := fun t => som d (fun i => 2*di t i*dc t i)).
 assert (P0: forall t i, 0<=di t i^2) by (intros; apply pow2_ge_0). assert (E1: forall t, 0<=En t) by (intro t; apply som_pos; intros; apply P0). assert (Un: forall t i, (i<d)%nat -> di t i^2<=En t) by (intros t i Hi; apply (som_un d (fun i => di t i^2)); auto).
 assert (DE: forall t, -T<=t<=T -> is_derive En t (dE t)). { intros t Ht. apply (som_der d (fun t i => di t i^2)). intros i Hi. assert (Q: is_derive (fun t => di t i) t (dc t i)) by (apply (is_derive_minus (fun t => fl x t i) (fun t => fl y t i)); [apply (fl_sv x (-(T+1)) (T+1))|apply (fl_sv y (-(T+1)) (T+1))]; auto; lra). evar_last. apply (is_derive_pow _ 2 t _ Q). simpl. ring. }
 assert (BD: forall t, -T<=t<=T -> Rabs (dE t)<=K'*En t).
 { intros t Ht. set (N := sqrt (En t)). assert (N0: 0<=N) by apply sqrt_pos. assert (DD: N*N = En t) by (apply sqrt_sqrt; auto).
   assert (Pd: forall i, (i<d)%nat -> Rabs (di t i)<=N). { intros i Hi. unfold N. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. pose proof (Un t i Hi). simpl in *. lra. }
   assert (Lc: forall i, (i<d)%nat -> Rabs (dc t i)<=K*N). { intros i Hi. apply (L (fun i _ => fl x t i) (fun i _ => fl y t i) N N0); auto. intros j r Hj. now apply Cz. intros j r Hj. now apply Cz. intros j r Hj. now apply Pd. }
   unfold dE. eapply Rle_trans; [apply som_abs|]. eapply Rle_trans; [apply (som_le d _ (fun _ => 2*K*En t))|rewrite som_cst; unfold K'; right; ring]. intros i Hi.
   rewrite !Rabs_mult,(Rabs_right 2) by lra. rewrite <- DD. replace (2*K*(N*N)) with (2*N*(K*N)) by ring. apply Rmult_le_compat; auto using Rabs_pos. apply Rmult_le_pos; [lra|apply Rabs_pos]. apply Rmult_le_compat_l; [lra|]. now apply Pd. }
 intros t Ht i Hi. pose proof (gron2 En dE K' (-T) T 0 t K'0 ltac:(lra) Ht DE BD) as G. assert (I0: En 0<=INR d*(D*D)). { unfold En. rewrite <- (som_cst d (D*D)). apply som_le. intros j Hj. unfold di. rewrite (fl_0 x Ix j Hj),(fl_0 y Iy j Hj). pose proof (Hd j Hj) as H. rewrite <- (Rabs_right D) in H by lra. apply Rsqr_le_abs_1 in H. unfold Rsqr in H. simpl. lra. }
 assert (Ex: exp (K'*Rabs (t-0))<=exp (K'*T)). { destruct (Req_dec (K'*Rabs (t-0)) (K'*T)) as [->|n]. lra. apply Rlt_le,exp_increasing. assert (K'*Rabs (t-0)<=K'*T); [|lra]. apply Rmult_le_compat_l; auto. apply Rabs_le. lra. }
 set (Q := INR d*exp (K'*T)). assert (Q0: 0<=Q) by (unfold Q; apply Rmult_le_pos; [apply pos_INR|apply Rlt_le,exp_pos]). change (Rabs (di t i)<=sqrt Q*D). rewrite <- (sqrt_square D D0) at 1. rewrite <- sqrt_mult by nra. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. pose proof (Un t i Hi) as H. simpl in H.
 assert (En 0*exp (K'*Rabs (t-0))<=(INR d*(D*D))*exp (K'*T)) by (apply Rmult_le_compat; auto; apply Rlt_le,exp_pos). unfold Q. lra. Qed.
End Fl.
