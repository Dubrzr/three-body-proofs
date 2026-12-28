(* Une presque solution reste pres de la vraie ; consequence : le developpement d'ordre 3 de l'arrivee est donne par l'equation prolongee. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot. Require Import Gen1 Gen2 Gen5 Jets. Import ListNotations. Open Scope R_scope.
Lemma gronc (En dE:R->R) K a b : 0<=K -> a<=b -> (forall t, a<=t<=b -> is_derive En t (dE t)) -> (forall t, a<=t<=b -> dE t<=K*En t) -> En b<=En a*exp (K*(b-a)).
Proof. intros K0 ab DE BD. assert (EX: forall t, is_derive (fun t => exp (-K*(t-a))) t (-K*exp (-K*(t-a)))) by (intros; auto_derive; auto; unfold Rminus; ring).
 pose proof (mono_neg (fun t => En t*exp (-K*(t-a))) (fun t => (dE t+-K*En t)*exp (-K*(t-a))) a b ab) as Q. cbv beta in Q. assert (P: En b*exp (-K*(b-a))<=En a*exp (-K*(a-a))). { apply Q.
  - intros t Ht. evar_last. apply (is_derive_mult En (fun t => exp (-K*(t-a))) t _ _ (DE t Ht) (EX t)). intros; apply Rmult_comm. unfold plus,mult; simpl. ring.
  - intros t Ht. pose proof (BD t Ht). pose proof (exp_pos (-K*(t-a))). nra. }
 replace (-K*(a-a)) with 0 in P by ring. rewrite exp_0,Rmult_1_r in P. apply Rmult_le_reg_r with (exp (-K*(b-a))). apply exp_pos. rewrite Rmult_assoc,<- exp_plus. replace (K*(b-a)+-K*(b-a)) with 0 by ring. rewrite exp_0,Rmult_1_r. exact P. Qed.
Section Eq.
Variables (d:nat)(p:list op)(out:nat->nat). Hypotheses (Op:okp d p)(Oo:forall i, (i<d)%nat -> (out i<length p+d)%nat).
Notation champ := (champ p out). Notation sol := (sol d p out).
Theorem presque M T : 0<=M -> 0<=T -> exists C, 0<=C /\ forall z u du de, 0<=de -> (forall t i s, 0<=t<=T -> (i<d)%nat -> is_derive (fun t => z t i s) t (champ (z t) i s)) -> (forall t i s, 0<=t<=T -> (i<d)%nat -> is_derive (fun t => u t i s) t (du t i s)) ->
 (forall t i s, 0<=t<=T -> (i<d)%nat -> Rabs (du t i s-champ (u t) i s)<=de) -> (forall t, 0<=t<=T -> brn d (z t) M /\ brn d (u t) M) -> (forall i s, (i<d)%nat -> Rabs (z 0 i s-u 0 i s)<=de) -> forall i s, (i<d)%nat -> Rabs (z T i s-u T i s)<=C*de.
Proof. intros M0 T0. destruct (ev_lip p d M Op M0) as [M' [K [_ [Kp L]]]]. set (K' := INR d*(4*K+4)). assert (K'0: 0<=K') by (apply Rmult_le_pos; [apply pos_INR|lra]). set (C2 := (2*INR d+1)*exp (K'*(T-0))). assert (C20: 0<=C2). { apply Rmult_le_pos. pose proof (pos_INR d). lra. apply Rlt_le,exp_pos. }
 exists (sqrt C2). split. apply sqrt_pos. intros z u du de de0 Hz Hu Hd HB H0.
 set (di := fun t i s => z t i s-u t i s). set (dc := fun t i s => champ (z t) i s-du t i s).
 set (En := fun t => som d (fun i => di t i false^2+di t i true^2)+de*de). set (dE := fun t => som d (fun i => 2*di t i false*dc t i false+2*di t i true*dc t i true)).
 assert (P0: forall t i, 0<=di t i false^2+di t i true^2) by (intros t i; pose proof (pow2_ge_0 (di t i false)); pose proof (pow2_ge_0 (di t i true)); lra).
 assert (S1: forall t, 0<=som d (fun i => di t i false^2+di t i true^2)) by (intro t; apply som_pos; intros; apply P0). assert (dd: 0<=de*de) by now apply Rmult_le_pos.
 assert (Un: forall t i s, (i<d)%nat -> di t i s^2<=som d (fun i => di t i false^2+di t i true^2)). { intros t i s Hi. eapply Rle_trans; [|apply (som_un d (fun i => di t i false^2+di t i true^2) i); auto]. pose proof (pow2_ge_0 (di t i false)). pose proof (pow2_ge_0 (di t i true)). destruct s; lra. }
 assert (DE: forall t, 0<=t<=T -> is_derive En t (dE t)).
 { intros t Ht. unfold En. replace (dE t) with (dE t+0) by ring. apply (is_derive_plus (V:=R_NormedModule) (fun t => som d (fun i => di t i false^2+di t i true^2)) (fun _ => de*de)); [|apply (is_derive_const (V:=R_NormedModule))]. apply (som_der d (fun t i => di t i false^2+di t i true^2)). intros i Hi. assert (Q: forall s, is_derive (fun t => di t i s) t (dc t i s)) by (intro s; apply (is_derive_minus (fun t => z t i s) (fun t => u t i s)); [now apply Hz|now apply Hu]).
   apply (is_derive_plus (V:=R_NormedModule) (fun t => di t i false^2) (fun t => di t i true^2)); (evar_last; [apply (is_derive_pow _ 2 t _ (Q _))|simpl; ring]). }
 assert (BD: forall t, 0<=t<=T -> dE t<=K'*En t).
 { intros t Ht. set (D := sqrt (som d (fun i => di t i false^2+di t i true^2))). assert (D0: 0<=D) by apply sqrt_pos. assert (DD: D*D = som d (fun i => di t i false^2+di t i true^2)) by (apply sqrt_sqrt; auto).
   assert (Pd: prn d (z t) (u t) D). { intros i s Hi. change (z t i s-u t i s) with (di t i s). unfold D. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. pose proof (Un t i s Hi). simpl in *. lra. }
   destruct (HB t Ht) as [B1 B2]. assert (Lc: forall i s, (i<d)%nat -> Rabs (dc t i s)<=K*D+de). { intros i s Hi. unfold dc. replace (champ (z t) i s-du t i s) with ((champ (z t) i s-champ (u t) i s)+-(du t i s-champ (u t) i s)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. pose proof (L (z t) (u t) D D0 B1 B2 Pd (out i) s (Oo i Hi)) as Q1. pose proof (Hd t i s Ht Hi). unfold Gen2.champ in *. lra. }
   assert (T1: forall i s, (i<d)%nat -> 2*di t i s*dc t i s<=(2*K+2)*En t). { intros i s Hi. eapply Rle_trans; [apply Rle_abs|]. rewrite !Rabs_mult,(Rabs_right 2) by lra. unfold En. rewrite <- DD. pose proof (Pd i s Hi) as q1. change (z t i s-u t i s) with (di t i s) in q1. pose proof (Lc i s Hi) as q2. assert (q3: Rabs (di t i s)*Rabs (dc t i s)<=D*(K*D+de)) by (apply Rmult_le_compat; auto using Rabs_pos). assert (0<=K*(de*de)) by now apply Rmult_le_pos. nra. }
   unfold dE. eapply Rle_trans; [apply (som_le d _ (fun _ => (4*K+4)*En t))|rewrite som_cst; unfold K'; right; ring]. intros i Hi. pose proof (T1 i false Hi). pose proof (T1 i true Hi). lra. }
 pose proof (gronc En dE K' 0 T K'0 T0 DE BD) as G. assert (E0: En 0<=(2*INR d+1)*(de*de)). { unfold En. assert (som d (fun i => di 0 i false^2+di 0 i true^2)<=som d (fun _ => 2*(de*de))). { apply som_le. intros i Hi. assert (Q: forall s, di 0 i s^2<=de*de). { intro s. pose proof (H0 i s Hi) as q. unfold di. rewrite <- (Rabs_right de) in q by lra. apply Rsqr_le_abs_1 in q. unfold Rsqr in q. simpl. lra. } pose proof (Q false). pose proof (Q true). lra. } rewrite som_cst in H. lra. }
 intros i s Hi. assert (F: di T i s^2<=C2*(de*de)). { eapply Rle_trans; [apply (Un T i s Hi)|]. apply Rle_trans with (En T). unfold En. lra. eapply Rle_trans; [exact G|]. unfold C2. replace ((2*INR d+1)*exp (K'*(T-0))*(de*de)) with ((2*INR d+1)*(de*de)*exp (K'*(T-0))) by ring. apply Rmult_le_compat_r; auto. apply Rlt_le,exp_pos. }
 change (z T i s-u T i s) with (di T i s). rewrite <- (sqrt_square de) by auto. rewrite <- sqrt_mult by auto. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. simpl in F. lra. Qed.
End Eq.
Definition jc (k:nat) (a:jt) := match k with 0 => j0 a | 1 => j1 a | 2 => j2 a | _ => j3 a end%nat.
Definition J3 (f:R->R) (a:jt) := exists C r, 0<=C /\ 0<r /\ forall s, Rabs s<=r -> Rabs (f s-jv s a)<=C*p4 s.
Section Fl.
Variables (d:nat)(p:list op)(out:nat->nat). Hypotheses (Op:okp d p)(Oo:forall i, (i<d)%nat -> (out i<length p+d)%nat).
(* solution de l'equation prolongee, sur [0,T] *)
Definition solJ (Z:R->env jt) T := forall t i b k, 0<=t<=T -> (i<d)%nat -> is_derive (fun t => jc k (Z t i b)) t (jc k (evJ p (Z t) (out i) b)).
Lemma J3_fin n (f:R->env R) (e:env jt) : (forall i b, (i<n)%nat -> J3 (fun s => f s i b) (e i b)) -> exists C r, 0<=C /\ 0<r /\ forall s i b, Rabs s<=r -> (i<n)%nat -> Rabs (f s i b-jv s (e i b))<=C*p4 s.
Proof. induction n as [|n IH]; intro H. exists 0,1. repeat split; try lra; intros; lia. destruct IH as [C [r [C0 [r0 Q]]]]. intros; apply H; lia. destruct (H n false ltac:(lia)) as [C1 [r1 [c1 [p1 q1]]]]. destruct (H n true ltac:(lia)) as [C2 [r2 [c2 [p2 q2]]]].
 exists (C+C1+C2),(Rmin r (Rmin r1 r2)). split. lra. split. repeat apply Rmin_glb_lt; auto. intros s i b Hs Hi. pose proof (Rmin_l r (Rmin r1 r2)). pose proof (Rmin_r r (Rmin r1 r2)). pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2). pose proof (p40 s) as p0. assert (0<=C*p4 s) by now apply Rmult_le_pos. assert (0<=C1*p4 s) by now apply Rmult_le_pos. assert (0<=C2*p4 s) by now apply Rmult_le_pos.
 destruct (Nat.eq_dec i n) as [->|N]. destruct b. pose proof (q2 s ltac:(lra)). lra. pose proof (q1 s ltac:(lra)). lra. pose proof (Q s i b ltac:(lra) ltac:(lia)). lra. Qed.
Lemma jv_der (Z:R->env jt) (dZ:env jt) t i b s : (forall k, is_derive (fun t => jc k (Z t i b)) t (jc k (dZ i b))) -> is_derive (fun t => jv s (Z t i b)) t (jv s (dZ i b)).
Proof. intro H. pose proof (H 0%nat) as h0. pose proof (H 1%nat) as h1. pose proof (H 2%nat) as h2. pose proof (H 3%nat) as h3. cbn [jc] in *. unfold jv.
 assert (A: forall (f g:R->R) a c, is_derive f t a -> is_derive g t c -> is_derive (fun t => f t+s*g t) t (a+s*c)). { intros f g a c Hf Hg. apply (is_derive_plus (V:=R_NormedModule) f (fun t => s*g t)); auto. now apply (is_derive_scal g). }
 exact (A _ _ _ _ h0 (A _ _ _ _ h1 (A _ _ _ _ h2 h3))). Qed.
Theorem jet_flot (Z:R->env jt) T M (z:R->R->env R) r : 0<=T -> solJ Z T -> 0<r -> 0<=M -> (forall t i b, 0<=t<=T -> (i<d)%nat -> jb (Z t i b) M) -> (forall s, Rabs s<=r -> (forall t i b, 0<=t<=T -> (i<d)%nat -> is_derive (fun t => z s t i b) t (champ p out (z s t) i b)) /\ forall t, 0<=t<=T -> brn d (z s t) M) ->
 (forall i b, (i<d)%nat -> J3 (fun s => z s 0 i b) (Z 0 i b)) -> forall i b, (i<d)%nat -> J3 (fun s => z s T i b) (Z T i b).
Proof. intros T0 HZ r0 M0 BZ Hz H0 i b Hi. destruct (J3_fin d (fun s => z s 0) (Z 0) H0) as [C0 [r1 [c0 [p1 q1]]]]. destruct (pj_ev p d M 0 Op M0 (Rle_refl 0)) as [M' [D' [m' [d' PJ]]]]. destruct (presque d p out Op Oo (4*M) T ltac:(lra) T0) as [C [Cp PQ]].
 exists (C*(C0+D')),(Rmin 1 (Rmin r r1)). split. apply Rmult_le_pos; lra. split. repeat apply Rmin_glb_lt; lra. intros s Hs. pose proof (Rmin_l 1 (Rmin r r1)). pose proof (Rmin_r 1 (Rmin r r1)). pose proof (Rmin_l r r1). pose proof (Rmin_r r r1). pose proof (p40 s) as p0. destruct (Hz s ltac:(lra)) as [Sz Bz].
 rewrite Rmult_assoc. apply (PQ (z s) (fun t i b => jv s (Z t i b)) (fun t i b => jv s (evJ p (Z t) (out i) b)) ((C0+D')*p4 s)); auto.
 - apply Rmult_le_pos; lra.
 - intros t i' b' Ht Hi'. apply (jv_der Z (fun i b => evJ p (Z t) (out i) b)). intro k. now apply HZ.
 - intros t i' b' Ht Hi'. rewrite Rabs_minus_sym. unfold champ. eapply Rle_trans; [apply (PJ s (fun i b => jv s (Z t i b)) (Z t))|]; auto. lra. intros i1 b1 Hi1. split. now apply BZ. rewrite Rminus_diag,Rabs_R0. lra. apply Rmult_le_compat_r; lra.
 - intros t Ht. split. intros i' b' Hi'. pose proof (Bz t Ht i' b' Hi'). lra. intros i' b' Hi'. apply jv_b; auto. lra.
 - intros i' b' Hi'. eapply Rle_trans; [apply q1; auto; lra|]. apply Rmult_le_compat_r; lra. Qed.
End Fl.
