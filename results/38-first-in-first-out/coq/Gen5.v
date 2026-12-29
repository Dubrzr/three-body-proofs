(* Unicite, recollement et prolongement periodique des solutions d'une equation donnee par un programme. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2. Import ListNotations. Open Scope R_scope.
Definition brn n (e:env R) M := forall i s, (i<n)%nat -> Rabs (e i s)<=M.
Definition prn n (e e':env R) D := forall i s, (i<n)%nat -> Rabs (e i s-e' i s)<=D.
Lemma prod_lip a b a' b' M D : 0<=M -> 0<=D -> Rabs a<=M -> Rabs b'<=M -> Rabs (a-a')<=D -> Rabs (b-b')<=D -> Rabs (a*b-a'*b')<=2*M*D.
Proof. intros. replace (a*b-a'*b') with (a*(b-b')+b'*(a-a')) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult. assert (Rabs a*Rabs (b-b')<=M*D) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs b'*Rabs (a-a')<=M*D) by (apply Rmult_le_compat; auto using Rabs_pos). lra. Qed.
Lemma prod_b a b M : Rabs a<=M -> Rabs b<=M -> Rabs (a*b)<=M*M. Proof. intros. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. Qed.
Lemma opR_lip o n M : okop n o -> 0<=M -> exists M' K, 0<=M' /\ 0<=K /\ forall e e' D, 0<=D -> brn n e M -> brn n e' M -> prn n e e' D -> forall s, Rabs (opR o e s)<=M' /\ Rabs (opR o e' s)<=M' /\ Rabs (opR o e s-opR o e' s)<=K*D.
Proof. intros O M0. assert (MM: 0<=M*M) by nra. destruct o; cbn in O; try destruct O as [O1 O2].
 - exists (M+M),2. split; [lra|]. split; [lra|]. intros e e' D D0 H H' P s. cbn. pose proof (H i s O1). pose proof (H j s O2). pose proof (H' i s O1). pose proof (H' j s O2). pose proof (P i s O1). pose proof (P j s O2).
   split; [|split]. eapply Rle_trans; [apply Rabs_triang|]; lra. eapply Rle_trans; [apply Rabs_triang|]; lra. replace (e i s+e j s-(e' i s+e' j s)) with ((e i s-e' i s)+(e j s-e' j s)) by ring. eapply Rle_trans; [apply Rabs_triang|]; lra.
 - exists (M+M),2. split; [lra|]. split; [lra|]. intros e e' D D0 H H' P s. cbn. pose proof (H i s O1). pose proof (H j s O2). pose proof (H' i s O1). pose proof (H' j s O2). pose proof (P i s O1). pose proof (P j s O2).
   split; [|split]. unfold Rminus. eapply Rle_trans; [apply Rabs_triang|]; rewrite Rabs_Ropp; lra. unfold Rminus. eapply Rle_trans; [apply Rabs_triang|]; rewrite Rabs_Ropp; lra. replace (e i s-e j s-(e' i s-e' j s)) with ((e i s-e' i s)+-(e j s-e' j s)) by ring. eapply Rle_trans; [apply Rabs_triang|]; rewrite Rabs_Ropp; lra.
 - exists (M*M),(2*M). split; [lra|]. split; [lra|]. intros e e' D D0 H H' P s. cbn. split; [|split]. apply prod_b; auto. apply prod_b; auto. apply prod_lip; auto.
 - exists (M*M),(2*M). split; [lra|]. split; [lra|]. intros e e' D D0 H H' P s. cbn. split; [|split]. apply prod_b; auto. apply prod_b; auto. apply prod_lip; auto.
 - exists (M*M),(2*M). split; [lra|]. split; [lra|]. intros e e' D D0 H H' P s. cbn. split; [|split]. apply prod_b; auto. apply prod_b; auto. apply prod_lip; auto.
 - exists (Rabs (IZR c)*M),(Rabs (IZR c)). pose proof (Rabs_pos (IZR c)). split; [now apply Rmult_le_pos|]. split; auto. intros e e' D D0 H' H'' P s. cbn. unfold facR. split; [|split]. rewrite Rabs_mult. apply Rmult_le_compat_l; auto. rewrite Rabs_mult. apply Rmult_le_compat_l; auto. rewrite <- Rmult_minus_distr_l,Rabs_mult. apply Rmult_le_compat_l; auto. Qed.
Lemma ev_lip p : forall n M, okp n p -> 0<=M -> exists M' K, 0<=M' /\ 0<=K /\ forall e e' D, 0<=D -> brn n e M -> brn n e' M -> prn n e e' D -> prn (length p+n) (evR p e) (evR p e') (K*D).
Proof. induction p as [|o p IH]; intros n M O M0. - exists M,1. split; auto. split; [lra|]. intros. rewrite Rmult_1_l. assumption.
 - destruct O as [O1 O2]. destruct (opR_lip o n M O1 M0) as [M1 [K1 [M1p [K1p H1]]]]. set (M2 := Rmax M M1). set (K2 := Rmax 1 K1). assert (M2a: M<=M2) by apply Rmax_l. assert (M2b: M1<=M2) by apply Rmax_r. assert (K2a: 1<=K2) by apply Rmax_l. assert (K2b: K1<=K2) by apply Rmax_r.
   destruct (IH (S n) M2 O2 ltac:(lra)) as [M' [K [Mp [Kp H2]]]]. exists M',(K*K2). split; auto. split. apply Rmult_le_pos; lra. intros e e' D D0 B B' P. simpl length. replace (S (length p)+n)%nat with (length p+S n)%nat by lia. rewrite Rmult_assoc. unfold evR. cbn [ev]. assert (KD: 0<=K2*D) by (apply Rmult_le_pos; lra). assert (D2: D<=K2*D) by nra.
   assert (H3: forall s, Rabs (opR o e s)<=M1 /\ Rabs (opR o e' s)<=M1 /\ Rabs (opR o e s-opR o e' s)<=K1*D) by (apply H1; auto). apply H2; auto.
   + intros [|i] s Hi. eapply Rle_trans; [apply (H3 s)|auto]. eapply Rle_trans; [apply B; lia|auto]. + intros [|i] s Hi. eapply Rle_trans; [apply (H3 s)|auto]. eapply Rle_trans; [apply B'; lia|auto].
   + intros [|i] s Hi. eapply Rle_trans; [apply (H3 s)|apply Rmult_le_compat_r; auto]. eapply Rle_trans; [apply P; lia|auto]. Qed.
Lemma majf (g:R->R) a b : a<=b -> (forall t, a<=t<=b -> continuous g t) -> exists M, 0<=M /\ forall t, a<=t<=b -> Rabs (g t)<=M.
Proof. intros ab H. destruct (continuity_ab_maj (fun t => Rabs (g t)) a b ab) as [m [Hm Im]]. { intros c Hc. apply continuity_pt_filterlim. apply (continuous_comp g Rabs). now apply H. apply continuous_Rabs. } exists (Rabs (g m)). split. apply Rabs_pos. exact Hm. Qed.
Lemma majn n (z:R->env R) a b : a<=b -> (forall t i s, a<=t<=b -> (i<n)%nat -> continuous (fun t => z t i s) t) -> exists M, 0<=M /\ forall t, a<=t<=b -> brn n (z t) M.
Proof. intros ab. induction n as [|n IH]; intro H. - exists 0. split. lra. intros t _ i s Hi. lia.
 - destruct IH as [M [Mp HM]]. { intros. apply H; auto; lia. } destruct (majf (fun t => z t n true) a b ab) as [A [Ap HA]]. { intros. apply H; auto; lia. } destruct (majf (fun t => z t n false) a b ab) as [B [Bp HB]]. { intros. apply H; auto; lia. }
   exists (M+A+B). split. lra. intros t Ht i s Hi. destruct (Nat.eq_dec i n) as [->|N]. pose proof (HA t Ht). pose proof (HB t Ht). destruct s; lra. pose proof (HM t Ht i s ltac:(lia)). lra. Qed.
Fixpoint som (n:nat) (f:nat->R) := match n with O => 0 | S n => som n f+f n end.
Lemma som_le n f g : (forall i, (i<n)%nat -> f i<=g i) -> som n f<=som n g. Proof. induction n as [|n IH]; intro H; simpl. lra. pose proof (H n ltac:(lia)). assert (som n f<=som n g) by (apply IH; intros; apply H; lia). lra. Qed.
Lemma som_pos n f : (forall i, (i<n)%nat -> 0<=f i) -> 0<=som n f. Proof. induction n as [|n IH]; intro H; simpl. lra. pose proof (H n ltac:(lia)). assert (0<=som n f) by (apply IH; intros; apply H; lia). lra. Qed.
Lemma som_un n f i : (forall i, (i<n)%nat -> 0<=f i) -> (i<n)%nat -> f i<=som n f.
Proof. induction n as [|n IH]; intros H Hi; simpl. lia. pose proof (som_pos n f ltac:(intros; apply H; lia)). pose proof (H n ltac:(lia)). destruct (Nat.eq_dec i n) as [->|N]. lra. assert (f i<=som n f) by (apply IH; [intros; apply H|]; lia). lra. Qed.
Lemma som_cst n c : som n (fun _ => c) = INR n*c. Proof. induction n as [|n IH]. simpl. ring. rewrite S_INR. simpl. rewrite IH. ring. Qed.
Lemma som_abs n f : Rabs (som n f)<=som n (fun i => Rabs (f i)). Proof. induction n as [|n IH]; simpl. rewrite Rabs_R0. lra. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma som_der n (f:R->nat->R) df t : (forall i, (i<n)%nat -> is_derive (fun t => f t i) t (df i)) -> is_derive (fun t => som n (f t)) t (som n df).
Proof. induction n as [|n IH]; intro H; simpl. apply (is_derive_const (V:=R_NormedModule)). apply (is_derive_plus (V:=R_NormedModule) (fun t => som n (f t)) (fun t => f t n)). apply IH. intros; apply H; lia. apply H; lia. Qed.
Lemma mono_neg (h dh:R->R) a b : a<=b -> (forall t, a<=t<=b -> is_derive h t (dh t)) -> (forall t, a<=t<=b -> dh t<=0) -> h b<=h a.
Proof. intros ab D N. destruct (MVT_gen h a b dh) as [c [Hc E]]. - intros x Hx. apply D. unfold Rmin,Rmax in Hx. destruct (Rle_dec a b); lra. - intros x Hx. apply continuity_pt_filterlim. apply (ex_derive_continuous h). exists (dh x). apply D. unfold Rmin,Rmax in Hx. destruct (Rle_dec a b); lra.
 - rewrite Rmin_left,Rmax_right in Hc by lra. pose proof (N c Hc). assert (dh c*(b-a)<=0) by nra. lra. Qed.
(* une fonction positive dont la derivee est majoree par K fois elle-meme, nulle en un point, est nulle *)
Lemma gron (En dE:R->R) K a b t0 t1 : 0<=K -> a<=t0<=b -> a<=t1<=b -> (forall t, a<=t<=b -> is_derive En t (dE t)) -> (forall t, a<=t<=b -> Rabs (dE t)<=K*En t) -> En t0 = 0 -> En t1<=0.
Proof. intros K0 H0 H1 DE BD Z0. assert (EX: forall k t, is_derive (fun t => exp (k*(t-t0))) t (k*exp (k*(t-t0)))) by (intros; auto_derive; auto; unfold Rminus; ring).
 assert (PM: forall k t, a<=t<=b -> is_derive (fun t => En t*exp (k*(t-t0))) t ((dE t+k*En t)*exp (k*(t-t0)))). { intros k t Ht. evar_last. apply (is_derive_mult En (fun t => exp (k*(t-t0))) t _ _ (DE t Ht) (EX k t)). intros; apply Rmult_comm. unfold plus,mult; simpl. ring. }
 destruct (Rle_dec t0 t1) as [L|L].
 - pose proof (mono_neg (fun t => En t*exp (-K*(t-t0))) (fun t => (dE t+-K*En t)*exp (-K*(t-t0))) t0 t1 L ltac:(intros t Ht; apply PM; lra)) as Q. cbv beta in Q. rewrite Z0,Rmult_0_l in Q. assert (P: En t1*exp (-K*(t1-t0))<=0). { apply Q. intros t Ht. pose proof (BD t ltac:(lra)) as b0. apply Rabs_le_between in b0. pose proof (exp_pos (-K*(t-t0))). nra. } pose proof (exp_pos (-K*(t1-t0))). nra.
 - pose proof (mono_neg (fun t => -(En t*exp (K*(t-t0)))) (fun t => -((dE t+K*En t)*exp (K*(t-t0)))) t1 t0 ltac:(lra) ltac:(intros t Ht; apply (is_derive_opp (fun t => En t*exp (K*(t-t0)))); apply PM; lra)) as Q. cbv beta in Q. rewrite Z0,Rmult_0_l in Q. assert (P: -0<=-(En t1*exp (K*(t1-t0)))). { apply Q. intros t Ht. pose proof (BD t ltac:(lra)) as b0. apply Rabs_le_between in b0. pose proof (exp_pos (K*(t-t0))). nra. } pose proof (exp_pos (K*(t1-t0))). nra. Qed.
Lemma colle (f g:R->R) b l : f b = g b -> is_derive f b l -> is_derive g b l -> is_derive (fun t => if Rle_dec t b then f t else g t) b l.
Proof. intros E H K. apply is_derive_Reals in H. apply is_derive_Reals in K. apply is_derive_Reals. intros eps He. destruct (H eps He) as [d1 H1]. destruct (K eps He) as [d2 K1].
 assert (Hd: 0<Rmin d1 d2) by (apply Rmin_pos; [apply d1|apply d2]). exists (mkposreal _ Hd). intros x Hx Hx2. simpl in Hx2. pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2).
 destruct (Rle_dec b b) as [_|n]; [|lra]. destruct (Rle_dec (b+x) b). apply H1; lra. rewrite E. apply K1; lra. Qed.
Section Eq.
Variables (d:nat)(p:list op)(out:nat->nat).
Hypothesis Op : okp d p. Hypothesis Oo : forall i, (i<d)%nat -> (out i<length p+d)%nat.
Notation champ := (champ p out). Notation sol := (sol d p out).
Definition eqn (e e':env R) := forall i s, (i<d)%nat -> e i s = e' i s.
Lemma champ_ext e e' : eqn e e' -> forall i s, (i<d)%nat -> champ e i s = champ e' i s.
Proof. intros H i s Hi. unfold Gen2.champ. apply (evR_ext p d); auto. Qed.
Theorem unicite z z' A B t0 : sol z A B -> sol z' A B -> A<t0<B -> eqn (z t0) (z' t0) -> forall t, A<t<B -> eqn (z t) (z' t).
Proof. intros Hz Hz' H0 E0 t1 H1. set (a := Rmin t0 t1). set (b := Rmax t0 t1). assert (Hab: A<a /\ b<B /\ a<=b /\ a<=t0<=b /\ a<=t1<=b) by (unfold a,b,Rmin,Rmax; destruct (Rle_dec t0 t1); lra). destruct Hab as [Aa [Bb [ab [t0ab t1ab]]]].
 assert (Cz: forall z, sol z A B -> exists M, 0<=M /\ forall t, a<=t<=b -> brn d (z t) M). { intros w Hw. apply majn; auto. intros t i s Ht Hi. apply (ex_derive_continuous (fun t => w t i s)). eexists. apply Hw; auto; lra. }
 destruct (Cz z Hz) as [m1 [m1p B1]]. destruct (Cz z' Hz') as [m2 [m2p B2]]. destruct (ev_lip p d (m1+m2) Op ltac:(lra)) as [M' [K [_ [Kp L]]]].
 set (di := fun t i s => z t i s-z' t i s). set (dc := fun t i s => champ (z t) i s-champ (z' t) i s).
 set (En := fun t => som d (fun i => di t i false^2+di t i true^2)). set (dE := fun t => som d (fun i => 2*di t i false*dc t i false+2*di t i true*dc t i true)).
 assert (P0: forall t i, 0<=di t i false^2+di t i true^2) by (intros t i; pose proof (pow2_ge_0 (di t i false)); pose proof (pow2_ge_0 (di t i true)); lra).
 assert (E1: forall t, 0<=En t) by (intro t; apply som_pos; intros; apply P0).
 assert (Un: forall t i s, (i<d)%nat -> di t i s^2<=En t). { intros t i s Hi. eapply Rle_trans; [|apply (som_un d (fun i => di t i false^2+di t i true^2) i); auto]. pose proof (pow2_ge_0 (di t i false)). pose proof (pow2_ge_0 (di t i true)). destruct s; lra. }
 assert (DE: forall t, a<=t<=b -> is_derive En t (dE t)).
 { intros t Ht. apply (som_der d (fun t i => di t i false^2+di t i true^2)). intros i Hi. assert (Q: forall s, is_derive (fun t => di t i s) t (dc t i s)) by (intro s; apply (is_derive_minus (fun t => z t i s) (fun t => z' t i s)); [apply Hz|apply Hz']; auto; lra).
   apply (is_derive_plus (V:=R_NormedModule) (fun t => di t i false^2) (fun t => di t i true^2)); (evar_last; [apply (is_derive_pow _ 2 t _ (Q _))|simpl; ring]). }
 assert (BD: forall t, a<=t<=b -> Rabs (dE t)<=(INR d*(4*K))*En t).
 { intros t Ht. set (D := sqrt (En t)). assert (D0: 0<=D) by apply sqrt_pos. assert (DD: D*D = En t) by (apply sqrt_sqrt; auto).
   assert (Pd: prn d (z t) (z' t) D). { intros i s Hi. change (z t i s-z' t i s) with (di t i s). unfold D. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. pose proof (Un t i s Hi). simpl in *. lra. }
   assert (Lc: forall i s, (i<d)%nat -> Rabs (dc t i s)<=K*D). { intros i s Hi. apply (L (z t) (z' t) D D0); auto. intros j r Hj. pose proof (B1 t Ht j r Hj). lra. intros j r Hj. pose proof (B2 t Ht j r Hj). lra. }
   unfold dE. eapply Rle_trans; [apply som_abs|]. eapply Rle_trans; [apply (som_le d _ (fun _ => 4*K*En t))|rewrite som_cst; right; ring]. intros i Hi.
   assert (T: forall s, Rabs (2*di t i s*dc t i s)<=2*K*En t). { intro s. rewrite !Rabs_mult,(Rabs_right 2) by lra. rewrite <- DD. replace (2*K*(D*D)) with (2*D*(K*D)) by ring. apply Rmult_le_compat; auto using Rabs_pos. apply Rmult_le_pos; [lra|apply Rabs_pos]. apply Rmult_le_compat_l; [lra|]. apply (Pd i s Hi). }
   eapply Rle_trans; [apply Rabs_triang|]. pose proof (T false). pose proof (T true). lra. }
 assert (Z0: En t0 = 0). { unfold En. rewrite <- (Rmult_0_r (INR d)),<- (som_cst d 0). apply Rle_antisym; apply som_le; intros i Hi; unfold di; rewrite !(E0 i _ Hi); right; ring. }
 pose proof (gron En dE (INR d*(4*K)) a b t0 t1 ltac:(apply Rmult_le_pos; [apply pos_INR|lra]) t0ab t1ab DE BD Z0) as Z1.
 intros i s Hi. pose proof (Un t1 i s Hi) as Q. unfold di in Q. pose proof (pow2_ge_0 (z t1 i s-z' t1 i s)). assert (W: z t1 i s-z' t1 i s = 0) by nra. lra. Qed.
Lemma sol_inc z A B A' B' : A<=A' -> B'<=B -> sol z A B -> sol z A' B'. Proof. intros ? ? H t Ht. apply H. lra. Qed.
Lemma sol_ext z z' A B : (forall t, A<t<B -> eqn (z t) (z' t)) -> sol z A B -> sol z' A B.
Proof. intros E H t Ht i s Hi. rewrite <- (champ_ext (z t) (z' t) (E t Ht) i s Hi). apply is_derive_ext_loc with (fun t => z t i s); [|apply H; auto]. assert (P0: 0<Rmin (t-A) (B-t)) by (apply Rmin_pos; lra). exists (mkposreal _ P0). intros y Hy. apply Rabs_lt_between' in Hy. simpl in Hy. pose proof (Rmin_l (t-A) (B-t)). pose proof (Rmin_r (t-A) (B-t)). apply E; auto. lra. Qed.
Lemma sol_dec z A B T : sol z A B -> sol (fun t => z (t-T)) (A+T) (B+T).
Proof. intros H t Ht i s Hi. evar_last. apply (is_derive_comp (fun t => z t i s) (fun t => t-T)). apply H; auto; lra. auto_derive. exact I. reflexivity. match goal with |- scal ?a ?b = ?c => change (a*b = c) end. ring. Qed.
Lemma colle_sol f g T A B e : 0<e -> A<T<B -> sol f A (T+e) -> sol g (T-e) B -> eqn (f T) (g T) -> sol (fun t => if Rle_dec t T then f t else g t) A B.
Proof. intros D H Sf Sg E t Ht i s Hi. destruct (Rtotal_order t T) as [L|[L|L]].
 - destruct (Rle_dec t T) as [_|n]; [|lra]. apply is_derive_ext_loc with (fun t => f t i s); [|apply Sf; auto; lra]. exists (mkposreal (T-t) ltac:(lra)). intros y Hy. apply Rabs_lt_between' in Hy. simpl in Hy. destruct (Rle_dec y T); auto. lra.
 - subst t. destruct (Rle_dec T T) as [_|n]; [|lra]. apply (is_derive_ext (fun t => if Rle_dec t T then f t i s else g t i s)). intro y. destruct (Rle_dec y T); reflexivity. apply colle; auto. apply Sf; auto; lra. rewrite (champ_ext _ _ E i s Hi). apply Sg; auto; lra.
 - destruct (Rle_dec t T) as [n|_]; [lra|]. apply is_derive_ext_loc with (fun t => g t i s); [|apply Sg; auto; lra]. exists (mkposreal (t-T) ltac:(lra)). intros y Hy. apply Rabs_lt_between' in Hy. simpl in Hy. destruct (Rle_dec y T); auto. lra. Qed.
(* un arc : solution sur un voisinage de [0,T] *)
Definition arc (x:env R) T (y:env R) := 0<=T /\ exists z e, 0<e /\ sol z (-e) (T+e) /\ eqn (z 0) x /\ eqn (z T) y.
Lemma arc_app x T1 y T2 w : arc x T1 y -> arc y T2 w -> arc x (T1+T2) w.
Proof. intros [P1 [f [e1 [D1 [S1 [F0 F1]]]]]] [P2 [g [e2 [D2 [S2 [G0 G1]]]]]]. split. lra. set (e := Rmin e1 e2). assert (Hd: 0<e) by (unfold e; apply Rmin_pos; auto). assert (H1: e<=e1) by apply Rmin_l. assert (H2: e<=e2) by apply Rmin_r.
 exists (fun t => if Rle_dec t T1 then f t else g (t-T1)),e. split; auto. split; [|split].
 - apply (colle_sol f (fun t => g (t-T1)) T1 _ _ e); auto. lra. eapply sol_inc; [| |exact S1]; lra. eapply sol_inc; [| |apply (sol_dec g _ _ T1 S2)]; lra. intros i s Hi. replace (T1-T1) with 0 by ring. rewrite (F1 i s Hi),(G0 i s Hi). reflexivity.
 - destruct (Rle_dec 0 T1); [auto|lra]. - destruct (Rle_dec (T1+T2) T1). assert (T2 = 0) by lra. subst T2. intros i s Hi. rewrite Rplus_0_r,(F1 i s Hi),<- (G0 i s Hi). apply G1; auto. replace (T1+T2-T1) with T2 by ring. auto. Qed.
Lemma arc_ext x x' T y y' : eqn x x' -> eqn y y' -> arc x T y -> arc x' T y'.
Proof. intros E F [P [z [e [D [S [H K]]]]]]. split; auto. exists z,e. split; auto. split; auto. split; intros i s Hi. rewrite (H i s Hi). auto. rewrite (K i s Hi). auto. Qed.
Lemma arc_0 x T y : 0<T -> arc x T y -> arc x 0 x.
Proof. intros T0 [P [z [e [D [S [H K]]]]]]. split. lra. exists z,(Rmin e T). split. apply Rmin_pos; auto. pose proof (Rmin_l e T). pose proof (Rmin_r e T). split; auto. eapply sol_inc; [| |exact S]; lra. Qed.
Lemma arc_u x T y y' : arc x T y -> arc x T y' -> eqn y y'.
Proof. intros [P1 [f [e1 [D1 [S1 [F0 F1]]]]]] [P2 [g [e2 [D2 [S2 [G0 G1]]]]]]. set (e := Rmin e1 e2). assert (Hd: 0<e) by (unfold e; apply Rmin_pos; auto). assert (H1: e<=e1) by apply Rmin_l. assert (H2: e<=e2) by apply Rmin_r.
 assert (U: eqn (f T) (g T)). { apply (unicite f g (-e) (T+e) 0); try lra. eapply sol_inc; [| |exact S1]; lra. eapply sol_inc; [| |exact S2]; lra. intros i s Hi. now rewrite (F0 i s Hi),(G0 i s Hi). }
 intros i s Hi. rewrite <- (F1 i s Hi),<- (G1 i s Hi). apply U; auto. Qed.
(* un arc ferme se prolonge en un mouvement periodique *)
Section Per.
Variables (T e:R)(f:R->env R). Hypotheses (T0:0<T)(e0:0<e)(Hf:sol f (-e) (T+e))(Hc:eqn (f T) (f 0)).
Definition Fn (n:Z) (t:R) := f (t-IZR n*T).
Lemma sol_Fn n : sol (Fn n) (IZR n*T-e) (IZR n*T+T+e). Proof. unfold Fn. eapply sol_inc; [| |apply (sol_dec f _ _ (IZR n*T) Hf)]; lra. Qed.
Definition Qg (t:R) := Fn (Int_part (t/T)) t.
Lemma ip t : exists n, Int_part (t/T) = n /\ IZR n*T<=t<IZR n*T+T.
Proof. exists (Int_part (t/T)). split; auto. destruct (base_Int_part (t/T)) as [h1 h2]. set (n := IZR (Int_part (t/T))) in *. set (r := t/T) in *. assert (E: t = r*T) by (unfold r; field; lra). assert (n*T<=r*T) by (apply Rmult_le_compat_r; lra). assert (r*T<(n+1)*T) by (apply Rmult_lt_compat_r; lra). lra. Qed.
Lemma ip_u t n : IZR n*T<=t<IZR n*T+T -> Int_part (t/T) = n.
Proof. intro H. destruct (ip t) as [m [-> K]]. assert (A1: IZR m<IZR n+1) by (apply Rmult_lt_reg_r with T; lra). assert (A2: IZR n<IZR m+1) by (apply Rmult_lt_reg_r with T; lra). rewrite <- plus_IZR in A1,A2. apply lt_IZR in A1. apply lt_IZR in A2. lia. Qed.
Lemma Qg_n n t : IZR n*T<=t<=IZR n*T+T -> eqn (Qg t) (Fn n t).
Proof. intro H. destruct (Req_dec t (IZR n*T+T)) as [E|N]. - unfold Qg. rewrite (ip_u _ (n+1)) by (rewrite plus_IZR; lra). unfold Fn. rewrite plus_IZR,E. replace (IZR n*T+T-(IZR n+1)*T) with 0 by ring. replace (IZR n*T+T-IZR n*T) with T by ring. intros i s Hi. symmetry. now apply Hc.
 - unfold Qg. rewrite (ip_u _ n) by lra. intros i s Hi. reflexivity. Qed.
Theorem sol_Qg A B : sol Qg A B.
Proof. intros t _ i s Hi. destruct (ip t) as [n [_ Hn]]. set (r := Rmin T e). assert (r0: 0<r) by (apply Rmin_pos; auto). assert (r1: r<=T) by apply Rmin_l. assert (r2: r<=e) by apply Rmin_r.
 assert (K: sol Qg (IZR n*T-r) (IZR n*T+T)). { set (m := (n-1)%Z). assert (Em: IZR n = IZR m+1) by (unfold m; rewrite minus_IZR; ring).
   apply (sol_ext (fun z => if Rle_dec z (IZR n*T) then Fn m z else Fn n z)).
   - intros z Hz j q Hj. destruct (Rle_dec z (IZR n*T)); symmetry; [apply (Qg_n m)|apply (Qg_n n)]; auto; rewrite ?Em in *; lra.
   - apply (colle_sol (Fn m) (Fn n) _ _ _ r); auto. lra. eapply sol_inc; [| |apply (sol_Fn m)]; rewrite Em; lra. eapply sol_inc; [| |apply (sol_Fn n)]; lra.
     intros j q Hj. rewrite <- (Qg_n m (IZR n*T) ltac:(rewrite Em; lra) j q Hj). apply (Qg_n n); auto; lra. }
 apply K; auto; lra. Qed.
Lemma Qg_per t : eqn (Qg (t+T)) (Qg t).
Proof. destruct (ip t) as [n [_ Hn]]. intros i s Hi. rewrite (Qg_n (n+1) (t+T) ltac:(rewrite plus_IZR; lra) i s Hi),(Qg_n n t ltac:(lra) i s Hi). unfold Fn. rewrite plus_IZR. replace (t+T-(IZR n+1)*T) with (t-IZR n*T) by ring. reflexivity. Qed.
Lemma Qg_f t : 0<=t<=T -> eqn (Qg t) (f t). Proof. intro H. intros i s Hi. rewrite (Qg_n 0 t ltac:(lra) i s Hi). unfold Fn. now rewrite Rmult_0_l,Rminus_0_r. Qed.
End Per.
End Eq.
