(* Deux solutions voisines le restent ; recollement d'une suite infinie de morceaux dont la duree totale est finie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
From Coq Require Import Classical_Prop.
Require Import Suite Flot Arc Sym Code6 Depart6 Vol6 Norm6 Forme6 Unic6 Vols6 Glob6.
Import ListNotations. Open Scope R_scope.
Definition ecartK (B T:R) := 4*exp (3000*(1+B)^4*T).
Lemma ecartK0 B T : 0<ecartK B T. Proof. unfold ecartK. pose proof (exp_pos (3000*(1+B)^4*T)). lra. Qed.
Theorem proche f g d T B de : 0<d -> 0<=T -> sol 1 f (-d) (T+d) -> sol 1 g (-d) (T+d) -> 0<=B -> (forall t p c, 0<=t<=T -> Rabs (f t p c)<=B /\ Rabs (g t p c)<=B) -> (forall p c, Rabs (f 0 p c-g 0 p c)<=de) ->
 forall t, 0<=t<=T -> forall p c, Rabs (f t p c-g t p c)<=ecartK B T*de.
Proof. intros d0 T0 Hf Hg B0 BB H0 t1 H1. set (M := 1+B). assert (M1: 1<=M) by (unfold M; lra). assert (de0: 0<=de) by (eapply Rle_trans; [apply Rabs_pos|exact (H0 A3 CX)]).
 set (di := fun t => (fun p c => f t p c-g t p c):etat). set (dd := fun t => (fun p c => 2*di t p c*(champ 1 (f t) p c-champ 1 (g t) p c)):etat). set (En := fun t => s15 (fun p c => di t p c^2)). set (K := 3000*M^4). assert (K0: 0<=K) by (unfold K; apply Rmult_le_pos; [lra|apply pow_le; lra]).
 assert (DE: forall t, 0<=t<=T -> is_derive En t (s15 (dd t))). { intros t Ht. apply (ds15 (fun t p c => di t p c^2)). intros p c. assert (Q: is_derive (fun t => di t p c) t (champ 1 (f t) p c-champ 1 (g t) p c)). { apply (is_derive_minus (fun t => f t p c) (fun t => g t p c)). apply Hf; lra. apply Hg; lra. }
   evar_last. apply (is_derive_pow (fun t => di t p c) 2 t _ Q). unfold dd. simpl. ring. }
 assert (E1: forall t, 0<=En t) by (intro t; unfold En,s15; repeat apply Rplus_le_le_0_compat; apply pow2_ge_0).
 assert (BD: forall t, 0<=t<=T -> Rabs (s15 (dd t))<=K*En t).
 { intros t Ht. set (N := s15 (fun p c => Rabs (di t p c))). assert (N0: 0<=N) by (unfold N,s15; repeat apply Rplus_le_le_0_compat; apply Rabs_pos). assert (NN: forall p c, Rabs (di t p c)<=N) by (intros p c; apply (s15_un (fun p c => Rabs (di t p c))); intros; apply Rabs_pos).
   assert (L: forall p c, Rabs (champ 1 (f t) p c-champ 1 (g t) p c)<=100*M^4*N). { apply champ_lip; auto. intros p c. pose proof (BB t p c Ht). unfold M; lra. intros p c. pose proof (BB t p c Ht). unfold M; lra. }
   assert (TT: forall a:etat, Rabs (s15 a)<=s15 (fun p c => Rabs (a p c))). { intro u. apply Rabs_le. split. replace (-s15 (fun p c => Rabs (u p c))) with (s15 (fun p c => -Rabs (u p c))) by (unfold s15; ring). apply s15_le. intros p c. pose proof (Rle_abs (-u p c)). rewrite Rabs_Ropp in H. lra. apply s15_le. intros; apply Rle_abs. }
   eapply Rle_trans; [apply TT|]. eapply Rle_trans; [apply (s15_le _ (fun p c => Rabs (di t p c)*(200*M^4*N)))|].
   { intros p c. unfold dd. rewrite !Rabs_mult,(Rabs_right 2) by lra. replace (Rabs (di t p c)*(200*M^4*N)) with (2*Rabs (di t p c)*(100*M^4*N)) by ring. apply Rmult_le_compat_l; auto. apply Rmult_le_pos. lra. apply Rabs_pos. }
   replace (s15 (fun p c => Rabs (di t p c)*(200*M^4*N))) with (200*M^4*N^2) by (unfold N,s15; ring). pose proof (cs15 (fun p c => Rabs (di t p c))) as C. fold N in C. assert (EQ: s15 (fun p c => (fun p c => Rabs (di t p c)) p c^2) = En t) by (unfold En,s15; cbv beta; rewrite !pow2_abs; reflexivity). change (N^2<=15*s15 (fun p c => Rabs (di t p c)^2)) in C. change (s15 (fun p c => Rabs (di t p c)^2) = En t) in EQ. rewrite EQ in C.
   unfold K. replace (3000*M^4*En t) with (200*M^4*(15*En t)) by ring. apply Rmult_le_compat_l; auto. apply Rmult_le_pos; [lra|apply pow_le; lra]. }
 assert (Z0: En 0<=15*de^2). { unfold En. replace (15*de^2) with (s15 (fun _ _ => de^2)) by (unfold s15; ring). apply s15_le. intros p c. unfold di. rewrite <- (pow2_abs (f 0 p c-g 0 p c)). apply pow_incr. split. apply Rabs_pos. apply H0. }
 assert (EX: forall k t, is_derive (fun t => exp (k*t)) t (k*exp (k*t))) by (intros; auto_derive; auto; ring).
 assert (PM: forall k t, 0<=t<=T -> is_derive (fun t => En t*exp (k*t)) t ((s15 (dd t)+k*En t)*exp (k*t))). { intros k t Ht. evar_last. apply (is_derive_mult En (fun t => exp (k*t)) t _ _ (DE t Ht) (EX k t)). intros; apply Rmult_comm. unfold plus,mult; simpl. ring. }
 pose proof (mono_neg (fun t => En t*exp (-K*t)) (fun t => (s15 (dd t)+-K*En t)*exp (-K*t)) 0 t1 (proj1 H1) ltac:(intros t Ht; apply PM; lra)) as Q. cbv beta in Q.
 assert (P: En t1*exp (-K*t1)<=En 0*exp (-K*0)). { apply Q. intros t Ht. pose proof (BD t ltac:(lra)) as b0. apply Rabs_le_between in b0. pose proof (exp_pos (-K*t)). nra. } rewrite Rmult_0_r,exp_0,Rmult_1_r in P.
 set (X := exp (K*T)). assert (X1: 1<=X). { unfold X. rewrite <- exp_0. destruct (Req_dec (K*T) 0) as [->|n]. lra. apply Rlt_le,exp_increasing. assert (0<=K*T) by (apply Rmult_le_pos; lra). lra. }
 assert (P2: En t1<=15*de^2*X). { assert (P3: En t1<=En 0*exp (K*t1)). { replace (En t1) with ((En t1*exp (-K*t1))*exp (K*t1)). apply Rmult_le_compat_r; auto. apply Rlt_le,exp_pos. rewrite Rmult_assoc,<- exp_plus. replace (-K*t1+K*t1) with 0 by ring. rewrite exp_0. ring. }
   assert (P4: exp (K*t1)<=X). { unfold X. destruct (Req_dec (K*t1) (K*T)) as [->|n]. lra. apply Rlt_le,exp_increasing. assert (K*t1<=K*T) by (apply Rmult_le_compat_l; lra). lra. } eapply Rle_trans; [exact P3|]. apply Rmult_le_compat; auto. apply Rlt_le,exp_pos. }
 intros p c. assert (Q3: di t1 p c^2<=(4*X*de)^2). { eapply Rle_trans; [apply (s15_un (fun p c => di t1 p c^2)); intros; apply pow2_ge_0|]. eapply Rle_trans; [exact P2|]. pose proof (pow2_ge_0 de). nra. }
 change (ecartK B T) with (4*X). rewrite <- (Rabs_right (4*X*de)) by (apply Rle_ge; repeat apply Rmult_le_pos; lra). apply Rsqr_le_abs_0. unfold Rsqr. unfold di in Q3. nra. Qed.
(* ---- recollement ---- *)
Section Colle.
Variables (Yn:nat->etat)(T:nat->R)(PQ:nat->R->etat->Prop).
Hypothesis Hrot : forall k t c s y, c^2+s^2 = 1 -> PQ k t y -> PQ k t (rot c s y).
Hypothesis Hp : forall k, 0<T k /\ exists f d c s, 0<d /\ sol 1 f (-d) (T k+d) /\ f 0 = Yn k /\ c^2+s^2 = 1 /\ f (T k) = rot c s (Yn (S k)) /\ forall t, 0<=t<=T k -> PQ k t (f t).
Fixpoint ts (n:nat) : R := match n with O => 0 | S n => ts n+T n end.
Lemma ts_S n : ts n<ts (S n). Proof. simpl. pose proof (proj1 (Hp n)). lra. Qed.
Lemma ts_mon n m : (n<=m)%nat -> ts n<=ts m. Proof. induction 1. lra. pose proof (ts_S m). lra. Qed.
Lemma ts0 n : 0<=ts n. Proof. exact (ts_mon 0 n ltac:(lia)). Qed.
Definition BonneC (dl:R) (n:nat) (f:R->etat) := exists dr, 0<dr /\ sol 1 f (-dl) (ts n+dr) /\ f 0 = Yn 0.
Lemma colleC : exists dl, 0<dl /\ forall n, exists f, BonneC dl n f /\ (exists c s, c^2+s^2 = 1 /\ f (ts n) = rot c s (Yn n)) /\ forall k t, (k<n)%nat -> ts k<=t<=ts (S k) -> PQ k (t-ts k) (f t).
Proof. destruct (Hp 0%nat) as [T0 [f0 [d0 [_ [_ [dp [S0 [F0 _]]]]]]]]. exists d0. split; auto. induction n as [|n [f [[dr [r0 [Sf Ff]]] [[c [s [cs En]]] KP]]]].
 - exists f0. split. exists d0. split; auto. split; auto. eapply sol_inc; [| |exact S0]; simpl; lra. split. exists 1,0. split. ring. simpl. now rewrite rot_1. intros; lia.
 - destruct (Hp n) as [Tn [g [e [c1 [s1 [e0 [Sg [G0 [cs1 [GT KG]]]]]]]]]]. set (Tt := ts n) in *. pose proof (ts0 n) as t0'. fold Tt in t0'.
   set (g' := fun t => rot c s (g (t-Tt))). assert (Sg': sol 1 g' (Tt-e) (Tt+T n+e)). { apply sol_rot; auto. pose proof (sol_dec 1 g _ _ Tt Sg) as Q. eapply sol_inc; [| |exact Q]; lra. }
   set (r := Rmin dr e). assert (R0: 0<r /\ r<=dr /\ r<=e) by (unfold r; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
   assert (EG: forall t, Tt<=t -> (if Rle_dec t Tt then f t else g' t) = g' t). { intros t Ht. destruct (Rle_dec t Tt); auto. replace t with Tt by lra. unfold g'. replace (Tt-Tt) with 0 by ring. now rewrite G0,En. }
   exists (fun t => if Rle_dec t Tt then f t else g' t). change (ts (S n)) with (Tt+T n). split; [|split].
   + exists r. split. lra. split. { change (ts (S n)) with (Tt+T n). apply (colle_sol 1 f g' Tt (-d0) (Tt+T n+r) r); try lra. eapply sol_inc; [| |exact Sf]; lra. eapply sol_inc; [| |exact Sg']; lra. unfold g'. replace (Tt-Tt) with 0 by ring. now rewrite G0,En. } destruct (Rle_dec 0 Tt); auto. lra.
   + exists (c*c1-s*s1),(s*c1+c*s1). split. transitivity ((c^2+s^2)*(c1^2+s1^2)). ring. rewrite cs,cs1. ring. rewrite EG by lra. unfold g'. replace (Tt+T n-Tt) with (T n) by ring. now rewrite GT,rot_rot.
   + intros k t Hk Ht. destruct (Nat.eq_dec k n) as [->|N]. * change (ts (S n)) with (Tt+T n) in Ht. fold Tt. fold Tt in Ht. rewrite EG by lra. unfold g'. apply Hrot; auto. apply KG. lra.
     * pose proof (ts_mon (S k) n ltac:(lia)). fold Tt in H. destruct (Rle_dec t Tt); [|lra]. apply KP; auto. lia. Qed.
Hypothesis Hb : exists L, forall n, ts n<=L.
Theorem recolle_inf : exists F Ti dl, 0<dl /\ 0<Ti /\ (forall n, ts n<Ti) /\ (forall e, 0<e -> exists n, Ti-e<ts n) /\ sol 1 F (-dl) Ti /\ F 0 = Yn 0 /\ forall k t, ts k<=t<=ts (S k) -> PQ k (t-ts k) (F t).
Proof. destruct colleC as [dl [dl0 G]]. destruct Hb as [L HL].
 destruct (completeness (fun r => exists n, r = ts n)) as [Ti [U1 U2]]. { exists L. intros r [n ->]. apply HL. } { exists 0,0%nat. reflexivity. }
 assert (I1: forall n, ts n<Ti). { intro n. pose proof (ts_S n). pose proof (U1 (ts (S n)) ltac:(now exists (S n))). lra. }
 assert (I2: forall e, 0<e -> exists n, Ti-e<ts n). { intros e He. destruct (classic (exists n, Ti-e<ts n)) as [|N]; auto. exfalso. assert (Ti<=Ti-e). { apply U2. intros r [n ->]. destruct (Rle_lt_dec (ts n) (Ti-e)); auto. exfalso. apply N. now exists n. } lra. }
 assert (UQ: forall n m f g t, BonneC dl n f -> BonneC dl m g -> -dl<t<=ts n -> t<=ts m -> f t = g t).
 { intros n m f g t [d1 [p1 [S1 F1]]] [d2 [p2 [S2 F2]]] Ht Ht'. pose proof (ts0 n). pose proof (ts0 m). set (B := Rmin (ts n+d1) (ts m+d2)). assert (B0: 0<B /\ t<B /\ B<=ts n+d1 /\ B<=ts m+d2) by (unfold B; repeat split; try (apply Rmin_glb_lt; lra); [apply Rmin_l|apply Rmin_r]).
   apply (unicite f g (-dl) B 0); try lra. eapply sol_inc; [| |exact S1]; lra. eapply sol_inc; [| |exact S2]; lra. now rewrite F1,F2. }
 set (Vl := fun t p c (r:R) => exists n f, BonneC dl n f /\ t<=ts n /\ f t p c = r). set (F := fun t => (fun p c => iota (Vl t p c)):etat).
 assert (FE: forall n f t, BonneC dl n f -> -dl<t<=ts n -> F t = f t).
 { intros n f t Hf Ht. apply etat_ext. intros p c. unfold F. assert (U: Vl t p c (iota (Vl t p c))). { apply (iota_correct (V := R_CompleteNormedModule) (Vl t p c)). exists (f t p c). split. exists n,f. split; auto. split; auto. lra. intros r [m [g [Hg [Ht' <-]]]]. now rewrite (UQ n m f g t Hf Hg Ht Ht'). }
   destruct U as [m [g [Hg [Ht' E]]]]. rewrite <- E. now rewrite (UQ n m f g t Hf Hg Ht Ht'). }
 exists F,Ti,dl. split; auto. split. { pose proof (I1 0%nat) as q. simpl in q. exact q. } split; auto. split; auto. split; [|split].
 - intros t Ht. destruct (I2 (Ti-t) ltac:(lra)) as [n Hn]. destruct (G n) as [f [Hf _]]. pose proof Hf as [dr [r0 [Sf _]]]. destruct (Sf t ltac:(lra)) as [b0 D]. rewrite (FE n f t Hf) by lra. split; auto. intros p c. assert (P: 0<Rmin (t+dl) (ts n-t)) by (apply Rmin_pos; lra).
   apply (is_derive_ext_loc (fun t => f t p c)); auto. exists (mkposreal _ P). intros z Hz. apply Rabs_lt_between' in Hz. simpl in Hz. pose proof (Rmin_l (t+dl) (ts n-t)). pose proof (Rmin_r (t+dl) (ts n-t)). now rewrite (FE n f z Hf) by lra.
 - destruct (G 0%nat) as [f [Hf _]]. rewrite (FE 0%nat f 0 Hf) by (simpl; lra). destruct Hf as [dr [_ [_ F0]]]. exact F0.
 - intros k t Ht. destruct (G (S k)) as [f [Hf [_ KP]]]. pose proof (ts0 k). rewrite (FE (S k) f t Hf) by lra. apply KP; auto. Qed.
Lemma rang Ti t : (forall e, 0<e -> exists n, Ti-e<ts n) -> 0<=t<Ti -> exists k, ts k<=t<ts (S k).
Proof. intros H Ht. destruct (H (Ti-t) ltac:(lra)) as [n Hn]. assert (K: forall m, t<ts m -> exists k, ts k<=t<ts (S k)). { induction m as [|m IH]; intro Hm. simpl in Hm. lra. destruct (Rlt_le_dec t (ts m)) as [q|q]. now apply IH. exists m. lra. } apply (K n). lra. Qed.
End Colle.
