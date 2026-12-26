(* L'evasion, fin : le mouvement dure pour toujours. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Local Outils Fuite Fuite2. Import ListNotations. Open Scope R_scope.
Definition eq11 (x y:vec) := forall i, (i<11)%nat -> x i = y i.
Lemma solB_inc f A B A' B' : A<=A' -> B'<=B -> solB f A B -> solB f A' B'. Proof. intros ? ? H t Ht. apply H. lra. Qed.
Lemma solB_dec f A B T : solB f A B -> solB (fun t => f (t-T)) (A+T) (B+T).
Proof. intro H. exact (sol_comp _ _ _ false (sol_dec 11 p_base (oo o_base) _ _ _ T (pair_sol f f A B H H))). Qed.
Lemma solB_ext f g A B : (forall t, A<t<B -> eq11 (f t) (g t)) -> solB f A B -> solB g A B.
Proof. intros E H t Ht i Hi. rewrite <- (F_ext (f t) (g t) i (E t Ht)). apply (is_derive_ext_loc (fun t => f t i)); [|now apply H]. assert (P0: 0<Rmin (t-A) (B-t)) by (apply Rmin_pos; lra). exists (mkposreal _ P0). intros y Hy. apply Rabs_lt_between' in Hy. simpl in Hy. pose proof (Rmin_l (t-A) (B-t)). pose proof (Rmin_r (t-A) (B-t)). apply E; auto. lra. Qed.
Lemma colleB f g T A B e : 0<e -> A<T<B -> solB f A (T+e) -> solB g (T-e) B -> eq11 (f T) (g T) -> solB (fun t => if Rle_dec t T then f t else g t) A B.
Proof. intros e0 H Sf Sg E. pose proof (sol_comp _ _ _ false (colle_sol 11 p_base (oo o_base) opB ooB (fun t => pe (f t) (f t)) (fun t => pe (g t) (g t)) T A B e e0 H (pair_sol f f _ _ Sf Sf) (pair_sol g g _ _ Sg Sg) ltac:(intros i s Hi; unfold pe; destruct s; apply E; auto))) as Q.
 apply (solB_ext (fun t i => (if Rle_dec t T then pe (f t) (f t) else pe (g t) (g t)) i false)); [|exact Q]. intros t _ i _. cbv beta. destruct (Rle_dec t T); reflexivity. Qed.
Lemma localB M : 0<=M -> exists h, 0<h /\ forall x:vec, (forall i, (i<11)%nat -> Rabs (x i)<=M) -> exists g, solB g (-h) h /\ forall i, g 0 i = x i.
Proof. intro M0. destruct (existe_local 11 p_base (oo o_base) opB ooB M M0) as [h [h0 H]]. exists h. split; auto. intros x Hx. destruct (H (pe x x) ltac:(intros i s Hi; unfold pe; destruct s; auto)) as [z [Sz Z0]]. exists (fun t i => z t i false). split. exact (sol_comp z _ _ false Sz). intro i. rewrite Z0. reflexivity. Qed.
Lemma crit_ext x y : eq11 x y -> crit x -> crit y.
Proof. intros H C. unfold crit,bonG,bonp,r3,r2,r1,En,Lb,Sx,Wx,X1,Y1,U1,V1 in *. rewrite <- !H by lia. exact C. Qed.
Section Taille.
Variables (f:R->vec)(d T:R). Hypotheses (d0:0<d)(T0:0<T)(Sf:solB f (-d) T)(Cr:crit (f 0)).
Lemma etat_t t : 0<=t<T -> bonG (f t) /\ En (f t) = E0 /\ 2/3<=f t 10%nat /\ 7+5/6<=Sx (f t) /\ Lb (f t)<=-(1/4).
Proof. intro H. destruct (loin_vite f d T d0 T0 Sf Cr t H) as [a [_ [_ b]]]. split. now apply (Bf f d T). split. now apply (Ef f d T). split. lra. split. exact b. now apply (tourne f d T). Qed.
Lemma bouge t i : 0<=t<T -> (i<4)%nat -> Rabs (f t i)<=Rabs (f 0 i)+200*t.
Proof. intros Ht Hi. assert (V: forall s, 0<=s<=t -> is_derive (fun t => f t i) s (f s (4+i)%nat) /\ -200<=f s (4+i)%nat<=200).
 { intros s Hs. split. replace (f s (4+i)%nat) with (F (f s) i) by (cas i 4%nat; try lia; reflexivity). apply Sf; [lra|lia]. destruct (etat_t s ltac:(lra)) as [a [b [c [e g]]]]. destruct (bornes _ a b c e g) as [_ h]. apply Rabs_le_between. apply h. lia. }
 assert (L: forall s, is_derive (fun s:R => 200*s) s 200) by (intro s; evar_last; [apply (is_derive_scal (fun s:R => s) s 200); apply is_derive_id|unfold one; simpl; enR; ring]).
 assert (Q1: f 0 i+200*0<=f t i+200*t). { apply (croit (fun s => f s i+200*s) (fun s => f s (4+i)%nat+200) 0 t); try lra. intros s Hs. apply (dadd (fun s => f s i) (fun s => 200*s)); auto. now apply V. intros s Hs. destruct (V s ltac:(lra)). lra. }
 assert (Q2: 200*0-f 0 i<=200*t-f t i). { apply (croit (fun s => 200*s-f s i) (fun s => 200-f s (4+i)%nat) 0 t); try lra. intros s Hs. apply (dsub (fun s => 200*s) (fun s => f s i)); auto. now apply V. intros s Hs. destruct (V s ltac:(lra)). lra. }
 pose proof (Rle_abs (f 0 i)). pose proof (Rle_abs (-f 0 i)) as K. rewrite Rabs_Ropp in K. apply Rabs_le. lra. Qed.
Lemma taille A t i : T<=A -> 0<=t<T -> (i<11)%nat -> Rabs (f t i)<=288+som 4 (fun i => Rabs (f 0 i))+200*A.
Proof. intros HA Ht Hi. assert (P: 0<=som 4 (fun i => Rabs (f 0 i))) by (apply som_pos; intros; apply Rabs_pos). destruct (Nat.lt_ge_cases i 4) as [h|h].
 - pose proof (bouge t i Ht h). pose proof (som_un 4 (fun i => Rabs (f 0 i)) i ltac:(intros; apply Rabs_pos) h). cbv beta in *. nra.
 - destruct (etat_t t Ht) as [a [b [c [e g]]]]. destruct (bornes _ a b c e g) as [[h1 [h2 h3]] h4]. destruct (Nat.lt_ge_cases i 8) as [k|k]. pose proof (h4 i ltac:(lia)). lra. cas i 11%nat; try lia; rewrite Rabs_right; lra. Qed.
End Taille.
Theorem prolonge x0 d A : 0<d -> 0<A -> crit x0 -> (exists f, solB f (-d) d /\ eq11 (f 0) x0) -> exists f, solB f (-d) A /\ eq11 (f 0) x0.
Proof. intros d0 A0 Cr [f0 [S0 F0]]. set (M := 288+som 4 (fun i => Rabs (x0 i))+200*A). assert (P: 0<=som 4 (fun i => Rabs (x0 i))) by (apply som_pos; intros; apply Rabs_pos). destruct (localB M ltac:(unfold M; lra)) as [h [h0 L]].
 assert (R: forall n, exists f, solB f (-d) (Rmin A (d+INR n*(h/2))) /\ eq11 (f 0) x0).
 { induction n as [|n [f [Sf Ff]]]. - exists f0. split; auto. eapply solB_inc; [| |exact S0]. lra. simpl. eapply Rle_trans; [apply Rmin_r|lra].
   - pose proof (pos_INR n) as nn. set (T := Rmin A (d+INR n*(h/2))) in *. assert (T0: 0<T) by (unfold T; apply Rmin_pos; auto; nra). assert (TA: T<=A) by apply Rmin_l.
     set (e := Rmin (h/2) (T/2)). assert (e0: 0<e /\ e<=h/2 /\ e<=T/2) by (unfold e; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]). set (u := T-e). assert (Hu: 0<=u<T) by (unfold u; lra).
     assert (Cr': crit (f 0)) by (apply (crit_ext x0); auto; intros i Hi; symmetry; now apply Ff).
     destruct (L (f u)) as [g [Sg Fg]]. { intros i Hi. unfold M. replace (som 4 (fun i => Rabs (x0 i))) with (som 4 (fun i => Rabs (f 0 i))) by (cbn [som]; rewrite !Ff by lia; reflexivity). now apply (taille f d T d0 T0 Sf Cr'). }
     exists (fun t => if Rle_dec t u then f t else g (t-u)). split.
     + apply (solB_inc _ (-d) (u+h)). lra. rewrite S_INR. unfold u. assert (Rmin A (d+(INR n+1)*(h/2))<=T+h/2); [|lra]. unfold T. unfold Rmin. destruct (Rle_dec A (d+(INR n+1)*(h/2))),(Rle_dec A (d+INR n*(h/2))); lra.
       apply (colleB f (fun t => g (t-u)) u (-d) (u+h) e); try lra. eapply solB_inc; [| |exact Sf]; unfold u; lra. eapply solB_inc; [| |exact (solB_dec g _ _ u Sg)]; lra. intros i Hi. rewrite Rminus_diag_eq by reflexivity. now rewrite Fg.
     + destruct (Rle_dec 0 u); [exact Ff|lra]. }
 destruct (nfloor_ex (A/(h/2)) ltac:(apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra])) as [n [_ Hn]]. destruct (R (S n)) as [f [Sf Ff]]. exists f. split; auto. eapply solB_inc; [| |exact Sf]. lra. rewrite S_INR.
 assert (K: A = A/(h/2)*(h/2)) by (field; lra). assert (A/(h/2)*(h/2)<=(INR n+1)*(h/2)) by (apply Rmult_le_compat_r; lra). apply Rmin_glb; lra. Qed.
Section Toujours.
Variables (x0:vec)(d:R). Hypotheses (d0:0<d)(Cr:crit x0)(H0:exists f, solB f (-d) d /\ eq11 (f 0) x0).
Definition Val t i v := exists f, solB f (-d) (Rmax 1 (t+1)) /\ eq11 (f 0) x0 /\ v = f t i.
Definition Qt (t:R) : vec := fun i => iota (Val t i).
Lemma Qt_f f A t : 0<A -> solB f (-d) A -> eq11 (f 0) x0 -> -d<t<A -> eq11 (Qt t) (f t).
Proof. intros A0 Sf Ff Ht i Hi. assert (U: forall v, Val t i v -> v = f t i). { intros v [g [Sg [Fg ->]]]. pose proof (Rmax_l 1 (t+1)). pose proof (Rmax_r 1 (t+1)). set (B := Rmin A (Rmax 1 (t+1))). assert (B1: B<=A) by apply Rmin_l. assert (B2: B<=Rmax 1 (t+1)) by apply Rmin_r. assert (B3: 0<B) by (apply Rmin_pos; lra). assert (B4: t<B) by (apply Rmin_glb_lt; lra).
   apply (uniB g f (-d) B 0); auto; try lra. eapply solB_inc; [| |exact Sg]; lra. eapply solB_inc; [| |exact Sf]; lra. intros k Hk. now rewrite Fg,Ff. }
 apply U. apply (iota_correct (V := R_CompleteNormedModule) (Val t i)). pose proof (Rmax_l 1 (t+1)). destruct (prolonge x0 d (Rmax 1 (t+1)) d0 ltac:(lra) Cr H0) as [g [Sg Fg]]. exists (g t i). split. exists g. auto. intros v Hv. rewrite (U v Hv). apply U. exists g. auto. Qed.
Theorem pour_toujours : (forall A, solB Qt (-d) A) /\ eq11 (Qt 0) x0.
Proof. split. - intro A. set (B := Rmax 1 A). assert (B1: 0<B) by (pose proof (Rmax_l 1 A); unfold B; lra). destruct (prolonge x0 d B d0 B1 Cr H0) as [f [Sf Ff]]. apply (solB_ext f). intros t Ht i Hi. symmetry. apply (Qt_f f B); auto. pose proof (Rmax_r 1 A). fold B in H. lra. eapply solB_inc; [| |exact Sf]. lra. apply Rmax_r.
 - destruct H0 as [f [Sf Ff]]. intros i Hi. rewrite (Qt_f f d 0 d0 Sf Ff ltac:(lra) i Hi). now apply Ff. Qed.
End Toujours.
