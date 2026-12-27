(* Entre deux points releves, parmi les chaines a n pas, il y en a une qui coute le moins cher. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Mini30 Base30 Chaine30. Open Scope R_scope.
Section Cv.
Variable m : nat.
Definition cv (g:(nat->R)->R) (t:nat->R) := forall e, 0<e -> exists r, 0<r /\ forall z, clo m r z t -> Rabs (g z-g t)<=e.
Lemma cv_co k t : (k<m)%nat -> cv (fun z => z k) t. Proof. intros Hk e e0. exists e. split; auto. intros z H. apply Rlt_le. now apply H. Qed.
Lemma cv_c c t : cv (fun _ => c) t. Proof. intros e e0. exists 1. split. lra. intros. replace (c-c) with 0 by ring. rewrite Rabs_R0. lra. Qed.
Lemma cv_add f g t : cv f t -> cv g t -> cv (fun z => f z+g z) t.
Proof. intros F G e e0. destruct (F (e/2) ltac:(lra)) as [r [r0 Hr]]. destruct (G (e/2) ltac:(lra)) as [s [s0 Hs]]. exists (Rmin r s). pose proof (Rmin_l r s). pose proof (Rmin_r r s). split. now apply Rmin_glb_lt. intros z Hz.
 assert (A: Rabs (f z-f t)<=e/2) by (apply Hr; intros k Hk; pose proof (Hz k Hk); lra). assert (B: Rabs (g z-g t)<=e/2) by (apply Hs; intros k Hk; pose proof (Hz k Hk); lra). replace (f z+g z-(f t+g t)) with ((f z-f t)+(g z-g t)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma cv_f phi g t : continuous phi (g t) -> cv g t -> cv (fun z => phi (g z)) t.
Proof. intros C H e e0. destruct (proj1 (filterlim_locally phi (phi (g t))) C (mkposreal e e0)) as [d Hd]. pose proof (cond_pos d) as dp. destruct (H (d/2) ltac:(lra)) as [r [r0 Hr]]. exists r. split; auto. intros z Hz. apply Rlt_le. apply (Hd (g z)). change (Rabs (g z-g t)<d). specialize (Hr z Hz). lra. Qed.
Lemma cv_ext f g t : (forall z, f z = g z) -> cv f t -> cv g t. Proof. intros E H e e0. destruct (H e e0) as [r [r0 Hr]]. exists r. split; auto. intros z Hz. rewrite <- !E. now apply Hr. Qed.
Lemma cv_scal c f t : cv f t -> cv (fun z => c*f z) t. Proof. apply (cv_f (fun x => c*x)). eapply cont_d. auto_derive; auto. Qed.
Lemma cv_car f t : cv f t -> cv (fun z => f z*f z) t. Proof. apply (cv_f (fun x => x*x)). eapply cont_d. auto_derive; auto. Qed.
Lemma cv_mul f g t : cv f t -> cv g t -> cv (fun z => f z*g z) t.
Proof. intros F G. apply (cv_ext (fun z => /4*((f z+g z)*(f z+g z))+-/4*((f z+-1*g z)*(f z+-1*g z)))). intro z. field. apply cv_add; apply cv_scal; apply cv_car; apply cv_add; auto. now apply cv_scal. Qed.
Lemma cv_inv f t : f t<>0 -> cv f t -> cv (fun z => /f z) t. Proof. intros N. apply (cv_f Rinv). eapply cont_d. auto_derive; auto. Qed.
Lemma cv_som n (f:nat->(nat->R)->R) t : (forall j, (j<n)%nat -> cv (f j) t) -> cv (fun z => som n (fun j => f j z)) t.
Proof. induction n as [|n IH]; intro H; cbn [som]. apply cv_c. apply (cv_add (fun z => som n (fun j => f j z)) (f n)). apply IH. intros; apply H; lia. apply H; lia. Qed.
Lemma cv_le g t c (C:(nat->R)->Prop) : cv g t -> (forall r, 0<r -> exists z', C z' /\ clo m r z' t) -> (forall z, C z -> g z<=c) -> g t<=c.
Proof. intros G A H. apply Rnot_lt_le. intro N. destruct (G ((g t-c)/2) ltac:(lra)) as [r [r0 Hr]]. destruct (A r r0) as [z [Cz K]]. specialize (Hr z K). specialize (H z Cz). apply Rabs_le_between in Hr. lra. Qed.
Lemma cv_ge g t c (C:(nat->R)->Prop) : cv g t -> (forall r, 0<r -> exists z', C z' /\ clo m r z' t) -> (forall z, C z -> c<=g z) -> c<=g t.
Proof. intros G A H. assert (Q: -1*g t<=-c); [|lra]. apply (cv_le (fun z => -1*g z) t (-c) C); auto. now apply cv_scal. intros z Hz. specialize (H z Hz). lra. Qed.
Lemma cv_eq g t c (C:(nat->R)->Prop) : cv g t -> (forall r, 0<r -> exists z', C z' /\ clo m r z' t) -> (forall z, C z -> g z = c) -> g t = c.
Proof. intros G A H. apply Rle_antisym. apply (cv_le g t c C); auto. intros z Hz. rewrite (H z Hz). lra. apply (cv_ge g t c C); auto. intros z Hz. rewrite (H z Hz). lra. Qed.
Section P.
Variables (f:(nat->R)->nat->R) (t:nat->R). Hypothesis Hf : forall i, (i<4)%nat -> cv (fun V => f V i) t.
Lemma cv_mo i j : (i<4)%nat -> (j<4)%nat -> cv (fun V => f V i-f V j) t. Proof. intros Hi Hj. apply (cv_ext (fun V => f V i+-1*f V j)). intro; ring. apply cv_add; auto. apply cv_scal; auto. Qed.
Lemma cv_s1 e : cv (fun V => s1 e (f V)) t. Proof. destruct e as [|[|e]]; cbn [s1]. apply Hf; lia. apply Hf; lia. apply cv_mo; lia. Qed.
Lemma cv_s2 e : cv (fun V => s2 e (f V)) t. Proof. destruct e as [|[|e]]; cbn [s2]. apply Hf; lia. apply Hf; lia. apply cv_mo; lia. Qed.
Lemma cv_q e : cv (fun V => s1 e (f V)^2+s2 e (f V)^2) t. Proof. apply (cv_ext (fun V => s1 e (f V)*s1 e (f V)+s2 e (f V)*s2 e (f V))). intro; ring. apply cv_add; apply cv_car. apply cv_s1. apply cv_s2. Qed.
Lemma cv_ns e : cv (fun V => ns e (f V)) t. Proof. unfold ns,nr. apply (cv_f sqrt). apply continuous_sqrt. apply cv_q. Qed.
Lemma cv_Kq m1 m2 m3 : cv (fun V => Kq m1 m2 m3 (f V)) t.
Proof. unfold Kq,tr. apply (cv_ext (fun V => /(2*Ms m1 m2 m3)*(mu m1 m2 m3 0*(s1 0 (f V)^2+s2 0 (f V)^2)+mu m1 m2 m3 1*(s1 1 (f V)^2+s2 1 (f V)^2)+mu m1 m2 m3 2*(s1 2 (f V)^2+s2 2 (f V)^2)))). intro; unfold Rdiv; ring. apply cv_scal. apply cv_add. apply cv_add; apply cv_scal; apply cv_q. apply cv_scal,cv_q. Qed.
Lemma cv_W m1 m2 m3 dl : (forall e, (e<3)%nat -> ns e (f t)<>0) -> cv (fun V => W m1 m2 m3 dl (f V)) t.
Proof. intro N. assert (Q: forall e, (e<3)%nat -> cv (fun V => mu m1 m2 m3 e*(/ns e (f V)+dl*/ns e (f V)^2)) t). { intros e He. apply cv_scal. apply cv_add. apply cv_inv; auto. apply cv_ns. apply cv_scal. apply (cv_ext (fun V => /(ns e (f V)*ns e (f V)))). intro; f_equal; ring. apply (cv_inv (fun V => ns e (f V)*ns e (f V))). specialize (N e He). apply Rmult_integral_contrapositive. auto. apply cv_car,cv_ns. }
 unfold W,tr. apply cv_add. apply cv_add; apply Q; lia. apply Q; lia. Qed.
End P.
End Cv.
Definition uV (V:nat->R) (j i:nat) := V (S (10*j+i)).
Definition adm n X Y tau (Z:nat->nat->R) := 0<tau /\ chn n Z /\ ext10 (Z 0%nat) X /\ ext10 (Z n) Y.
Lemma chn_ext n Z Z' : (forall j, (j<=n)%nat -> ext10 (Z j) (Z' j)) -> chn n Z -> chn n Z'.
Proof. intros E [A B]. split. intros j Hj. apply (rel_ext (Z j)); auto. intros j e Hj He. destruct (l_ext e _ _ He (E j ltac:(lia))) as [<- <-]. destruct (l_ext e _ _ He (E (S j) ltac:(lia))) as [<- <-]. now apply B. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Cst := (Cst m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation Ms := (Ms m1 m2 m3).
Lemma dfr_ext' x y x' y' : ext4 x x' -> ext4 y y' -> ext4 (dfr x y) (dfr x' y'). Proof. intros A B i Hi. unfold dfr. now rewrite A,B. Qed.
Lemma Cst_ext dl h tau n Z Z' : (forall j, (j<=n)%nat -> ext10 (Z j) (Z' j)) -> Cst dl h tau n Z = Cst dl h tau n Z'.
Proof. intro E. unfold Chaine30.Cst. assert (Q: forall k, (k<=n)%nat -> som k (fun j => Kq (dfr (Z j) (Z (S j)))/tau+tau*(W dl (Z j)+h)) = som k (fun j => Kq (dfr (Z' j) (Z' (S j)))/tau+tau*(W dl (Z' j)+h))); [|now apply Q]. induction k as [|k IH]; intro Hk; cbn [som]. reflexivity. rewrite IH by lia. rewrite (W_ext m1 m2 m3 dl _ _ (ext10_4 _ _ (E k ltac:(lia)))). now rewrite (Kq_ext m1 m2 m3 _ _ (dfr_ext' _ _ _ _ (ext10_4 _ _ (E k ltac:(lia))) (ext10_4 _ _ (E (S k) ltac:(lia))))). Qed.
Lemma l_n z e : rel z -> (e<3)%nat -> l1 e z^2+l2 e z^2 = ns e z.
Proof. intros R He. destruct (R e He) as [R1 [R2 R3]]. pose proof (ns2 e z) as K. rewrite <- R1,<- R2 in K. apply Rsqr_inj; [nra|lra|unfold Rsqr; nra]. Qed.
Section E.
Variables dl h : R. Variable n : nat. Variables X Y : nat->R. Hypotheses (Hdl : 0<dl) (Hh : 0<h) (Hn : (1<=n)%nat) (XY : 0<Kq (dfr X Y)) (RY : rel Y).
Lemma Cst0 tau Z : adm n X Y tau Z -> 0<=Cst dl h tau n Z.
Proof. intros [t0 [[A _] _]]. apply som_pos. intros j Hj. pose proof (Kq0 m1 m2 m3 M1 M2 M3 (dfr (Z j) (Z (S j)))) as k0. destruct (W0 m1 m2 m3 M1 M2 M3 dl (Z j) ltac:(lra) (fun e He => proj2 (proj2 (A j ltac:(lia) e He))) 0%nat ltac:(lia)) as [p [q _]]. apply Rplus_le_le_0_compat. apply Rmult_le_pos; auto. now apply Rlt_le,Rinv_0_lt_compat. apply Rmult_le_pos; lra. Qed.
Section B.
Variable M : R. Hypothesis M0 : 0<M.
Definition t0_ := Kq (dfr X Y)/(INR n*M).
Lemma n1 : 1<=INR n. Proof. replace 1 with (INR 1) by reflexivity. now apply le_INR. Qed.
Lemma t00 : 0<t0_. Proof. pose proof n1. apply Rdiv_lt_0_compat; auto. nra. Qed.
Lemma bt tau Z : adm n X Y tau Z -> Cst dl h tau n Z<=M -> t0_<=tau<=M/h.
Proof. intros [tp [Hc [E0 E1]]] HM. pose proof n1 as n1. split.
 - pose proof (Kq_som m1 m2 m3 M1 M2 M3 n X Z (fun i Hi => eq_sym (ext10_4 _ _ E0 i Hi))) as A. rewrite (Kq_ext m1 m2 m3 _ _ (dfr_ext' X (Z n) X Y (fun i _ => eq_refl) (ext10_4 _ _ E1))) in A. pose proof (somK m1 m2 m3 M1 M2 M3 dl h tau M n Z Hdl Hh tp Hc HM n (le_n n)) as B.
   unfold t0_. apply (Rmult_le_reg_r (INR n*M)). nra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by nra. eapply Rle_trans; [exact A|]. replace (tau*(INR n*M)) with (INR n*(M*tau)) by ring. apply Rmult_le_compat_l; lra.
 - pose proof (duree m1 m2 m3 M1 M2 M3 dl h tau M n Z Hdl Hh tp Hc HM) as D. apply (Rmult_le_reg_r h); auto. replace (M/h*h) with M by (field; lra). assert (0<tau*h) by now apply Rmult_lt_0_compat. nra. Qed.
Definition dm_ := Rmin (Rmin (mu 0) (Rmin (mu 1) (mu 2))*t0_/M) (Rmin (ns 0 Y) (Rmin (ns 1 Y) (ns 2 Y))).
Lemma dm0 : 0<dm_.
Proof. unfold dm_. pose proof (mu0 m1 m2 m3 M1 M2 M3) as mp. pose proof t00. apply Rmin_glb_lt. apply Rdiv_lt_0_compat; auto. apply Rmult_lt_0_compat; auto. repeat apply Rmin_glb_lt; auto. repeat apply Rmin_glb_lt; apply RY; lia. Qed.
Lemma bd tau Z : adm n X Y tau Z -> Cst dl h tau n Z<=M -> forall j e, (j<=n)%nat -> (e<3)%nat -> dm_<=ns e (Z j).
Proof. intros HA HM j e Hj He. destruct (bt tau Z HA HM) as [B1 _]. destruct HA as [tp [Hc [E0 E1]]]. pose proof t00 as t00. pose proof (mu0 m1 m2 m3 M1 M2 M3) as mp. destruct (Nat.eq_dec j n) as [->|N].
 - destruct (s_ext e _ _ (ext10_4 _ _ E1)) as [_ [_ ->]]. unfold dm_. eapply Rle_trans; [apply Rmin_r|]. revert e He. apply t3. apply Rmin_l. eapply Rle_trans; [apply Rmin_r|apply Rmin_l]. eapply Rle_trans; [apply Rmin_r|apply Rmin_r].
 - unfold dm_. eapply Rle_trans; [apply Rmin_l|]. set (a := Rmin (mu 0) (Rmin (mu 1) (mu 2))). assert (Ha: a<=mu e). { unfold a. revert e He. apply t3. apply Rmin_l. eapply Rle_trans; [apply Rmin_r|apply Rmin_l]. eapply Rle_trans; [apply Rmin_r|apply Rmin_r]. } assert (a0: 0<a) by (unfold a; repeat apply Rmin_glb_lt; auto).
   destruct (term m1 m2 m3 M1 M2 M3 dl h tau M n Z Hdl Hh tp Hc HM j ltac:(lia)) as [k0 [w0 T]]. pose proof (fun e He => proj2 (proj2 (proj1 Hc j Hj e He))) as P. destruct (W0 m1 m2 m3 M1 M2 M3 dl (Z j) ltac:(lra) P e He) as [_ [w1 _]]. pose proof (P e He) as p0. set (q := ns e (Z j)) in *.
   assert (0<=Kq (dfr (Z j) (Z (S j)))/tau) by (apply Rmult_le_pos; auto; now apply Rlt_le,Rinv_0_lt_compat). assert (T1: tau*(mu e*/q)<=M). { apply Rle_trans with (tau*(W dl (Z j)+h)); [|lra]. apply Rmult_le_compat_l; lra. }
   apply (Rmult_le_reg_r (M*/q)). apply Rmult_lt_0_compat; auto. now apply Rinv_0_lt_compat. replace (q*(M*/q)) with M by (field; lra). replace (a*t0_/M*(M*/q)) with (t0_*(a*/q)) by (field; lra). eapply Rle_trans; [|exact T1]. pose proof (Rinv_0_lt_compat q p0). apply Rmult_le_compat; try lra. apply Rmult_le_pos; lra. apply Rmult_le_compat_r; lra. Qed.
Definition amx := Rmax (Rmax (ns 0 X) (Rmax (ns 1 X) (ns 2 X))) 0+sqrt (2*Ms/Rmin (mu 0) (Rmin (mu 1) (mu 2))*(M*M/h)).
Lemma bx tau Z : adm n X Y tau Z -> Cst dl h tau n Z<=M -> forall j e, (j<=n)%nat -> (e<3)%nat -> ns e (Z j)<=amx.
Proof. intros [tp [Hc [E0 E1]]] HM j e Hj He. pose proof (loin_ m1 m2 m3 M1 M2 M3 dl h tau M n Z Hdl Hh tp Hc HM j Hj) as L. pose proof (Kq_n m1 m2 m3 M1 M2 M3 e (dfr (Z 0%nat) (Z j)) He) as K. pose proof (mu0 m1 m2 m3 M1 M2 M3) as mp. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp.
 set (a := Rmin (mu 0) (Rmin (mu 1) (mu 2))) in *. assert (Ha: a<=mu e). { unfold a. clear K. revert e He. apply t3. apply Rmin_l. eapply Rle_trans; [apply Rmin_r|apply Rmin_l]. eapply Rle_trans; [apply Rmin_r|apply Rmin_r]. } assert (a0: 0<a) by (unfold a; repeat apply Rmin_glb_lt; auto).
 destruct (ns_tri e (Z 0%nat) (Z j)) as [_ T]. eapply Rle_trans; [exact T|]. unfold amx. fold a. apply Rplus_le_compat.
 - destruct (s_ext e _ _ (ext10_4 _ _ E0)) as [_ [_ ->]]. eapply Rle_trans; [|apply Rmax_l]. clear T K Ha. revert e He. apply t3. apply Rmax_l. eapply Rle_trans; [|apply Rmax_r]. apply Rmax_l. eapply Rle_trans; [|apply Rmax_r]. apply Rmax_r.
 - rewrite <- (sqrt_pow2 _ (ns0 e (dfr (Z 0%nat) (Z j)))). apply sqrt_le_1_alt. eapply Rle_trans; [exact K|]. apply Rmult_le_compat; auto. apply Rlt_le,Rdiv_lt_0_compat; auto. lra. now apply Kq0. apply Rmult_le_compat_l. lra. now apply Rinv_le_contravar. Qed.
Definition BB := M/h+1+amx.
Lemma bz tau Z : adm n X Y tau Z -> Cst dl h tau n Z<=M -> tau<=BB /\ forall j i, (j<=n)%nat -> (i<10)%nat -> Rabs (Z j i)<=BB.
Proof. intros HA HM. pose proof (bt tau Z HA HM) as B1. pose proof (bx tau Z HA HM) as B2. pose proof t00 as t00. assert (A0: 0<=amx). { unfold amx. pose proof (Rmax_r (Rmax (ns 0 X) (Rmax (ns 1 X) (ns 2 X))) 0). pose proof (sqrt_pos (2*Ms/Rmin (mu 0) (Rmin (mu 1) (mu 2))*(M*M/h))). lra. } assert (H0: 0<=M/h) by (apply Rlt_le,Rdiv_lt_0_compat; lra). unfold BB. split. lra. intros j i Hj Hi.
 pose proof (proj1 (proj1 (proj2 HA)) j Hj) as R. assert (N: forall e, (e<3)%nat -> Rabs (s1 e (Z j))<=amx /\ Rabs (s2 e (Z j))<=amx /\ Rabs (l1 e (Z j))<=1+amx /\ Rabs (l2 e (Z j))<=1+amx).
 { intros e He. pose proof (B2 j e Hj He) as b. pose proof (l_n (Z j) e R He) as l. pose proof (nr_x (s1 e (Z j)) (s2 e (Z j))) as x1. pose proof (nr_y (s1 e (Z j)) (s2 e (Z j))) as x2. change (nr (s1 e (Z j)) (s2 e (Z j))) with (ns e (Z j)) in *. split. lra. split. lra. split; apply Rabs_le; nra. }
 destruct (N 0%nat ltac:(lia)) as [a1 [a2 [a3 a4]]]. destruct (N 1%nat ltac:(lia)) as [b1 [b2 [b3 b4]]]. destruct (N 2%nat ltac:(lia)) as [_ [_ [c3 c4]]]. cbn [s1 s2] in *. unfold l1,l2 in *. simpl Nat.add in *. do 10 (destruct i as [|i]; [lra|]). lia. Qed.
End B.
Theorem chaine_min tau0 Z0 : adm n X Y tau0 Z0 -> exists tau Z, adm n X Y tau Z /\ forall tau' Z', adm n X Y tau' Z' -> Cst dl h tau n Z<=Cst dl h tau' n Z'.
Proof. intro H0. set (M := Cst dl h tau0 n Z0+1). pose proof (Cst0 _ _ H0) as C0. assert (M0: 0<M) by (unfold M; lra). set (m := S (10*(n+1))). set (cst := fun V => Cst dl h (V 0%nat) n (uV V)). set (C := fun V => adm n X Y (V 0%nat) (uV V) /\ cst V<=M).
 assert (Enc: forall tau Z, adm n X Y tau Z -> Cst dl h tau n Z<=M -> exists V, C V /\ cst V = Cst dl h tau n Z).
 { intros tau Z [t0 [Hc [E0 E1]]] HM. set (V := fun k => match k with O => tau | S k => Z (k/10)%nat (k mod 10)%nat end). assert (E: forall j, ext10 (Z j) (uV V j)). { intros j i Hi. unfold uV,V. assert ((10*j+i)/10 = j)%nat as ->. { symmetry. apply (Nat.div_unique _ 10 j i); lia. } assert ((10*j+i) mod 10 = i)%nat as ->. { symmetry. apply (Nat.mod_unique _ 10 j i); lia. } reflexivity. }
   assert (Q: cst V = Cst dl h tau n Z). { unfold cst. change (V 0%nat) with tau. symmetry. apply Cst_ext. intros; apply E. } exists V. split; auto. split; [|rewrite Q; auto]. split. exact t0. split. apply (chn_ext n Z); auto. split; intros i Hi; rewrite <- (E _ i Hi); auto. }
 destruct (mini m (BB M) C cst) as [V [CV Hmin]].
 - destruct (Enc tau0 Z0 H0 ltac:(unfold M; lra)) as [V [CV _]]. now exists V.
 - intros V [A B] k Hk. destruct (bz M M0 (V 0%nat) (uV V) A B) as [b1 b2]. destruct k as [|k]. rewrite Rabs_right; auto. destruct A. lra. unfold m in Hk. pose proof (Nat.div_mod_eq k 10) as D. pose proof (Nat.mod_upper_bound k 10 ltac:(lia)) as U. specialize (b2 (k/10)%nat (k mod 10)%nat ltac:(lia) U). unfold uV in b2. rewrite <- D in b2. exact b2.
 - intros V [A _]. now apply Cst0.
 - intros t At. assert (Co: forall j i, (j<=n)%nat -> (i<10)%nat -> cv m (fun V => uV V j i) t) by (intros j i Hj Hi; apply (cv_co m (S (10*j+i))); unfold m; lia). assert (Co4: forall j, (j<=n)%nat -> forall i, (i<4)%nat -> cv m (fun V => uV V j i) t) by (intros; apply Co; lia).
   assert (T0: t0_ M<=t 0%nat). { apply (cv_ge m (fun V => V 0%nat) t _ C); auto. apply cv_co. unfold m. lia. intros V [A B]. now apply (bt M M0 _ (uV V)). } pose proof (t00 M M0) as t00.
   assert (Nd: forall j e, (j<=n)%nat -> (e<3)%nat -> dm_ M<=ns e (uV t j)). { intros j e Hj He. apply (cv_ge m (fun V => ns e (uV V j)) t _ C); auto. apply (cv_ns m (fun V => uV V j)); auto. intros V [A B]. now apply (bd M M0 (V 0%nat) (uV V)). } pose proof (dm0 M M0) as dm0.
   assert (Cc: cv m cst t). { unfold cst,Chaine30.Cst. apply (cv_som m n (fun j V => Kq (dfr (uV V j) (uV V (S j)))/V 0%nat+V 0%nat*(W dl (uV V j)+h))). intros j Hj. apply cv_add; apply cv_mul.
     - apply (cv_Kq m (fun V => dfr (uV V j) (uV V (S j)))). intros i Hi. unfold dfr. apply (cv_ext m (fun V => uV V (S j) i+-1*uV V j i)). intro; ring. apply cv_add. apply Co4; auto. apply cv_scal. apply Co4; auto. lia.
     - apply (cv_inv m (fun V => V 0%nat)). lra. apply cv_co. unfold m. lia.
     - apply cv_co. unfold m. lia.
     - apply cv_add; [|apply cv_c]. apply (cv_W m (fun V => uV V j)). apply Co4. lia. intros e He. pose proof (Nd j e ltac:(lia) He). lra. }
   exists t. split; [|intros e e0; destruct (Cc e e0) as [r [r0 Hr]]; exists r; split; auto]. split.
   + split. lra. split; [split|split].
     * intros j Hj e He. assert (L1: cv m (fun V => l1 e (uV V j)) t) by (unfold l1; apply Co; lia). assert (L2: cv m (fun V => l2 e (uV V j)) t) by (unfold l2; apply Co; lia). assert (S1_: cv m (fun V => s1 e (uV V j)) t) by (apply (cv_s1 m (fun V => uV V j)); auto). assert (S2_: cv m (fun V => s2 e (uV V j)) t) by (apply (cv_s2 m (fun V => uV V j)); auto).
       assert (R: forall V, C V -> rel (uV V j)) by (intros V [[_ [[A _] _]] _]; now apply A). split; [|split].
       -- assert (Q: l1 e (uV t j)*l1 e (uV t j)+-1*(l2 e (uV t j)*l2 e (uV t j))+-1*s1 e (uV t j) = 0); [|lra]. apply (cv_eq m (fun V => l1 e (uV V j)*l1 e (uV V j)+-1*(l2 e (uV V j)*l2 e (uV V j))+-1*s1 e (uV V j)) t 0 C); auto. apply cv_add. apply cv_add. now apply cv_car. apply cv_scal. now apply cv_car. now apply cv_scal. intros V CV. destruct (R V CV e He) as [r1 _]. rewrite <- r1. ring.
       -- assert (Q: 2*(l1 e (uV t j)*l2 e (uV t j))+-1*s2 e (uV t j) = 0); [|lra]. apply (cv_eq m (fun V => 2*(l1 e (uV V j)*l2 e (uV V j))+-1*s2 e (uV V j)) t 0 C); auto. apply cv_add. apply cv_scal. now apply cv_mul. now apply cv_scal. intros V CV. destruct (R V CV e He) as [_ [r1 _]]. rewrite <- r1. ring.
       -- pose proof (Nd j e Hj He). lra.
     * intros j e Hj He. apply (cv_ge m (fun V => l1 e (uV V j)*l1 e (uV V (S j))+l2 e (uV V j)*l2 e (uV V (S j))) t 0 C); auto. apply cv_add; apply cv_mul; unfold l1,l2; apply Co; lia. intros V [[_ [[_ B] _]] _]. now apply B.
     * intros i Hi. apply (cv_eq m (fun V => uV V 0 i) t _ C); auto. apply Co; auto. lia. intros V [[_ [_ [A _]]] _]. now apply A.
     * intros i Hi. apply (cv_eq m (fun V => uV V n i) t _ C); auto. intros V [[_ [_ [_ A]]] _]. now apply A.
   + apply (cv_le m cst t M C); auto. intros V [_ B]. exact B.
 - exists (V 0%nat),(uV V). split. apply CV. intros tau' Z' H'. change (cst V<=Cst dl h tau' n Z'). destruct (Rle_dec (Cst dl h tau' n Z') M) as [L|L]. destruct (Enc tau' Z' H' L) as [V' [CV' <-]]. now apply Hmin. destruct CV as [_ CV]. lra. Qed.
End E.
End C.
