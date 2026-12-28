(* Justesse des operations de Poly, et lancement du moteur generique avec ces polynomes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Champ Poly. Import ListNotations. Open Scope R_scope.
Definition coh {n} (T:tm n) := no T = gr n (co T) /\ tn T = somz (no T).
Lemma fin_coh {n} (A:pt n) e : coh (fin A e). Proof. split; reflexivity. Qed.
Lemma shP c : Rabs (iz c*/u1-iz (dcl c))<=1.
Proof. unfold dcl. rewrite BigZ.spec_shiftr,sr by (rewrite P56; lia). pose proof (div_bas (zz c) (2^zz P) (p2 (zz P) ltac:(rewrite P56; lia))) as [A B]. unfold Num.un. unfold Rdiv in *. apply Rabs_le. lra. Qed.
Lemma iu : 0</u1. Proof. apply Rinv_0_lt_compat,u1p. Qed.
Lemma toN_ok a : (0<=zz a)%Z -> nn (BigZ.to_N a) = zz a.
Proof. intro H. destruct a as [n|n]; cbn [BigZ.to_N]. reflexivity. change (zz (BigZ.Neg n)) with (-nn n)%Z in *. pose proof (nnp n). lia. Qed.
(* multiplication par h/(n+1) *)
Definition hh (a b:BigZ.t) := iz a/IZR (2^zz b).
Definition shb (b c:BigZ.t) : BigZ.t := BigZ.shiftr c b.
Definition tdv {n} (b:BigZ.t) (x:tm n) := fin (pmap n (shb b) (co x)) (shb b (er x)+1+nbr n (co x))%bigZ.
Section Sem.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation val := (Poly.val X n).
Definition dans (x:R) (T:tm n) := coh T /\ Rabs (x*u1-val (co T))<=iz (er T).
Lemma dans_e x T : dans x T -> 0<=iz (er T). Proof. intros [_ H]. eapply Rle_trans; [apply Rabs_pos|exact H]. Qed.
Lemma dans_b x T : dans x T -> Rabs (val (co T))<=iz (tn T). Proof. intros [[N S] _]. rewrite S,N. now apply val_b. Qed.
Lemma dans_n x T : dans x T -> Rabs (x*u1)<=iz (tn T)+iz (er T).
Proof. intro H. pose proof (dans_b _ _ H) as B. destruct H as [_ H]. replace (x*u1) with ((x*u1-val (co T))+val (co T)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma d_ad x y a b : dans x a -> dans y b -> dans (x+y) (tad a b).
Proof. intros [_ Ha] [_ Hb]. split. apply fin_coh. unfold tad,fin; cbn [co er]. rewrite val_add,zadd. replace ((x+y)*u1-(val (co a)+val (co b))) with ((x*u1-val (co a))+(y*u1-val (co b))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma d_su x y a b : dans x a -> dans y b -> dans (x-y) (tsu a b).
Proof. intros [_ Ha] [_ Hb]. split. apply fin_coh. unfold tsu,fin; cbn [co er]. rewrite val_sub,zadd. replace ((x-y)*u1-(val (co a)-val (co b))) with ((x*u1-val (co a))+-(y*u1-val (co b))) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. Qed.
Lemma d_sc c x a : dans x a -> dans (iz c*x) (tsc c a).
Proof. intros [_ Ha]. split. apply fin_coh. unfold tsc,fin; cbn [co er]. rewrite val_mul,zmul,zabs. replace (iz c*x*u1-iz c*val (co a)) with (iz c*(x*u1-val (co a))) by ring. rewrite Rabs_mult. apply Rmult_le_compat_l; auto using Rabs_pos. Qed.
Lemma d_fa c x a : dans x a -> dans (IZR c*x) (tfa c a). Proof. intro H. unfold tfa. rewrite <- (BigZ.spec_of_Z c) at 1. now apply d_sc. Qed.
Lemma d_finir s (A:pt n) E : Rabs (s*(u1*u1)-val A)<=iz E -> dans s (finir A E).
Proof. intro H. pose proof u1p as U. pose proof iu as I. split. apply fin_coh. unfold finir,fin; cbn [co er]. rewrite !zadd. pose proof (val_f X HX dcl (/u1) n shP A) as K. pose proof (shP E) as KE. apply Rabs_le_between in KE. change (iz 2%bigZ) with 2. change (BigZ.shiftr E P) with (dcl E).
 replace (s*u1-val (pmap n dcl A)) with ((s*(u1*u1)-val A)*/u1+(val A*/u1-val (pmap n dcl A))) by (field; lra). eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult,(Rabs_right (/u1)) by lra. assert (Rabs (s*(u1*u1)-val A)*/u1<=iz E*/u1) by (apply Rmult_le_compat_r; lra). lra. Qed.
Lemma d_dotp D XX : forall Y l l' s (A:pt n) E, Forall2 dans l XX -> Forall2 dans l' Y -> Rabs (s*(u1*u1)-val A)<=iz E -> dans (s+Gen3.sp l l') (dotp D XX Y A E).
Proof. induction XX as [|a XX IH]; intros Y l l' s A E HXX HY H.
 - inversion HXX; subst. cbn [Gen3.sp dotp]. rewrite Rplus_0_r. now apply d_finir.
 - inversion HXX as [|x ? l1 ? Hx Hl]; subst. destruct Y as [|b Y]. + inversion HY; subst. cbn [Gen3.sp dotp]. rewrite Rplus_0_r. now apply d_finir.
   + inversion HY as [|y ? l2 ? Hy Hl']; subst. cbn [Gen3.sp dotp]. rewrite <- Rplus_assoc. pose proof (dans_e _ _ Hx) as ea. pose proof (dans_e _ _ Hy) as eb. pose proof (dans_b _ _ Hx) as ba. pose proof (dans_b _ _ Hy) as bb. destruct Hx as [[Na _] Hx]. destruct Hy as [[Nb _] Hy].
     apply IH; auto. rewrite !zadd,!zmul,!zadd. pose proof (mac_ok X HX n D (co a) (co b) A) as Q. rewrite <- Na,<- Nb in Q.
     set (X0 := val (co a)) in *. set (Y0 := val (co b)) in *. set (ex := x*u1-X0) in *. set (ey := y*u1-Y0) in *. set (M := val (mac n D (co a) (co b) A)) in *.
     replace ((s+x*y)*(u1*u1)-M) with ((s*(u1*u1)-val A)+((X0*Y0+val A-M)+((X0+ex)*ey+Y0*ex))) by (unfold ex,ey; ring).
     eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult. apply Rplus_le_compat; apply Rmult_le_compat; auto using Rabs_pos. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma d_dot D l l' a b : Forall2 dans l a -> Forall2 dans l' b -> dans (Gen3.sp l l') (tdot D a b).
Proof. intros. rewrite <- (Rplus_0_l (Gen3.sp l l')). apply d_dotp; auto. rewrite val_z,Rmult_0_l,Rminus_0_r,Rabs_R0,z0. lra. Qed.
Lemma d_dots ds l l' a b : Forall2 dans l a -> Forall2 dans l' b -> dans (Gen3.sp l l') (tdots ds a b).
Proof. intros. rewrite <- (Rplus_0_l (Gen3.sp l l')). apply d_dotp; auto. rewrite val_z,Rmult_0_l,Rminus_0_r,Rabs_R0,z0. lra. Qed.
Lemma d_nx a b k x T : (0<=zz a)%Z -> (0<=zz b)%Z -> dans x T -> dans (hh a b*x/INR (S k)) (tnx a b k T).
Proof. intros Ha Hb H. pose proof (dans_e _ _ H) as E0. destruct H as [_ H]. set (d := BigZ.shiftl (BigZ.of_Z (Z.of_nat (S k))) b).
 assert (D0: (0<zz d)%Z). { unfold d. rewrite shl,BigZ.spec_of_Z by auto. apply Z.mul_pos_pos. lia. apply p2; auto. } assert (Dv: iz d = INR (S k)*IZR (2^zz b)). { unfold d. rewrite shl,BigZ.spec_of_Z,mult_IZR,<- INR_IZR_INZ by auto. reflexivity. }
 assert (T0: 0<IZR (2^zz b)) by (apply IZR_lt,p2; auto). pose proof (lt_0_INR (S k) ltac:(lia)) as I0. assert (A0: 0<=iz a) by now apply IZR_le.
 set (g := iz a/iz d). assert (G0: 0<=g). { unfold g. apply Rmult_le_pos; auto. apply Rlt_le,Rinv_0_lt_compat. now apply IZR_lt. }
 assert (F: forall c, Rabs (iz c*g-iz (dvn a d c))<=1). { intro c. unfold dvn. rewrite BigZ.spec_div,BigZ.spec_mul. pose proof (div_bas (zz c*zz a) (zz d) D0) as [A B]. rewrite mult_IZR in A,B. unfold g. unfold Rdiv in *. apply Rabs_le. lra. }
 split. apply fin_coh. unfold tnx,fin; cbn [co er]. fold d. pose proof (val_f X HX (dvn a d) g n F (co T)) as K. pose proof (F (er T)) as KE. apply Rabs_le_between in KE. rewrite !zadd. change (iz 1%bigZ) with 1. change (er T*a/d)%bigZ with (dvn a d (er T)).
 replace (hh a b*x/INR (S k)*u1-val (pmap n (dvn a d) (co T))) with ((x*u1-val (co T))*g+(val (co T)*g-val (pmap n (dvn a d) (co T)))) by (unfold hh,g; rewrite Dv; field; split; lra).
 eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult,(Rabs_right g) by lra. assert (Rabs (x*u1-val (co T))*g<=iz (er T)*g) by (apply Rmult_le_compat_r; lra). lra. Qed.
Lemma d_no x a : dans x a -> Rabs x<=vu P (nor a).
Proof. intro H. pose proof (dans_n _ _ H) as K. pose proof u1p as U. unfold vu,nor. rewrite toN_ok. - rewrite zadd. apply Rmult_le_reg_r with u1; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. rewrite Rabs_mult,(Rabs_right u1) in K by lra. exact K.
 - rewrite BigZ.spec_add. apply le_IZR. rewrite plus_IZR. eapply Rle_trans; [apply Rabs_pos|exact K]. Qed.
(* division par une puissance de 2 *)
Lemma d_tdv b x T : (0<=zz b)%Z -> dans x T -> dans (x/IZR (2^zz b)) (tdv b T).
Proof. intros Hb H. pose proof (dans_e _ _ H) as E0. destruct H as [_ H]. set (g := /IZR (2^zz b)). assert (D0: 0<IZR (2^zz b)) by (apply IZR_lt,p2; auto). assert (G0: 0<g) by now apply Rinv_0_lt_compat.
 assert (K: forall c, Rabs (iz c*g-iz (shb b c))<=1). { intro c. unfold shb. rewrite BigZ.spec_shiftr,sr by auto. pose proof (div_bas (zz c) (2^zz b) (p2 _ Hb)) as [A B]. unfold g. unfold Rdiv in *. apply Rabs_le. lra. }
 split. apply fin_coh. unfold tdv,fin; cbn [co er]. rewrite !zadd. change (iz 1%bigZ) with 1. pose proof (val_f X HX (shb b) g n K (co T)) as Q. pose proof (K (er T)) as KE. apply Rabs_le_between in KE.
 replace (x/IZR (2^zz b)*u1-val (pmap n (shb b) (co T))) with ((x*u1-val (co T))*g+(val (co T)*g-val (pmap n (shb b) (co T)))) by (unfold g; field; lra).
 eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult,(Rabs_right g) by lra. assert (Rabs (x*u1-val (co T))*g<=iz (er T)*g) by (apply Rmult_le_compat_r; lra). lra. Qed.
Lemma d_tro D x T : dans x T -> dans x (tro D T).
Proof. intro H. unfold tro. destruct (skipn (S D) (no T)) as [|q l] eqn:E; auto. destruct H as [[N S0] H]. split. apply fin_coh. unfold fin; cbn [co er]. rewrite <- E,N,zadd. pose proof (val_ptr X HX n D (co T)) as Q.
 replace (x*u1-val (ptr n D (co T))) with ((x*u1-val (co T))+(val (co T)-val (ptr n D (co T)))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma d_elar x y T r : dans x T -> Rabs (y-x)*u1<=iz r -> dans y (elar T r).
Proof. intros [C H] K. split. exact C. unfold elar; cbn [co er]. rewrite zadd. pose proof u1p as U. replace (y*u1-val (co T)) with ((x*u1-val (co T))+(y-x)*u1) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult,(Rabs_right u1) by lra. lra. Qed.
Lemma d_fin (L:pt n) : dans (val L/u1) (fin L 0%bigZ).
Proof. split. apply fin_coh. unfold fin; cbn [co er]. rewrite z0. pose proof u1p. replace (val L/u1*u1-val L) with 0 by (field; lra). rewrite Rabs_R0. lra. Qed.
Lemma d_cst c : dans (iz c/u1) (cst c). Proof. pose proof (d_fin (pcst n c)) as H. rewrite val_cst in H. exact H. Qed.
Lemma d_00 : dans 0 t0. Proof. pose proof (d_fin (z_ n)) as H. rewrite val_z in H. unfold Rdiv in H. rewrite Rmult_0_l in H. exact H. Qed.
Lemma d_eq x y T : dans x T -> x = y -> dans y T. Proof. now intros H <-. Qed.
Lemma c0_ok T : coh T -> Rabs (val (co T)-iz (c0 T))<=iz (tn T)-Rabs (iz (c0 T)). Proof. intros [N S]. rewrite S,N. now apply val_c0. Qed.
End Sem.
Definition runp {n:nat} (ds:list nat) (p:list op) (outs:list nat) (N K:nat) (a b:BigZ.t) (X:list (tm n)) :=
 moteur (tm n) BigN.t tad tsu tfa (tdots ds) (tnx a b) nor t0 BigN.add (umu Pn) ufa 0%bigN (unx (BigZ.to_N a) (BigZ.to_N b)) BigN.leb p outs N K X.
Lemma hh0 a b : (0<=zz b)%Z -> (0<=zz a)%Z -> 0<=hh a b.
Proof. intros Hb Ha. unfold hh. apply Rmult_le_pos. now apply IZR_le. apply Rlt_le,Rinv_0_lt_compat,IZR_lt,p2; auto. Qed.
Theorem runp_ok {n:nat} U ds p outs d N K a b (X:list (tm n)) V w (x0:env R) : (forall i, Rabs (U i)<=1) -> okpb d p = true -> length outs = d -> forallb (fun o => Nat.ltb o (length p+d)) outs = true -> (0<=zz a)%Z -> (0<=zz b)%Z -> length X = d ->
 (forall i s, (i<d)%nat -> dans U (x0 i s) (nth i X t0)) -> runp ds p outs N K a b X = Some (V,w) -> let c := coef d p (oo outs) (hh a b) x0 in
 bde d c /\ length V = d /\ length w = d /\ (forall i s, (i<d)%nat -> Forall2 (dans U) (map (c i s) (seq 0 (S N))) (fw (tm n) (nth i V (n0 (tm n)))) /\ rv (tm n) (nth i V (n0 (tm n))) = rev (fw (tm n) (nth i V (n0 (tm n))))) /\
 (forall i s M, (i<d)%nat -> Nf (tl N (c i s)) M<=vu P (nth i w 0%bigN)).
Proof. intros HU Op Lo Oo Ha Hb LX HX E. unfold runp in E. apply okpb_ok in Op. assert (Oo': forall i, (i<d)%nat -> (nth i outs 0%nat<length p+d)%nat). { intros i Hi. rewrite forallb_forall in Oo. apply Nat.ltb_lt,Oo,nth_In. lia. }
 pose proof (moteur_ok (tm n) BigN.t tad tsu tfa (tdots ds) (tnx a b) nor t0 BigN.add (umu Pn) ufa 0%bigN (unx (BigZ.to_N a) (BigZ.to_N b)) BigN.leb (dans U) (vu P) (hh a b)
  (hh0 a b Hb Ha) (d_ad U) (d_su U) (d_fa U) (d_dots U HU ds) (fun k x c => d_nx U HU a b k x c Ha Hb) (d_no U HU) (v_0 P) (v_ad P) (v_pos P HP) (v_mu P Pn HP HN) (v_fa P) (v_nx P HP a b (BigZ.to_N a) (BigZ.to_N b) Hb (toN_ok a Ha) (toN_ok b Hb)) (v_le P HP)
  N p outs d x0 Op Lo Oo' K X V w LX HX E) as [M1 [M2 [M3 [M4 M5]]]].
 cbv zeta. split; [exact M5|]. split; [exact M2|]. split; [exact M3|]. split; [exact M1|exact M4]. Qed.
