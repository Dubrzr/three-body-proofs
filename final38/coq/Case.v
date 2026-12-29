(* Une case de triangles de depart : si le certificat est accepte, la conclusion vaut pour tous les departs de la case. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Red Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe Depart Arbre Loc Locok1 Locok2 Locok3 Bloc1 Bloc2 Bloc3 Bloc4 Bloc5 Bloc6 Bloc7 Evt Trans Exist Tub Tubok Feu Feuok. Require Ham. Import ListNotations. Open Scope R_scope.
Definition TUBE := forall N1, InN N1 -> forall j, (j<3)%nat -> Rabs (yy N1 j) = s16 nRho -> Ev decT N1 (fun _ => 0%nat).
Definition nn0 : nat->nat := fun _ => 0%nat.
Lemma InB_nz y q : InB y -> (q<3)%nat -> 0<y (2*q)%nat.
Proof. intros [M [I _]] Hq. destruct (aa_b _ q I Hq) as [L _]. unfold Nm in L. replace (y (2*q)%nat) with (mu_ y*(Sl (/mu_ y) y (2*q)%nat)). nra. cas q 3%nat; try lia; cbn [Nat.mul Nat.add Sl]; field; lra. Qed.
Lemma bloc_cnt f s N : 0<=s -> (forall u, 0<=u<=s -> InB (f u)) -> cnt f s N N.
Proof. intros Hs H q Hq. exists 0%nat. split. 2:lia. apply zer_0. intros t Ht. pose proof (InB_nz (f t) q (H t ltac:(lra)) Hq). lra. Qed.
Lemma bloc_concl y N : TUBE -> InB y -> (N 0%nat+N 1%nat+N 2%nat<=4)%nat -> (forall dec, (forall M:nat->nat, decT (M 0%nat) (M 1%nat) (M 2%nat) = true -> dec (N 0+M 0)%nat (N 1+M 1)%nat (N 2+M 2)%nat = true) -> Ev dec y N) \/ Inf_ y N.
Proof. intros HT I HN. destruct (bloc_fin y I) as [[f [A [B [s [j [D [Hs [HI [Hj Ej]]]]]]]]]|R].
 - left. intros dec Hd. pose proof (HI s ltac:(lra)) as Is. destruct Is as [M [In _]]. pose proof (HT _ In j Hj Ej) as E1. unfold Nm in E1. apply Ev_Sl in E1; [|now apply Rinv_0_lt_compat].
   assert (E2: Ev decT y (fun _ => 0%nat)). { apply (Ev_flot decT y f A B s (fun _ => 0%nat) (fun _ => 0%nat)); auto. apply bloc_cnt; auto. lra. }
   destruct E2 as [g [A' [B' [T [N' [D' [HT' [C R]]]]]]]]. exists g,A',B',T,(fun q => (N q+N' q)%nat). split; auto. split; auto. split. intros q Hq. destruct (C q Hq) as [k [Z K]]. exists k. split; [exact Z|cbv beta in K; lia]. now apply Hd.
 - right. intros T HT'. destruct (R T HT') as [f [A [B [D [HB HI]]]]]. exists f,A,B,N. split; auto. split; auto. split. apply bloc_cnt; auto. lra. exact HN. Qed.
(* passage des variables reduites aux variables symetriques *)
Section VT.
Variables V T : R. Hypotheses (V0:0<V)(T0:0<T).
Definition kR (i:nat) : R := match i with 0 => 1%R | 1 => V | 2 => V | 3 => 1%R | 4 => (V*T)%R | 5 => T | 6 => (/(V*V))%R | 7 => (/(T*T))%R | _ => (/V^2)%R end%nat.
Lemma ph_R y : y 6%nat = V*V -> y 7%nat = T*T -> eq9 (ph kR (fun i => i) y) (Red V T y).
Proof. intros E6 E7 i Hi. unfold ph. cas i 9%nat; try lia; cbn [kR Red]; rewrite ?E6,?E7; try ring; try (field; lra). Qed.
Lemma F_R y : y 6%nat = V*V -> y 7%nat = T*T -> forall i, (i<9)%nat -> F (ph kR (fun i => i) y) i = kR i*F y i/V.
Proof. intros E6 E7 i Hi. rewrite (F_ext _ (Red V T y)) by (intros; now apply ph_R). rewrite F_Red; auto; try lra. cas i 9%nat; try lia; cbn [kR mo]; try (field; lra); rewrite F_par by lia; field; lra. Qed.
Lemma kRq q : (q<3)%nat -> kR (2*q)%nat<>0 /\ (2*q = 2*q)%nat /\ (q<3)%nat.
Proof. intro Hq. split; auto. cas q 3%nat; try lia; cbn [Nat.mul Nat.add kR]; nra. Qed.
Definition Cond (x:vec) := x 6%nat = V*V /\ x 7%nat = T*T /\ 0<=x 8%nat /\ Kx (Red V T x) = 0.
Definition CC (x:vec) (N:nat->nat) := Cond x -> Ev decide3 (Red V T x) N \/ Inf_ (Red V T x) N.
Section Fl.
Variables (f:R->vec)(B t:R)(x:vec). Hypotheses (Ht:0<=t<B)(S:solB f (-B) B)(E:forall i, (i<9)%nat -> f 0 i = x i)(C:Cond x).
Notation h := (fun u => ph kR (fun i => i) (f (u/V))).
Lemma dep_h : depuis (ph kR (fun i => i) x) h (V*(-B)) (V*B).
Proof. destruct C as [C6 [C7 _]]. apply (ph_dep kR (fun i => i) V (V*V) (T*T)); auto. exact F_R. split; [lra|split; [lra|split; auto]]. Qed.
Lemma f67t u : -B<u<B -> f u 6%nat = V*V /\ f u 7%nat = T*T /\ f u 8%nat = x 8%nat.
Proof. intro Hu. destruct C as [C6 [C7 _]]. rewrite !(par_cst f (-B) B S u 0) by (lra||lia). rewrite !E by lia. auto. Qed.
Lemma Cond_t : Cond (f t).
Proof. destruct (f67t t ltac:(lra)) as [H6 [H7 H8]]. destruct C as [C6 [C7 [C8 CK]]]. split; auto. split; auto. split. now rewrite H8. destruct dep_h as [Ha [Hb [Sh Eh]]]. assert (Vt: V*(-B)<V*t<V*B) by nra. assert (V1: V*(-B)<0<V*B) by nra.
 assert (Et: eq9 (h (V*t)) (Red V T (f t))). { replace (V*t/V) with t by (field; lra). now apply ph_R. } assert (E0: eq9 (h 0) (Red V T x)). { intros i Hi. rewrite Eh by auto. now apply ph_R. }
 rewrite <- (Kx_ext _ _ Et). assert (H60: h 0 6%nat = 1) by (rewrite E0 by lia; reflexivity). assert (H70: h 0 7%nat = 1) by (rewrite E0 by lia; reflexivity). rewrite (K_cst h _ _ Sh 0 V1 H60 H70 _ Vt). rewrite (Kx_ext _ _ E0). exact CK. Qed.
Lemma red_flot N N' : (forall q, (q<3)%nat -> exists k, zer (fun t => f t (2*q)%nat) 0 t k /\ N' q = (N q+k)%nat) -> Ev decide3 (Red V T (f t)) N' \/ Inf_ (Red V T (f t)) N' -> Ev decide3 (Red V T x) N \/ Inf_ (Red V T x) N.
Proof. intros Z H. destruct C as [C6 [C7 _]]. destruct (f67t t ltac:(lra)) as [H6 [H7 _]]. pose proof dep_h as D. assert (Vt: 0<=V*t<V*B) by nra.
 assert (Et: eq9 (Red V T (f t)) (h (V*t))). { replace (V*t/V) with t by (field; lra). apply eq9_sym. now apply ph_R. } pose proof (ph_cnt kR (fun i => i) V (fun q => q) V0 kRq f t N N' Z) as Z'.
 destruct H as [H|H]; [left|right].
 - apply (Ev_eq _ _ _ _ (ph_R x C6 C7)). apply (Ev_flot decide3 _ h _ _ (V*t) N N' D Vt Z'). now apply (Ev_eq _ _ _ _ Et).
 - apply (Inf_eq _ _ _ (ph_R x C6 C7)). apply (Inf_flot _ h _ _ (V*t) N N' D Vt Z'). now apply (Inf_eq _ _ _ Et). Qed.
End Fl.
Lemma Red_Sl l x : l<>0 -> eq9 (Red V T (Sl l x)) (Sl l (Red V T x)).
Proof. intros L i Hi. cas i 9%nat; try lia; cbn [Red Sl]; try reflexivity; try ring. field. split; lra. Qed.
Lemma Cond_Sl l x : 0<l -> Cond x -> Cond (Sl l x).
Proof. intros L [C6 [C7 [C8 CK]]]. split; [exact C6|split; [exact C7|split]]. cbn [Sl]. unfold Rdiv. apply Rmult_le_pos; auto. apply Rlt_le,Rinv_0_lt_compat. now apply pow_lt. rewrite (Kx_ext _ _ (Red_Sl l x ltac:(lra))). rewrite Kx_Sl by lra. rewrite CK. ring. Qed.
Hypothesis HT : TUBE.
Theorem case_arbre a s X x : (forall i, Rabs (X i)<=1) -> formeE s -> vtok V T X s -> point X s x -> Cond x -> verif (acquis decide3) bloct a s = true -> Ev decide3 (Red V T x) (tot (ns s) x) \/ Inf_ (Red V T x) (tot (ns s) x).
Proof. intros HX F Hvt Px Cx E. pose proof (verif_ok (n:=2) V T CC Cond (acquis decide3) bloct) as VO. apply (VO) with (a := a) (X := X); auto.
 - intros f B t y N N' Ht S E0 Z H Cy. apply (red_flot f B t y Ht S E0 Cy N N' Z). apply H. now apply (Cond_t f B t y Ht S E0 Cy).
 - intros l y N L H Cy. destruct (H (Cond_Sl l y L Cy)) as [H1|H1]; [left|right]. apply (Ev_Sl decide3 l); auto. now apply (Ev_eq _ _ _ _ (Red_Sl l y ltac:(lra))). apply (Inf_Sl l); auto. now apply (Inf_eq _ _ _ (Red_Sl l y ltac:(lra))).
 - intros f B t y Ht S E0 Cy. now apply (Cond_t f B t y Ht S E0 Cy).
 - intros l y L Cy. now apply Cond_Sl.
 - intros X' s' y HX' F' P' V' Cy A _. left. apply Ev_0. apply local. exact (acquis_ok X' HX' decide3 s' y F' P' A).
 - intros X' s' y HX' F' P' V' Cy A _. destruct Cy as [C6 [C7 [C8 CK]]]. destruct (bloct_ok X' HX' s' y V T F' P' V' V0 T0 C6 C7 C8 CK A) as [c [t [Hc [N0 [N1 [N2 IB]]]]]]. set (N := tot (ns s') y) in *.
   assert (R6: Red V T y 6%nat = 1) by reflexivity. assert (R7: Red V T y 7%nat = 1) by reflexivity.
   destruct (bloc_concl _ N HT IB ltac:(lia)) as [H|H]; [left|right].
   + assert (H1: Ev decide3 (fl t (Red V T y)) N). { apply H. intros M HM. rewrite N0,N1,N2. unfold decT in HM. apply andb_prop in HM. destruct HM as [HM M3]. apply andb_prop in HM. destruct HM as [M1 M2]. apply Nat.eqb_eq in M1,M2. apply Nat.leb_le in M3. rewrite M1,M2. cbn [Nat.add]. unfold decide3. cbn [Nat.eqb andb]. destruct (Nat.leb_spec (c+M 2%nat) 3); [reflexivity|lia]. }
     destruct t; cbn [fl] in H1; auto. now apply (Ev_Fl decide3).
   + destruct t; cbn [fl] in H; auto. now apply Inf_Fl. Qed.
Lemma Cond_x0 : Cond (x0 V T).
Proof. split; [reflexivity|split; [reflexivity|]]. assert (P1: 0<1+T*T) by nra. assert (P2: 0<1+V*V*(T*T)) by nra. assert (P3: 0<1+V*V) by nra. split.
 - cbn [x0]. unfold PiR. pose proof (Rinv_0_lt_compat _ P1). pose proof (Rinv_0_lt_compat _ P2). pose proof (Rinv_0_lt_compat _ P3). assert (0<=V*V) by nra. nra.
 - unfold Kx. cbn [Red x0]. unfold PiR. Ham.hd. field. repeat split; try lra; nra. Qed.
End VT.
Definition Conc (V T:R) := Ev decide3 (Red V T (x0 V T)) nn0 \/ Inf_ (Red V T (x0 V T)) nn0.
Definition cellv (v0 a w0 b:BigZ.t) (ar:arbre 2) : bool := match depart v0 a w0 b with Some s => verif (acquis decide3) bloct ar s | None => false end.
Lemma cell_s V T s X ar : TUBE -> (forall i, Rabs (X i)<=1) -> 0<V -> 0<T -> formeE s -> point X s (x0 V T) -> dans X V (nth 0 (vt s) Poly.t0) -> dans X T (nth 1 (vt s) Poly.t0) -> length (vt s) = 2%nat -> ns s = [(0%nat,true);(0%nat,true);(0%nat,true)] -> verif (acquis decide3) bloct ar s = true -> Conc V T.
Proof. intros HT HX V0 T0 F Px HV HTt Lv Ns E. assert (Hvt: vtok V T X s) by (split; [exact Lv|split; assumption]).
 pose proof (case_arbre V T V0 T0 HT ar s X (x0 V T) HX F Hvt Px (Cond_x0 V T V0) E) as H.
 assert (N0: forall q, (q<3)%nat -> tot (ns s) (x0 V T) q = nn0 q). { intros q Hq. rewrite Ns. unfold tot,nq,nn0. cas q 3%nat; try lia; cbn [nth fst snd Nat.mul Nat.add x0]; unfold ind; (destruct Rle_dec; [exfalso; lra|reflexivity]). }
 clear E. set (N := tot (ns s) (x0 V T)) in *. clearbody N. destruct H as [H|H]; [left|right]. exact (Ev_N decide3 _ N nn0 N0 H). intros U HU. destruct (H U HU) as [f [A [B [N' [D [HB [C R]]]]]]]. exists f,A,B,N'. split; [exact D|split; [exact HB|split; [exact (cnt_extN f U N nn0 N' N0 C)|exact R]]]. Qed.
Local Opaque depart verif bloct acquis.
Theorem cell_ok v0 a w0 b ar X : TUBE -> (forall i, Rabs (X i)<=1) -> cellv v0 a w0 b ar = true -> let V := (iz v0+iz a*X 0%nat)/u1 in let T := (iz w0+iz b*X 1%nat)/u1 in 0<V -> 0<T -> Conc V T.
Proof. intros HT HX E V T V0 T0. unfold cellv in E. destruct (depart v0 a w0 b) as [s|] eqn:Es; [|discriminate]. destruct (depart_ok X HX v0 a w0 b s Es) as [F [Px [HV [HTt [Lv Ns]]]]]. exact (cell_s V T s X ar HT HX V0 T0 F Px HV HTt Lv Ns E). Qed.
