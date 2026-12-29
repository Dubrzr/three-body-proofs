(* Les cases de triangles de depart, pour une conclusion P quelconque ; puis les trois sortes de cases, et leur recollement. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Arith. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Red Zeros Compte Pasok Coupe Depart Arbre Bloc4 Bloc7 Evt Trans Exist Tub Tubok Feuok Case Pave Regles Blocg Concl6. Require Ham. Import ListNotations. Open Scope R_scope.
Section Gen.
Variable P : vec -> (nat->nat) -> Prop.
Hypothesis P_eq : forall x y N, eq9 x y -> P x N -> P y N.
Hypothesis P_Sl : forall l x N, 0<l -> P (Sl l x) N -> P x N.
Hypothesis P_flot : forall x f A B t N N1, depuis x f A B -> 0<=t<B -> cnt f t N N1 -> P (f t) N1 -> P x N.
Hypothesis P_ext : forall x N M, (forall q, (q<3)%nat -> N q = M q) -> P x N -> P x M.
Definition feu (g:etat 2->bool) := forall V T, 0<V -> 0<T -> forall X s y, (forall i, Rabs (X i)<=1) -> formeE s -> point X s y -> vtok V T X s -> Cond V T y -> g s = true -> P (Red V T y) (tot (ns s) y).
Section VT.
Variables V T : R. Hypotheses (V0:0<V)(T0:0<T).
Lemma red_flotg f B t x N N' : 0<=t<B -> solB f (-B) B -> (forall i, (i<9)%nat -> f 0 i = x i) -> Cond V T x -> (forall q, (q<3)%nat -> exists k, zer (fun t => f t (2*q)%nat) 0 t k /\ N' q = (N q+k)%nat) -> P (Red V T (f t)) N' -> P (Red V T x) N.
Proof. intros Ht S E C Z H. pose proof (dep_h V T V0 T0 f B t x Ht S E C) as D. destruct (f67t V T f B t x Ht S E C t ltac:(lra)) as [H6 [H7 _]]. destruct C as [C6 [C7 _]]. assert (Vt: 0<=V*t<V*B) by nra.
 pose proof (ph_cnt (kR V T) (fun i => i) V (fun q => q) V0 (kRq V T V0 T0) f t N N' Z) as Z'. apply (P_eq _ _ _ (ph_R V T V0 T0 x C6 C7)). apply (P_flot _ _ _ _ (V*t) N N' D Vt Z'). cbv beta. replace (V*t/V) with t by (field; lra). apply (P_eq (Red V T (f t))); auto. apply eq9_sym. now apply ph_R. Qed.
Theorem case_gen fi bl : feu fi -> feu bl -> forall a s X x, (forall i, Rabs (X i)<=1) -> formeE s -> vtok V T X s -> point X s x -> Cond V T x -> verif fi bl a s = true -> P (Red V T x) (tot (ns s) x).
Proof. intros Hf Hb a s X x HX F Hvt Px Cx E. pose proof (verif_ok (n:=2) V T (fun x N => Cond V T x -> P (Red V T x) N) (Cond V T) fi bl) as VO. apply (VO) with (a := a) (X := X); auto.
 - intros f B t y N N' Ht S E0 Z H Cy. apply (red_flotg f B t y N N' Ht S E0 Cy Z). apply H. exact (Cond_t V T V0 T0 f B t y Ht S E0 Cy).
 - intros l y N L H Cy. apply (P_Sl l); auto. apply (P_eq _ _ _ (Red_Sl V T V0 l y ltac:(lra))). apply H. now apply Cond_Sl.
 - intros f B t y Ht S E0 Cy. exact (Cond_t V T V0 T0 f B t y Ht S E0 Cy).
 - intros l y L Cy. now apply Cond_Sl.
 - intros X' s' y HX' F' P' V' Cy A _. exact (Hf V T V0 T0 X' s' y HX' F' P' V' Cy A).
 - intros X' s' y HX' F' P' V' Cy A _. exact (Hb V T V0 T0 X' s' y HX' F' P' V' Cy A). Qed.
End VT.
Definition cellg (fi bl:etat 2->bool) (v0 a w0 b:BigZ.t) (ar:arbre 2) : bool := match depart v0 a w0 b with Some s => verif fi bl ar s | None => false end.
Lemma cellg_s fi bl V T s X ar : feu fi -> feu bl -> (forall i, Rabs (X i)<=1) -> 0<V -> 0<T -> formeE s -> point X s (x0 V T) -> dans X V (nth 0 (vt s) Poly.t0) -> dans X T (nth 1 (vt s) Poly.t0) -> length (vt s) = 2%nat -> ns s = [(0%nat,true);(0%nat,true);(0%nat,true)] -> verif fi bl ar s = true -> P (Red V T (x0 V T)) (fun _ => 0%nat).
Proof. intros Hf Hb HX V0 T0 F Px HV HTt Lv Ns E. assert (Hvt: vtok V T X s) by (split; [exact Lv|split; assumption]). pose proof (case_gen V T V0 T0 fi bl Hf Hb ar s X (x0 V T) HX F Hvt Px (Cond_x0 V T V0) E) as H.
 refine (P_ext _ _ _ _ H). intros q Hq. rewrite Ns. unfold tot,nq. cas q 3%nat; try lia; cbn [nth fst snd Nat.mul Nat.add x0]; unfold ind; (destruct Rle_dec; [exfalso; lra|reflexivity]). Qed.
Local Opaque depart verif.
Theorem cellg_ok fi bl v0 a w0 b ar X : feu fi -> feu bl -> (forall i, Rabs (X i)<=1) -> cellg fi bl v0 a w0 b ar = true -> let V := (iz v0+iz a*X 0%nat)/u1 in let T := (iz w0+iz b*X 1%nat)/u1 in 0<V -> 0<T -> P (Red V T (x0 V T)) (fun _ => 0%nat).
Proof. intros Hf Hb HX E V T V0 T0. unfold cellg in E. destruct (depart v0 a w0 b) as [s|] eqn:Es; [|discriminate]. destruct (depart_ok X HX v0 a w0 b s Es) as [F [Px [HV [HTt [Lv Ns]]]]]. exact (cellg_s fi bl V T s X ar Hf Hb HX V0 T0 F Px HV HTt Lv Ns E). Qed.
End Gen.
(* cases dyadiques *)
Definition Bx (Q:R->R->Prop) (i a j b:Z) : Prop := forall V T, 0<V -> 0<T -> d2 i a<=1-V<=d2 (i+1) a -> d2 j b<=T<=d2 (j+1) b -> Q V T.
Definition cvg (fi bl:etat 2->bool) (i a j b:Z) (ar:arbre 2) : bool := cellg fi bl (Un-BigZ.of_Z (2*i+1)*p55 a)%bigZ (p55 a) (BigZ.of_Z (2*j+1)*p55 b)%bigZ (p55 b) ar.
Lemma cvg_eq fi bl i a j b ar : cvg fi bl i a j b ar = cellg fi bl (Un-BigZ.of_Z (2*i+1)*p55 a)%bigZ (p55 a) (BigZ.of_Z (2*j+1)*p55 b)%bigZ (p55 b) ar.
Proof. unfold cvg. exact eq_refl. Qed.
Lemma bx_a Q i a j b : (Z.leb 0 a = true) -> Bx Q (2*i) (a+1) j b -> Bx Q (2*i+1) (a+1) j b -> Bx Q i a j b.
Proof. intros Ha H K V T V0 T0 [H1 H2] H3. apply Z.leb_le in Ha. destruct (Rle_dec (1-V) (d2 (2*i+1) (a+1))) as [L|L]; [apply H|apply K]; auto. rewrite d2_d by auto. split; auto. replace (2*i+1+1)%Z with (2*(i+1))%Z by ring. rewrite d2_d by auto. split; lra. Qed.
Lemma bx_b Q i a j b : (Z.leb 0 b = true) -> Bx Q i a (2*j) (b+1) -> Bx Q i a (2*j+1) (b+1) -> Bx Q i a j b.
Proof. intros Hb H K V T V0 T0 H3 [H1 H2]. apply Z.leb_le in Hb. destruct (Rle_dec T (d2 (2*j+1) (b+1))) as [L|L]; [apply H|apply K]; auto. rewrite d2_d by auto. split; auto. replace (2*j+1+1)%Z with (2*(j+1))%Z by ring. rewrite d2_d by auto. split; lra. Qed.
Lemma bx_ok P (P_eq:forall x y N, eq9 x y -> P x N -> P y N) (P_Sl:forall l x N, 0<l -> P (Sl l x) N -> P x N) (P_flot:forall x f A B t N N1, depuis x f A B -> 0<=t<B -> cnt f t N N1 -> P (f t) N1 -> P x N) (P_ext:forall x N M, (forall q, (q<3)%nat -> N q = M q) -> P x N -> P x M) fi bl (Hf:feu P fi) (Hb:feu P bl) i a j b ar : (Z.leb 0 a && Z.leb a 55 && Z.leb 0 b && Z.leb b 55) = true -> cvg fi bl i a j b ar = true -> Bx (fun V T => P (Red V T (x0 V T)) (fun _ => 0%nat)) i a j b.
Proof. intros H E V T V0 T0 [H1 H2] [H3 H4]. rewrite !andb_true_iff,!Z.leb_le in H. destruct H as [[[a0 a1] b0] b1]. pose proof (p2p a a0) as Pa. pose proof (p2p b b0) as Pb. pose proof u1p as U. unfold d2 in *.
 set (A := IZR (2^a)) in *. set (B := IZR (2^b)) in *. set (xa := 2*A*(V-1)+(2*IZR i+1)). set (x1 := 2*B*T-(2*IZR j+1)). set (X := fun n:nat => match n with O => xa | S O => x1 | _ => 0 end).
 assert (Ka: forall c, IZR c/A*A = IZR c) by (intro c; field; lra). assert (Kb: forall c, IZR c/B*B = IZR c) by (intro c; field; lra).
 assert (Q1: IZR i<=(1-V)*A) by (rewrite <- (Ka i); apply Rmult_le_compat_r; lra). assert (Q2: (1-V)*A<=IZR i+1) by (rewrite <- plus_IZR,<- (Ka (i+1)%Z); apply Rmult_le_compat_r; lra). assert (Q3: IZR j<=T*B) by (rewrite <- (Kb j); apply Rmult_le_compat_r; lra). assert (Q4: T*B<=IZR j+1) by (rewrite <- plus_IZR,<- (Kb (j+1)%Z); apply Rmult_le_compat_r; lra).
 assert (HX: forall n, Rabs (X n)<=1). { intros [|[|n]]; cbn [X]; [unfold xa|unfold x1|rewrite Rabs_R0; lra]; apply Rabs_le; lra. }
 rewrite cvg_eq in E. pose proof (cellg_ok P P_eq P_Sl P_flot P_ext fi bl (Un-BigZ.of_Z (2*i+1)*p55 a)%bigZ (p55 a) (BigZ.of_Z (2*j+1)*p55 b)%bigZ (p55 b) ar X Hf Hb HX E) as K. cbv zeta in K. replace ((iz (Un-BigZ.of_Z (2*i+1)*p55 a)%bigZ+iz (p55 a)*X 0%nat)/u1) with V in K. replace ((iz (BigZ.of_Z (2*j+1)*p55 b)%bigZ+iz (p55 b)*X 1%nat)/u1) with T in K. now apply K.
 - rewrite zmul,p55_ok,BigZ.spec_of_Z,plus_IZR,mult_IZR by lia. cbn [X]. unfold x1. fold B. field. lra.
 - rewrite zsub,zmul,p55_ok,Un_ok,BigZ.spec_of_Z,plus_IZR,mult_IZR by lia. cbn [X]. unfold xa. fold A. field. lra. Qed.
