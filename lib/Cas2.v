(* Meme verificateur, pour une regle de decision quelconque et sans la zone du choc triple : sert au depart temoin. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Red Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe Depart Arbre Bloc1 Bloc4 Bloc7 Evt Trans Exist Tub Tubok Case. Require Ham. Import ListNotations. Open Scope R_scope.
Definition rien (s:etat 2) := false.
Section D.
Variable dec : nat->nat->nat->bool.
Section VT.
Variables V T : R. Hypotheses (V0:0<V)(T0:0<T).
Definition CC2 (x:vec) (N:nat->nat) := Cond V T x -> Ev dec (Red V T x) N.
Lemma red_flot2 f B t x : 0<=t<B -> solB f (-B) B -> (forall i, (i<9)%nat -> f 0 i = x i) -> Cond V T x -> forall N N', (forall q, (q<3)%nat -> exists k, zer (fun t => f t (2*q)%nat) 0 t k /\ N' q = (N q+k)%nat) -> Ev dec (Red V T (f t)) N' -> Ev dec (Red V T x) N.
Proof. intros Ht S E C N N' Z H. pose proof C as [C6 [C7 _]]. destruct (f67t V T f B t x Ht S E C t ltac:(lra)) as [H6 [H7 _]]. pose proof (dep_h V T V0 T0 f B t x Ht S E C) as D. assert (Vt: 0<=V*t<V*B) by nra. set (h := fun u => ph (kR V T) (fun i => i) (f (u/V))) in *.
 assert (Et: eq9 (Red V T (f t)) (h (V*t))). { unfold h. replace (V*t/V) with t by (field; lra). apply eq9_sym. now apply (ph_R V T V0 T0). } pose proof (ph_cnt (kR V T) (fun i => i) V (fun q => q) V0 (kRq V T V0 T0) f t N N' Z) as Z'.
 apply (Ev_eq _ _ _ _ (ph_R V T V0 T0 x C6 C7)). apply (Ev_flot dec _ h _ _ (V*t) N N' D Vt Z'). now apply (Ev_eq _ _ _ _ Et). Qed.
Theorem case2 a s X x : (forall i, Rabs (X i)<=1) -> formeE s -> vtok V T X s -> point X s x -> Cond V T x -> verif (acquis dec) rien a s = true -> Ev dec (Red V T x) (tot (ns s) x).
Proof. intros HX F Hvt Px Cx E. pose proof (verif_ok (n:=2) V T CC2 (Cond V T) (acquis dec) rien) as VO. apply VO with (a := a) (X := X); auto.
 - intros f B t y N N' Ht S E0 Z H Cy. apply (red_flot2 f B t y Ht S E0 Cy N N' Z). apply H. now apply (Cond_t V T V0 T0 f B t y Ht S E0 Cy).
 - intros l y N L H Cy. apply (Ev_Sl dec l); auto. apply (Ev_eq _ _ _ _ (Red_Sl V T V0 l y ltac:(lra))). apply H. now apply (Cond_Sl V T V0).
 - intros f B t y Ht S E0 Cy. now apply (Cond_t V T V0 T0 f B t y Ht S E0 Cy).
 - intros l y L Cy. now apply (Cond_Sl V T V0).
 - intros X' s' y HX' F' P' V' Cy A _. apply Ev_0. apply local. exact (acquis_ok X' HX' dec s' y F' P' A).
 - intros X' s' y HX' F' P' V' Cy A _. discriminate. Qed.
End VT.
Definition cel2 (v0 a w0 b:BigZ.t) (ar:arbre 2) : bool := match depart v0 a w0 b with Some s => verif (acquis dec) rien ar s | None => false end.
Lemma cel2_s V T s X ar : (forall i, Rabs (X i)<=1) -> 0<V -> 0<T -> formeE s -> point X s (x0 V T) -> dans X V (nth 0 (vt s) Poly.t0) -> dans X T (nth 1 (vt s) Poly.t0) -> length (vt s) = 2%nat -> ns s = [(0%nat,true);(0%nat,true);(0%nat,true)] -> verif (acquis dec) rien ar s = true -> Ev dec (Red V T (x0 V T)) nn0.
Proof. intros HX V0 T0 F Px HV HTt Lv Ns E. assert (Hvt: vtok V T X s) by (split; [exact Lv|split; assumption]).
 pose proof (case2 V T V0 T0 ar s X (x0 V T) HX F Hvt Px (Cond_x0 V T V0) E) as H.
 assert (N0: forall q, (q<3)%nat -> tot (ns s) (x0 V T) q = nn0 q). { intros q Hq. rewrite Ns. unfold tot,nq,nn0. cas q 3%nat; try lia; cbn [nth fst snd Nat.mul Nat.add x0]; unfold ind; (destruct Rle_dec; [exfalso; lra|reflexivity]). }
 clear E. set (N := tot (ns s) (x0 V T)) in *. clearbody N. exact (Ev_N dec _ N nn0 N0 H). Qed.
End D.
Local Opaque depart verif acquis.
Theorem cel2_ok dec v0 a w0 b ar X : (forall i, Rabs (X i)<=1) -> cel2 dec v0 a w0 b ar = true -> let V := (iz v0+iz a*X 0%nat)/u1 in let T := (iz w0+iz b*X 1%nat)/u1 in 0<V -> 0<T -> Ev dec (Red V T (x0 V T)) nn0.
Proof. intros HX E V T V0 T0. unfold cel2 in E. destruct (depart v0 a w0 b) as [s|] eqn:Es; [|discriminate]. destruct (depart_ok X HX v0 a w0 b s Es) as [F [Px [HV [HTt [Lv Ns]]]]]. exact (cel2_s dec V T s X ar HX V0 T0 F Px HV HTt Lv Ns E). Qed.
