(* L'etat de depart (trois astres laches de l'arret) et la conclusion d'une branche. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe. Import ListNotations. Open Scope R_scope.
Definition PiR (V T:R) := /(1+T*T)+(V*V*/(1+V*V*(T*T))+V*V*/(1+V*V)).
Definition x0 (V T:R) : vec := fun i => match i with 0 | 2 | 4 => 1%R | 1 | 3 | 5 => 0%R | 6 => (V*V)%R | 7 => (T*T)%R | 8 => PiR V T | _ => 0%R end%nat.
Lemma some_inj {A} (a b:A) : Some a = Some b -> a = b. Proof. congruence. Qed.
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X). Notation val := (Poly.val X n).
Let d_ad := Poly2.d_ad X (n:=n). Let d_su := Poly2.d_su X (n:=n). Let d_sc := Poly2.d_sc X (n:=n). Let d_dot := Poly2.d_dot X HX (n:=n). Let d_tro := Poly2.d_tro X HX (n:=n). Let d_elar := Poly2.d_elar X (n:=n). Let d_cst := Poly2.d_cst X (n:=n). Let d_00 := Poly2.d_00 X (n:=n). Let d_fin := Poly2.d_fin X (n:=n). Let d_tdv := Poly2.d_tdv X HX (n:=n). Let d_eq := Poly2.d_eq X (n:=n). Let dans_n := Poly2.dans_n X HX (n:=n). Let dans_e := Poly2.dans_e X (n:=n).
Lemma d_1 x y D a b : dans x a -> dans y b -> dans (x*y) (tdot D [a] [b]).
Proof. intros H K. replace (x*y) with (Gen3.sp [x] [y]) by (cbn; ring). apply d_dot; auto. Qed.
Lemma d_un : dans 1 (cst Un). Proof. eapply d_eq; [apply d_cst|]. rewrite Un_ok. field. pose proof u1p. lra. Qed.
Lemma d_ll i c a : (i<n)%nat -> dans ((iz c+iz a*X i)/u1) (ll i c a).
Proof. intro H. unfold ll. eapply d_eq; [apply d_fin|]. rewrite val_add,val_cst,val_var by auto. reflexivity. Qed.
Lemma d_exact T : coh T -> er T = 0%bigZ -> dans (val (co T)/u1) T.
Proof. intros C E. split; auto. rewrite E,z0. pose proof u1p. replace (val (co T)/u1*u1-val (co T)) with 0 by (field; lra). rewrite Rabs_R0. lra. Qed.
Lemma newt_ok (a:tm n) : forall k (b:tm n), coh b -> er b = 0%bigZ -> coh (newt k a b) /\ er (newt k a b) = 0%bigZ.
Proof. induction k as [|k IH]; intros b C E; cbn [newt]; auto. apply IH; [apply fin_coh|reflexivity]. Qed.
Lemma invt_ok x a Y : dans x a -> invt a = Some Y -> x<>0 /\ dans (/x) Y.
Proof. intros Ha E. unfold invt in E. cbv zeta in E. set (Y0 := newt 4 a (cst (BigZ.shiftl Un P/c0 a))) in *. destruct (newt_ok a 4 (cst (BigZ.shiftl Un P/c0 a)) (fin_coh _ _) eq_refl) as [C0 E0]. fold Y0 in C0,E0. clearbody Y0.
 pose proof (d_exact Y0 C0 E0) as HY. set (y := val (co Y0)/u1) in *. set (r := ma (tsu (cst Un) (tdot 10 [a] [Y0]))) in *. destruct (BigZ.leb (2*r) Un) eqn:R1; [|discriminate]. apply some_inj in E. subst Y. apply zle in R1. rewrite zmul,Un_ok in R1. change (iz 2%bigZ) with 2 in R1. pose proof u1p as U.
 pose proof (ma_ok X HX _ _ (d_su _ _ _ _ d_un (d_1 _ _ 10 _ _ Ha HY))) as K. fold r in K. assert (K2: Rabs (1-x*y)<=1/2). { apply Rmult_le_reg_r with u1; auto. lra. } apply Rabs_le_between in K2. assert (P0: 1/2<=x*y) by lra.
 assert (nx: x<>0) by (intro Z; rewrite Z,Rmult_0_l in P0; lra). split; auto. apply (d_elar y); auto. assert (ny: y<>0) by (intro Z; rewrite Z,Rmult_0_r in P0; lra). replace (/x-y) with (y*(1-x*y)*/(x*y)) by (field; auto). rewrite !Rabs_mult. pose proof (ma_ok X HX _ _ HY) as K3. pose proof (mulu_ok (ma Y0) r) as K4. rewrite zadd,zmul. change (iz 2%bigZ) with 2. change (iz 1%bigZ) with 1.
 assert (K5: Rabs (/(x*y))<=2). { rewrite Rabs_right by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). apply Rmult_le_reg_r with (x*y). lra. rewrite Rinv_l by lra. lra. }
 pose proof (Rabs_pos y) as p1. pose proof (Rabs_pos (1-x*y)) as p2. set (a1 := Rabs y) in *. set (b := Rabs (1-x*y)) in *. set (d := Rabs (/(x*y))) in *. set (A := iz (ma Y0)) in *. set (B := iz r) in *. set (M := iz (mulu (ma Y0) r)) in *.
 assert (K6: (a1*u1)*(b*u1)<=A*B) by (apply Rmult_le_compat; auto; nra). assert (K7: a1*b*u1<=M). { apply Rmult_le_reg_r with u1; auto. nra. } assert (0<=a1*b*u1) by (apply Rmult_le_pos; [now apply Rmult_le_pos|lra]). replace (a1*b*d*u1) with (a1*b*u1*d) by ring. apply Rle_trans with (a1*b*u1*2). apply Rmult_le_compat_l; auto. lra. Qed.
(* conclusion d'une branche : signes certains, comptes suffisants *)
Definition tot (l:list (nat*bool)) (x:vec) (q:nat) := (fst (nq q l)+ind (snd (nq q l)) (x (2*q)%nat))%nat.
Lemma regle1_ok (s:etat n) x q k : formeE s -> point X s x -> (q<3)%nat -> regle1 s q = Some k -> k = tot (ns s) x q.
Proof. intros [LP [Lpa [LB [Lr Ln]]]] [c [w [Hc [Hw [Hx Hp]]]]] Hq E. unfold regle1 in E. cbv zeta in E. set (c9 := fun i => if Nat.ltb i 6 then c i else x i).
 assert (B: dans (x (2*q)%nat) (nt (2*q) (boite 20 s))). { unfold nt. apply (boite_ok X HX s c x w LP Lpa LB Lr Hc Hw Hx 20 (2*q)%nat). lia. }
 unfold tot. fold (nq q (ns s)) in E. destruct (nq q (ns s)) as [n0 sg]. destruct (signe (bol (nt (2*q) (boite 20 s)))) as [t|] eqn:Sg; [|discriminate]. injection E as <-. pose proof (signe_ok _ _ _ (bol_ok X _ _ HX B) Sg) as K. cbn [fst snd]. unfold ind. destruct t,sg; simpl in *; repeat destruct Rle_dec; lra||lia. Qed.
Lemma acquis_ok dec (s:etat n) x : formeE s -> point X s x -> acquis dec s = true -> dec (tot (ns s) x 0) (tot (ns s) x 1) (tot (ns s) x 2) = true.
Proof. intros F Px E. unfold acquis in E. destruct (regle1 s 0) as [a|] eqn:Ea; [|discriminate]. destruct (regle1 s 1) as [b|] eqn:Eb; [|discriminate]. destruct (regle1 s 2) as [c|] eqn:Ec; [|discriminate].
 apply (regle1_ok s x) in Ea; auto. apply (regle1_ok s x) in Eb; auto. apply (regle1_ok s x) in Ec; auto. now subst. Qed.
End Uv.
Section Dep.
Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=2) X).
Local Opaque invt tdot tad tsu.
Theorem depart_ok v0 a w0 b s : depart v0 a w0 b = Some s -> let V := (iz v0+iz a*X 0%nat)/u1 in let T := (iz w0+iz b*X 1%nat)/u1 in formeE s /\ point X s (x0 V T) /\ dans V (nth 0 (vt s) t0) /\ dans T (nth 1 (vt s) t0) /\ length (vt s) = 2%nat /\ ns s = [(0%nat,true);(0%nat,true);(0%nat,true)].
Proof. intro E. cbv zeta. set (V := (iz v0+iz a*X 0%nat)/u1). set (T := (iz w0+iz b*X 1%nat)/u1). unfold depart in E. cbv zeta in E.
 assert (HV: dans V (ll 0 v0 a)) by (apply (d_ll X); lia). assert (HT: dans T (ll 1 w0 b)) by (apply (d_ll X); lia).
 pose proof (d_1 X HX _ _ 10 _ _ HV HV) as HE. pose proof (d_1 X HX _ _ 10 _ _ HT HT) as Hw. pose proof (d_1 X HX _ _ 10 _ _ HE Hw) as HEw. set (cE_ := tdot 10 [ll 0 v0 a] [ll 0 v0 a]) in *. set (cw := tdot 10 [ll 1 w0 b] [ll 1 w0 b]) in *.
 destruct (invt (tad (cst Un) cw)) as [i1|] eqn:E1; [|discriminate]. destruct (invt (tad (cst Un) (tdot 10 [cE_] [cw]))) as [i2|] eqn:E2; [|discriminate]. destruct (invt (tad (cst Un) cE_)) as [i3|] eqn:E3; [|discriminate]. apply some_inj in E. subst s.
 apply (invt_ok X HX (1+T*T)) in E1 as [_ E1]; [|apply (d_ad X); auto; apply (d_un X)]. apply (invt_ok X HX (1+V*V*(T*T))) in E2 as [_ E2]; [|apply (d_ad X); auto; apply (d_un X)]. apply (invt_ok X HX (1+V*V)) in E3 as [_ E3]; [|apply (d_ad X); auto; apply (d_un X)].
 split; [repeat split; reflexivity|]. split; [|split; [exact HV|split; [exact HT|split; reflexivity]]].
 exists (x0 V T),(fun _ => 0). cbn [cP pa rh]. split; [|split; [|split]].
 - intros i Hi. cas i 6%nat; try lia; cbn [nth x0]; try (apply (d_un X)); (eapply (d_eq X); [apply (d_cst X)|rewrite z0; unfold Rdiv; ring]).
 - intros j Hj. rewrite Rabs_R0,Rmult_0_l. cas j 6%nat; try lia; cbn [nz nth]; rewrite z0; lra.
 - intros i Hi. cbn [som]. ring.
 - intros i Hi. cas i 3%nat; try lia; cbn [nth x0 Nat.add]; auto. unfold PiR. apply (d_ad X); auto. replace (V*V*/(1+V*V*(T*T))+V*V*/(1+V*V)) with (Gen3.sp [V*V;V*V] [/(1+V*V*(T*T));/(1+V*V)]) by (cbn; ring). apply (d_dot X HX); auto. Qed.
End Dep.
