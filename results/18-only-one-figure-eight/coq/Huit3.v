(* Justesse du calcul d'une case : aucun sommet symetrique n'y est possible. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Val Ech Point2 Repere Pasok Pasok3 Coupe Depart ProgH Huit1 Huit2. Import ListNotations. Open Scope R_scope.
Definition a1R (x:vec) := x 6%nat-x 4%nat. Definition b1R (x:vec) := x 7%nat-x 5%nat. Definition c1R (x:vec) := -(x 4%nat+2*x 6%nat). Definition d1R (x:vec) := -(x 5%nat+2*x 7%nat).
Definition dpR (x:vec) := b1R x*x 2%nat+x 1%nat*c1R x-(a1R x*x 3%nat+x 0%nat*d1R x).
Definition op1R (x:vec) := x 0%nat*a1R x+x 11%nat*(x 1%nat*b1R x). Definition op2R (x:vec) := x 2%nat*c1R x+x 11%nat*(x 3%nat*d1R x). Definition op3R (x:vec) := (x 0%nat+x 2%nat)*(a1R x+c1R x)+x 11%nat*((x 1%nat+x 3%nat)*(b1R x+d1R x)).
Definition w1R (x:vec) := op1R x+op2R x+op3R x.
Definition is1R (x:vec) := x 10%nat-x 9%nat. Definition is2R (x:vec) := x 10%nat-x 8%nat. Definition is3R (x:vec) := x 8%nat-x 9%nat.
Definition cotesym (x:vec) := w1R x = 0 /\ ((is1R x = 0 /\ op1R x = 0) \/ (is2R x = 0 /\ op2R x = 0) \/ (is3R x = 0 /\ op3R x = 0)).
Section L.
Variable U:nat->R. Hypothesis HU : forall i, Rabs (U i)<=1.
Notation dans := (Poly2.dans (n:=3) U).
Definition etd (x:vec) (X:list t3) := forall i, (i<12)%nat -> dans (x i) (nth i X t0).
Lemma dm D x y a b : dans x a -> dans y b -> dans (x*y) (tdot D [a] [b]).
Proof. intros H K. replace (x*y) with (Gen3.sp [x] [y]) by (cbn; ring). apply (d_dot U HU); auto. Qed.
Lemma dn c x a : dans x a -> dans (IZR (zz c)*x) (tsc c a). Proof. apply (d_sc U). Qed.
Ltac lect := cbv zeta; repeat first [assumption|apply (d_ad U)|apply (d_su U)|apply dm].
Section X.
Variables (D:nat)(x:vec)(X:list t3). Hypothesis E : etd x X.
Lemma nq_ i : (i<12)%nat -> dans (x i) (ntt i X). Proof. apply E. Qed.
Lemma da1 : dans (a1R x) (tsu (ntt 6 X) (ntt 4 X)). Proof. apply (d_su U); apply nq_; lia. Qed.
Lemma db1 : dans (b1R x) (tsu (ntt 7 X) (ntt 5 X)). Proof. apply (d_su U); apply nq_; lia. Qed.
Lemma dc1 : dans (c1R x) (tsc (-1) (tad (ntt 4 X) (tsc 2 (ntt 6 X)))).
Proof. eapply (d_eq U). apply dn. apply (d_ad U). apply nq_; lia. apply dn. apply nq_; lia. change (IZR (zz (-1)%bigZ)) with (-1). change (IZR (zz 2%bigZ)) with 2. unfold c1R. ring. Qed.
Lemma dd1 : dans (d1R x) (tsc (-1) (tad (ntt 5 X) (tsc 2 (ntt 7 X)))).
Proof. eapply (d_eq U). apply dn. apply (d_ad U). apply nq_; lia. apply dn. apply nq_; lia. change (IZR (zz (-1)%bigZ)) with (-1). change (IZR (zz 2%bigZ)) with 2. unfold d1R. ring. Qed.
Let e0 := nq_ 0 ltac:(lia). Let e1 := nq_ 1 ltac:(lia). Let e2 := nq_ 2 ltac:(lia). Let e3 := nq_ 3 ltac:(lia). Let e11 := nq_ 11 ltac:(lia).
Lemma dpr_ok : dans (dpR x) (dpr D X). Proof. pose proof da1. pose proof db1. pose proof dc1. pose proof dd1. unfold dpR,dpr. lect. Qed.
Lemma op1_ok : dans (op1R x) (op1 D X). Proof. pose proof da1. pose proof db1. unfold op1R,op1,ptx. lect. Qed.
Lemma op2_ok : dans (op2R x) (op2 D X). Proof. pose proof dc1. pose proof dd1. unfold op2R,op2,ptx. lect. Qed.
Lemma op3_ok : dans (op3R x) (op3 D X). Proof. pose proof da1. pose proof db1. pose proof dc1. pose proof dd1. unfold op3R,op3,ptx. lect. Qed.
Lemma w1_ok : dans (w1R x) (w1t D X). Proof. pose proof op1_ok. pose proof op2_ok. pose proof op3_ok. unfold w1R,w1t. lect. Qed.
Lemma is1_ok : dans (is1R x) (is1 X). Proof. apply (d_su U); apply nq_; lia. Qed.
Lemma is2_ok : dans (is2R x) (is2 X). Proof. apply (d_su U); apply nq_; lia. Qed.
Lemma is3_ok : dans (is3R x) (is3 X). Proof. apply (d_su U); apply nq_; lia. Qed.
End X.
Lemma lohi x T : dans x T -> IZR (zz (lo T))<=x*u1<=IZR (zz (hi T)).
Proof. intros [C H]. pose proof (c0_ok U HU T C) as K. unfold lo,hi. rewrite zsub,!zadd,zsub,zabs. apply Rabs_le_between in H. apply Rabs_le_between in K. lra. Qed.
Lemma posi_ok x T : dans x T -> posi T = true -> 0<x.
Proof. intros H K. unfold posi in K. rewrite BigZ.spec_ltb in K. apply Z.ltb_lt in K. change (zz 0%bigZ) with 0%Z in K. apply IZR_lt in K. pose proof (lohi x T H) as [A _]. pose proof u1p as Up. assert (0<x*u1) by lra. apply (Rmult_lt_reg_r u1); lra. Qed.
Lemma nega_ok x T : dans x T -> nega T = true -> x<0.
Proof. intros H K. unfold nega in K. rewrite BigZ.spec_ltb in K. apply Z.ltb_lt in K. change (zz 0%bigZ) with 0%Z in K. apply IZR_lt in K. pose proof (lohi x T H) as [_ A]. pose proof u1p as Up. assert (x*u1<0) by lra. apply (Rmult_lt_reg_r u1); lra. Qed.
Lemma nonn_ok x T : dans x T -> nonn T = true -> x<>0.
Proof. intros H K. unfold nonn in K. apply orb_true_iff in K as [K|K]. pose proof (posi_ok _ _ H K). lra. pose proof (nega_ok _ _ H K). lra. Qed.
Lemma exclu_ok D x X : etd x X -> exclu D X = true -> ~cotesym x.
Proof. intros E H [W K]. unfold exclu in H. apply orb_true_iff in H as [H|H]. exact (nonn_ok _ _ (w1_ok D x X E) H W). apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H2 H1]. apply orb_true_iff in H1,H2,H3.
 destruct K as [[I O]|[[I O]|[I O]]].
 - destruct H1 as [Q|Q]. exact (nonn_ok _ _ (is1_ok x X E) Q I). exact (nonn_ok _ _ (op1_ok D x X E) Q O).
 - destruct H2 as [Q|Q]. exact (nonn_ok _ _ (is2_ok x X E) Q I). exact (nonn_ok _ _ (op2_ok D x X E) Q O).
 - destruct H3 as [Q|Q]. exact (nonn_ok _ _ (is3_ok x X E) Q I). exact (nonn_ok _ _ (op3_ok D x X E) Q O). Qed.
End L.
(* ---- la case entiere ---- *)
Definition U3 (u0 u1 u2:R) : nat->R := fun i => match i with 0%nat => u0 | 1%nat => u1 | _ => u2 end.
Lemma U3_b u0 u1 u2 : Rabs u0<=1 -> Rabs u1<=1 -> Rabs u2<=1 -> forall i, Rabs (U3 u0 u1 u2 i)<=1. Proof. intros A B C [|[|i]]; auto. Qed.
Lemma okH : okpb 12 p_h = true /\ length o_h = 12%nat /\ forallb (fun o => Nat.ltb o (length p_h+12)) o_h = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Definition solh (z:R->vec) A B := sol 12 p_h (oo o_h) (fun t i _ => z t i) A B.
(* un polynome de l'instant sans X2 *)
Lemma sans2 u0 u1 u2 (L:pt 3) : Nat.leb (length (L:list (pt 2))) 1 = true -> val (U3 u0 u1 u2) 3 L = val (U3 u0 u1 0) 3 L.
Proof. intro H. apply Nat.leb_le in H. destruct L as [|p [|q L]]; cbn in H; try lia. reflexivity. cbn [val]. rewrite !Rmult_0_r. f_equal. Qed.
Section C.
Variables (z:R->vec)(A B T u0 u1:R). Hypotheses (Sz:solh z A B)(A0:A<0)(HT:T<B)(b0:Rabs u0<=1)(b1:Rabs u1<=1).
Definition Inv (s:R) (X:list t3) := length X = 12%nat /\ forall u2, Rabs u2<=1 -> etd (U3 u0 u1 u2) (z s) X.
Section Pas.
Variables (c:step)(X:list t3)(V:list (nd t3))(w:list BigN.t)(s:R).
Hypotheses (Bp:bonpas c = true)(Se:ser c X = Some (V,w))(I0:Inv s X)(Hs:0<=s).
Definition hc := hh (sa c) (sb c).
Lemma hc0 : 0<hc. Proof. unfold bonpas in Bp. apply andb_true_iff in Bp as [Q _]. apply andb_true_iff in Q as [Q1 Q2]. rewrite BigZ.spec_ltb in Q1. rewrite BigZ.spec_leb in Q2. apply Z.ltb_lt in Q1. apply Z.leb_le in Q2. unfold hc,hh. apply Rmult_lt_0_compat. now apply IZR_lt. apply Rinv_0_lt_compat,IZR_lt,p2. exact Q2. Qed.
Definition S0 := fin (sS c) 0%bigZ.
Definition si0 := val (U3 u0 u1 0) 3 (sS c)/Poly.u1.
Lemma dS u2 : Rabs u2<=1 -> Poly2.dans (U3 u0 u1 u2) si0 S0.
Proof. intro H2. unfold si0. unfold bonpas in Bp. apply andb_true_iff in Bp as [_ Q]. rewrite <- (sans2 u0 u1 u2 (sS c) Q). apply d_fin. Qed.
Lemma lecture D u2 si S : Rabs u2<=1 -> 0<=si<1 -> s+hc*si<B -> Poly2.dans (U3 u0 u1 u2) si S -> etd (U3 u0 u1 u2) (z (s+hc*si)) (vals D S V w).
Proof. intros H2 Hsi Hr HS i Hi. pose proof hc0 as h0. unfold vals. rewrite nth_seq_map by auto. destruct okH as [O1 [O2 O3]]. destruct I0 as [LX IX]. unfold bonpas in Bp. apply andb_true_iff in Bp as [Q _]. apply andb_true_iff in Q as [Q1 Q2]. rewrite BigZ.spec_ltb in Q1. rewrite BigZ.spec_leb in Q2. apply Z.ltb_lt in Q1. apply Z.leb_le in Q2.
 assert (0<=hc*si) by (apply Rmult_le_pos; lra). exact (pas_gen 12 p_h o_h O1 O2 O3 (U3 u0 u1 u2) (U3_b u0 u1 u2 b0 b1 H2) (sds c) (pred (length (sds c))) 3 (sa c) (sb c) X V w (fun i _ => z s i) (fun t i _ => z t i) A B s Q1 Q2 LX (fun i _ Hi => IX u2 H2 i Hi) Se Sz ltac:(lra) (fun _ _ _ => eq_refl) D si S ltac:(rewrite Rabs_right; lra) ltac:(fold hc; lra) HS i false Hi). Qed.
Lemma bal_ok u2 si S a b : Rabs u2<=1 -> Poly2.dans (U3 u0 u1 u2) si S -> Poly2.dans (U3 u0 u1 u2) (si*((iz a+iz b)/32+(iz b-iz a)/32*u2)) (bal S a b).
Proof. intros H2 H. apply dm; auto. now apply U3_b. eapply d_eq. apply d_fin. rewrite val_add,val_cst,val_var by lia. rewrite !zmul,zadd,zsub. replace (iz (BigZ.shiftr Un 5)) with (Poly.u1/32). 2:{ unfold Num.un. rewrite BigZ.spec_shiftr. vm_compute (IZR (Z.shiftr _ _)). change (IZR (2^zz P)) with (IZR 72057594037927936). field. } pose proof u1p. unfold U3. field. lra. Qed.
Definition couvre (l:list (BigZ.t*BigZ.t)) := forall th, 0<=th<=1 -> exists x, In x l /\ iz (fst x)<iz (snd x) /\ iz (fst x)<=16*th<=iz (snd x).
Lemma monte_ok D S si l : (forall u2, Rabs u2<=1 -> Poly2.dans (U3 u0 u1 u2) si S) -> 0<si<1 -> monte D S V w l = true -> couvre l -> forall th, 0<=th<=1 -> s+hc*(si*th)<B -> 0<dpR (z (s+hc*(si*th))).
Proof. intros HS Hsi M Cv th Hth Hr. destruct (Cv th Hth) as [[a b] [Hl [ab Hab]]]. cbn [fst snd] in *. unfold monte in M. rewrite forallb_forall in M. specialize (M _ Hl). cbn [fst snd] in M. set (u2 := (32*th-(iz a+iz b))/(iz b-iz a)). assert (H2: Rabs u2<=1). { apply Rabs_le. unfold u2. split; apply (Rmult_le_reg_r (iz b-iz a)); try lra; unfold Rdiv; rewrite Rmult_assoc,Rinv_l; lra. }
 assert (E: si*((iz a+iz b)/32+(iz b-iz a)/32*u2) = si*th) by (unfold u2; field; lra). pose proof (bal_ok u2 si S a b H2 (HS u2 H2)) as Bk. rewrite E in Bk. assert (0<=si*th<1) by (split; [apply Rmult_le_pos; lra|nra]). apply (posi_ok (U3 u0 u1 u2) (U3_b u0 u1 u2 b0 b1 H2) _ _ (dpr_ok (U3 u0 u1 u2) (U3_b u0 u1 u2 b0 b1 H2) D _ _ (lecture D u2 _ _ H2 H Hr Bk)) M). Qed.
Lemma bonS_ok S si : bonS S = true -> Poly2.dans (U3 u0 u1 0) si S -> 0<si<1.
Proof. intros H HS. unfold bonS in H. apply andb_true_iff in H as [H1 H2]. rewrite BigZ.spec_ltb in H1,H2. apply Z.ltb_lt in H1,H2. change (zz 0%bigZ) with 0%Z in H1. apply IZR_lt in H1,H2. pose proof (lohi (U3 u0 u1 0) (U3_b u0 u1 0 b0 b1 ltac:(rewrite Rabs_R0; lra)) _ _ HS) as [L1 L2]. pose proof u1p as Up. assert (E: IZR (zz Un) = Poly.u1) by (vm_compute; reflexivity). rewrite E in H2. split; apply (Rmult_lt_reg_r Poly.u1); lra. Qed.
End Pas.
End C.
