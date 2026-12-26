(* Justesse du calcul de la petite boite : la matrice encadre l'accroissement des trois quantites lues, entre deux solutions et deux instants. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Huit5 Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Val Ech Point2 Repere Pasok Pasok3 Coupe Depart ProgH Huit1 Huit2 Huit3 Huit4 Huit10 Huit11. Import ListNotations. Open Scope R_scope.
Notation u1 := Poly.u1.
Definition bor (U:nat->R) := forall i, Rabs (U i)<=1.
(* ---- encadrements constants ---- *)
Lemma ray_ok U x (T:t3) : bor U -> Poly2.dans U x T -> Rabs (x*u1-iz (c0 T))<=iz (ray T).
Proof. intros HU [C H]. pose proof (c0_ok U HU T C) as K. unfold ray. rewrite zadd,zsub,zabs. replace (x*u1-iz (c0 T)) with ((x*u1-val U 3 (co T))+(val U 3 (co T)-iz (c0 T))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma d_plat U U' x (T:t3) : bor U -> Poly2.dans U x T -> Poly2.dans U' x (plat T).
Proof. intros HU H. unfold plat. apply (d_elar U' (iz (c0 T)/u1)). apply d_cst. pose proof u1p as Up. replace ((x-iz (c0 T)/u1)) with ((x*u1-iz (c0 T))/u1) by (field; lra). unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/u1)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; exact Up). rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. now apply (ray_ok U). Qed.
Definition U0 : nat->R := fun _ => 0. Lemma U0b : bor U0. Proof. intro i. unfold U0. rewrite Rabs_R0. lra. Qed.
Lemma U3b u0 v u2 : Rabs u0<=1 -> Rabs v<=1 -> Rabs u2<=1 -> bor (U3 u0 v u2). Proof. intros A B C i. now apply U3_b. Qed.
Lemma z01 : Rabs 0<=1. Proof. rewrite Rabs_R0. lra. Qed.
(* un pas a instant constant *)
Definition sgr (c:step) := iz (sg c)/u1.
Lemma dsg c U : constS c = true -> Poly2.dans U (sgr c) (fin (sS c) 0%bigZ).
Proof. intro H. unfold constS in H. unfold sgr,sg. destruct (sS c) as [|[|[|v [|]] [|]] [|]]; try discriminate H. eapply d_eq. apply d_fin. cbn [val]. field. pose proof u1p. lra. Qed.
Lemma si0_c c u0 v : constS c = true -> si0 u0 v c = sgr c.
Proof. intro H. unfold constS in H. unfold si0,sgr,sg. destruct (sS c) as [|[|[|x [|]] [|]] [|]]; try discriminate H. cbn [val]. field. pose proof u1p. lra. Qed.
(* l'etat apres un pas, lu sur la serie de Taylor *)
Definition et (c:step) (x:vec) (si:R) : vec := fun i => Y 12 p_h (oo o_h) (hc c) (fun i _ => x i) si i false.
Definition RX (X:list t3) (u0 v:R) (x:vec) := length X = 12%nat /\ forall u2, Rabs u2<=1 -> etd (U3 u0 v u2) x X.
Definition RC (C:list t3) (c1 c2:vec) := length C = 24%nat /\ forall U, bor U -> forall i, (i<12)%nat -> Poly2.dans U (c1 i) (nth i C t0) /\ Poly2.dans U (c2 i) (nth (12+i) C t0).
Section P.
Variables (u0 v0 u0' v0' al be:R). Hypotheses (b1:Rabs u0<=1)(b2:Rabs v0<=1)(b3:Rabs u0'<=1)(b4:Rabs v0'<=1).
Lemma bon_h c : bonpas c = true -> (0<Num.zz (sa c))%Z /\ (0<=Num.zz (sb c))%Z.
Proof. intro Bp. unfold bonpas in Bp. apply andb_true_iff in Bp as [Q _]. apply andb_true_iff in Q as [Q1 Q2]. rewrite BigZ.spec_ltb in Q1. rewrite BigZ.spec_leb in Q2. apply Z.ltb_lt in Q1. apply Z.leb_le in Q2. auto. Qed.
Section Un.
Variables (c:step)(X:list t3)(V:list (nd t3))(w:list BigN.t)(u v:R)(x:vec).
Hypotheses (Bp:bonpas c = true)(Se:ser c X = Some (V,w))(bu:Rabs u<=1)(bv:Rabs v<=1)(Ix:RX X u v x).
Lemma et_B : bde 12 (coef 12 p_h (oo o_h) (hc c) (fun i _ => x i)).
Proof. destruct okH as [O1 [O2 O3]]. destruct (bon_h c Bp) as [Q1 Q2]. destruct Ix as [LX IX]. apply (pas_Y 12 p_h o_h O1 O2 O3 (U3 u v 0) (sds c) (pred (length (sds c))) 3 (sa c) (sb c) X V w (fun i _ => x i) (U3b u v 0 bu bv z01) Q1 Q2 LX (fun i _ Hi => IX 0 z01 i Hi) Se). Qed.
Lemma et_ok D u2 si S : Rabs u2<=1 -> Rabs si<1 -> Poly2.dans (U3 u v u2) si S -> etd (U3 u v u2) (et c x si) (vals D S V w).
Proof. intros H2 Hs HS i Hi. destruct okH as [O1 [O2 O3]]. destruct (bon_h c Bp) as [Q1 Q2]. destruct Ix as [LX IX]. unfold vals. rewrite nth_seq_map by auto. unfold et.
 apply (proj2 (pas_Y 12 p_h o_h O1 O2 O3 (U3 u v u2) (sds c) (pred (length (sds c))) 3 (sa c) (sb c) X V w (fun i _ => x i) (U3b u v u2 bu bv H2) Q1 Q2 LX (fun i _ Hi => IX u2 H2 i Hi) Se) D si S Hs HS i false Hi). Qed.
Lemma et_sol : solF (fun t => et c x (t/hc c)) (-hc c) (hc c).
Proof. apply solh_F. pose proof (sol_Y 12 p_h (oo o_h) OPh OOh (hc c) _ et_B (hc0 c Bp)) as Q. intros t Ht i s Hi. pose proof (Q t Ht i false Hi) as R. rewrite champ_h in R by auto. rewrite champ_h by auto. exact R. Qed.
Lemma et0 i : et c x 0 i = x i. Proof. unfold et. apply Y0. Qed.
End Un.
Lemma len_vD D S V w : length (valsD D S V w) = 36%nat. Proof. unfold valsD. now rewrite map_length,seq_length. Qed.
Lemma nth_skip {A} (l:list A) k i d : nth i (skipn k l) d = nth (k+i) l d. Proof. revert l. induction k; intro l; cbn [skipn Nat.add]. reflexivity. destruct l. destruct i; reflexivity. cbn [nth]. apply IHk. Qed.
Section Co.
Variables (c:step)(X C:list t3)(V V2:list (nd t3))(w w2:list BigN.t)(x x' c1 c2:vec).
Hypotheses (Bp:bonpas c = true)(Se:ser c X = Some (V,w))(Sd:serD c (map plat X++C) = Some (V2,w2))(Ix:RX X u0 v0 x)(Ix':RX X u0' v0' x')(Ic:RC C c1 c2)(E:forall i, (i<12)%nat -> x i-x' i = al*c1 i+be*c2 i).
Lemma col_in U i s : bor U -> (i<36)%nat -> Poly2.dans U (pD x x' c1 c2 i s) (nth i (map plat X++C) t0).
Proof. intros HU Hi. destruct Ix as [LX IX]. destruct Ix' as [_ IX']. destruct Ic as [LC IC]. destruct (tri i Hi) as [Q|[[k [Q ->]]|[k [Q ->]]]].
 - rewrite pD0,app_nth1 by (rewrite ?map_length; lia). rewrite nth_map_t0 by lia. destruct s; [apply (d_plat (U3 u0' v0' 0))|apply (d_plat (U3 u0 v0 0))]; try (apply U3b; auto using z01); [apply IX'|apply IX]; auto using z01.
 - rewrite pD1,app_nth2 by (rewrite ?map_length; lia). rewrite map_length,LX. replace (12+k-12)%nat with k by lia. now apply IC.
 - rewrite pD2,app_nth2 by (rewrite ?map_length; lia). rewrite map_length,LX. replace (24+k-12)%nat with (12+k)%nat by lia. now apply IC. Qed.
Theorem colonne D si S : Rabs si<1 -> (forall U, bor U -> Poly2.dans U si S) -> exists c1' c2', RC (map plat (skipn 12 (valsD D S V2 w2))) c1' c2' /\ forall i, (i<12)%nat -> et c x si i-et c x' si i = al*c1' i+be*c2' i.
Proof. intros Hs HS. destruct okHH as [O1 [O2 O3]]. destruct (bon_h c Bp) as [Q1 Q2]. pose proof (hc0 c Bp) as h0. destruct Ix as [LX IX]. destruct Ic as [LC IC].
 assert (LL: length (map plat X++C) = 36%nat) by (rewrite app_length,map_length; lia).
 pose proof (fun U HU => pas_Y 36 p_hh o_hh O1 O2 O3 U (map (fun _ => 0%nat) (sds c)) (pred (length (sds c))) 3 (sa c) (sb c) (map plat X++C) V2 w2 (pD x x' c1 c2) HU Q1 Q2 LL (fun i s Hi => col_in U i s HU Hi) Sd) as PY.
 destruct (PY U0 U0b) as [B0 _]. change (hh (sa c) (sb c)) with (hc c) in *. set (h := hc c) in *. assert (I: -h<h*si<h) by (apply Rabs_def2 in Hs; split; nra). assert (Es: h*si/h = si) by (field; lra).
 exists (k1 h x x' c1 c2 (h*si)),(k2 h x x' c1 c2 (h*si)). split.
 - split. rewrite map_length,skipn_length,len_vD. reflexivity. intros U HU i Hi. destruct (PY U HU) as [_ PV]. split.
   + rewrite nth_map_t0 by (rewrite skipn_length,len_vD; lia). rewrite nth_skip. unfold valsD. rewrite nth_seq_map by lia. apply (d_plat U); auto. unfold k1,yy. rewrite Es. apply (PV D si S Hs (HS U HU)). lia.
   + rewrite nth_map_t0 by (rewrite skipn_length,len_vD; lia). rewrite nth_skip. unfold valsD. rewrite nth_seq_map by lia. apply (d_plat U); auto. replace (12+(12+i))%nat with (24+i)%nat by lia. unfold k2,yy. rewrite Es. apply (PV D si S Hs (HS U HU)). lia.
 - intros i Hi. rewrite <- (dif2 h x x' c1 c2 al be h0 E B0 (h*si) I i Hi).
   assert (F1: ff h x x' c1 c2 (h*si) i = et c x si i). { rewrite <- Es at 2. apply (uniF (ff h x x' c1 c2) (fun t => et c x (t/h)) (-h) h 0); auto; try lra. now apply ff_sol. exact (et_sol c X V w u0 v0 x Bp Se b1 b2 Ix). intros j Hj. unfold ff. rewrite yy0,pD0 by auto. replace (0/h) with 0 by (unfold Rdiv; ring). now rewrite et0. }
   assert (F2: gg h x x' c1 c2 (h*si) i = et c x' si i). { rewrite <- Es at 2. apply (uniF (gg h x x' c1 c2) (fun t => et c x' (t/h)) (-h) h 0); auto; try lra. now apply gg_sol. exact (et_sol c X V w u0' v0' x' Bp Se b3 b4 Ix'). intros j Hj. unfold gg. rewrite yy0,pD0 by auto. replace (0/h) with 0 by (unfold Rdiv; ring). now rewrite et0. }
   rewrite F1,F2. reflexivity. Qed.
End Co.
(* ---- l'enchainement des pas ---- *)
Fixpoint etl (l:list step) (x:vec) : vec := match l with [] => x | c::l => etl l (et c x (sgr c)) end.
Lemma sg01 c : constS c = true -> bonS (fin (sS c) 0%bigZ) = true -> 0<sgr c<1.
Proof. intros H K. apply (bonS_ok 0 0 z01 z01 _ _ K). now apply dsg. Qed.
Lemma RX_pas c X V w u v x : bonpas c = true -> constS c = true -> bonS (fin (sS c) 0%bigZ) = true -> ser c X = Some (V,w) -> Rabs u<=1 -> Rabs v<=1 -> RX X u v x -> RX (map (tro (sD c)) (vals (sD c) (fin (sS c) 0%bigZ) V w)) u v (et c x (sgr c)).
Proof. intros Bp Cs Bs Se bu bv Ix. pose proof (sg01 c Cs Bs) as s01. split. unfold vals. now rewrite !map_length,seq_length. intros u2 H2 i Hi. rewrite nth_map_t0 by (unfold vals; now rewrite map_length,seq_length). apply (d_tro _ (U3b u v u2 bu bv H2)). apply (et_ok c X V w u v x Bp Se bu bv Ix (sD c) u2 (sgr c) _ H2); auto. rewrite Rabs_right; lra. now apply dsg. Qed.
Lemma suiteD_ok l : forall X C X' C' x x' c1 c2, RX X u0 v0 x -> RX X u0' v0' x' -> RC C c1 c2 -> (forall i, (i<12)%nat -> x i-x' i = al*c1 i+be*c2 i) -> suiteD l X C = Some (X',C') ->
 RX X' u0 v0 (etl l x) /\ RX X' u0' v0' (etl l x') /\ exists c1' c2', RC C' c1' c2' /\ forall i, (i<12)%nat -> etl l x i-etl l x' i = al*c1' i+be*c2' i.
Proof. induction l as [|c l IH]; intros X C X' C' x x' c1 c2 H H' HC E S; cbn [suiteD etl] in *. - injection S as <- <-. split; [|split]; auto. now exists c1,c2.
 - destruct (ser c X) as [[V w]|] eqn:Se; [|discriminate]. destruct (serD c (map plat X++C)) as [[V2 w2]|] eqn:Sd; [|discriminate]. destruct (bonpas c) eqn:Bp; [|discriminate]. destruct (constS c) eqn:Cs; [|discriminate]. destruct (bonS (fin (sS c) 0%bigZ)) eqn:Bs; [|discriminate]. cbn [andb] in S. destruct (monte (sD c) (fin (sS c) 0%bigZ) V w deux); [|discriminate].
   pose proof (sg01 c Cs Bs) as s01. destruct (colonne c X C V V2 w w2 x x' c1 c2 Bp Se Sd H H' HC E 0 (sgr c) (plat (fin (sS c) 0%bigZ)) ltac:(rewrite Rabs_right; lra) ltac:(intros U HU; apply (d_plat U0); [exact U0b|now apply dsg])) as [c1' [c2' [K1 K2]]].
   apply (IH _ _ _ _ _ _ c1' c2' (RX_pas c X V w u0 v0 x Bp Cs Bs Se b1 b2 H) (RX_pas c X V w u0' v0' x' Bp Cs Bs Se b3 b4 H') K1 K2 S). Qed.
End P.
