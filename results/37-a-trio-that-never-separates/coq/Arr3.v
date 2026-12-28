(* Justesse du calcul de l'arrivee : les douze encadrements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Orb2 Geo2 Nomb2 Exist2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pas3b Pas3ok Fin3 Boj Arr Arr2. Import ListNotations. Open Scope R_scope.
Definition mk13 (c:nat->jt) : env R := fun i _ => jc (i/13) (c (i mod 13)%nat).
Lemma dm13 k i : (i<13)%nat -> ((13*k+i)/13 = k /\ (13*k+i) mod 13 = i)%nat.
Proof. intro H. split. symmetry. apply (Nat.div_unique (13*k+i) 13 k i); lia. symmetry. apply (Nat.mod_unique (13*k+i) 13 k i); lia. Qed.
Lemma mk13_v c k i b : (i<13)%nat -> mk13 c (13*k+i)%nat b = jc k (c i). Proof. intro H. unfold mk13. destruct (dm13 k i H) as [-> ->]. reflexivity. Qed.
(* le calcul du champ d'arrivee developpe *)
Lemma runF N K X V (c:nat->jt) : length X = 52%nat -> (forall k i, (k<4)%nat -> (i<13)%nat -> inb (jc k (c i)) (nth (13*k+i) X b0)) -> runb p_jf o_jf N K aT 48 X = Some V -> exists Z:R->env jt, solJ 13 p_fin (oo o_fin) Z (31/32) /\ (forall i b, (i<13)%nat -> Z 0 i b = c i) /\ length V = 52%nat /\ forall i b k, (i<13)%nat -> (k<4)%nat -> inb (jc k (Z (31/32) i b)) (nth (13*k+i) V b0).
Proof. intros LX HX R. destruct ok_jf as [O1 [O2 O3]]. destruct aT_H as [E1 [E2 Ha]]. assert (H0: forall i s, (i<52)%nat -> inb (mk13 c i s) (nth i X b0)). { intros i s Hi. pose proof (Nat.div_mod i 13 ltac:(lia)) as E. pose proof (Nat.mod_upper_bound i 13 ltac:(lia)) as U. assert (D: (i/13<4)%nat) by (apply Nat.div_lt_upper_bound; lia). pose proof (HX (i/13)%nat (i mod 13)%nat D U) as Q. rewrite <- E in Q. exact Q. }
 destruct (runb_ok p_jf o_jf 52 N K aT X V (mk13 c) O1 O2 O3 Ha LX H0 R) as [B0 [LV C1]]. pose proof (sol_Y 52 p_jf (oo o_jf) op_jf oo_jf (HH aT) (mk13 c) B0 (HH0 aT Ha)) as Sz.
 assert (Z0: forall j b, Y 52 p_jf (oo o_jf) (HH aT) (mk13 c) (0/HH aT) j b = mk13 c j b). { intros j b. replace (0/HH aT) with 0 by (unfold Rdiv; ring). apply Y0. }
 assert (ZT: forall i b, (i<52)%nat -> inb (Y 52 p_jf (oo o_jf) (HH aT) (mk13 c) (31/32/HH aT) i b) (nth i V b0)). { intros i b Hi. replace (31/32/HH aT) with sig by (rewrite E1; unfold sig; field). now apply C1. }
 set (z := fun t => Y 52 p_jf (oo o_jf) (HH aT) (mk13 c) (t/HH aT)) in *. change (forall j b, z 0 j b = mk13 c j b) in Z0. change (forall i b, (i<52)%nat -> inb (z (31/32) i b) (nth i V b0)) in ZT. clearbody z. clear C1 B0. rewrite E1 in Sz.
 exists (fun t => eF (z t)). split; [|split; [|split]]; auto.
 - intros t i b k Ht Hi. assert (G: forall k, (k<4)%nat -> is_derive (fun t => jc k (eF (z t) i b)) t (jc k (evJ p_fin (eF (z t)) (oo o_fin i) b))).
   { intros m Hm. pose proof (Sz t ltac:(lra) (13*m+i)%nat b ltac:(lia)) as Q. rewrite ch_jf in Q by auto. cas m 4%nat; try lia; exact Q. }
   destruct (Nat.lt_ge_cases k 4) as [Hk|Hk]. now apply G. pose proof (G 3%nat ltac:(lia)) as Q. destruct k as [|[|[|k]]]; try lia. assert (J: jc (S (S (S k))) = jc 3) by reflexivity. rewrite J. exact Q.
 - intros i b Hi. unfold eF. rewrite !Z0. pose proof (mk13_v c 0 i b Hi) as q0. pose proof (mk13_v c 1 i b Hi) as q1. pose proof (mk13_v c 2 i b Hi) as q2. pose proof (mk13_v c 3 i b Hi) as q3. cbn [Nat.mul Nat.add jc] in q0,q1,q2,q3. cbn [Nat.add]. rewrite q0,q1,q2,q3. destruct (c i). reflexivity.
 - intros i b k Hi Hk. pose proof (ZT (13*k+i)%nat b ltac:(lia)) as Q. cas k 4%nat; try lia; exact Q. Qed.
Lemma rj_b c b : (forall k, (k<4)%nat -> inb (jc k c) (match k with 0 => c0_ b | 1 => c1_ b | 2 => c2_ b | _ => c3_ b end%nat)) -> rj c b.
Proof. intro H. split; [exact (H 0%nat ltac:(lia))|split; [exact (H 1%nat ltac:(lia))|split; [exact (H 2%nat ltac:(lia))|exact (H 3%nat ltac:(lia))]]]. Qed.
Definition l13 (c:bj->bo) (x:nat->bj) (k a:bj) : list bo := (map (fun i => c (x i)) (seq 0 11)++[c k;c a])%list.
Lemma l13_n c x k a i : (i<13)%nat -> nth i (l13 c x k a) b0 = c (if Nat.ltb i 11 then x i else if Nat.eqb i 11 then k else a). Proof. intro H. cas i 13%nat; try lia; reflexivity. Qed.
Theorem fin3_ok N K s D B x X1 X2 X3 : wf s -> dedans s x -> okD s D X1 X2 X3 -> fin3 N K s D = Some B -> 0<a1f (full x) /\ length B = 12%nat /\ exists a:nat->jt, (forall j, (j<4)%nat -> inb (j1 (a j)) (nb j B) /\ inb (j2 (a j)) (nb (4+j) B) /\ inb (j3 (a j)) (nb (8+j) B)) /\
 forall (z:R->vec) (w:R->R->vec) M r, 0<r -> (forall i, (i<8)%nat -> J3 (fun e => z e i) (e8J x X1 X2 X3 i)) -> (forall e, Rabs e<=r -> forall i, (i<11)%nat -> z e i = full (z e) i) -> phy13 w M r -> (forall e, Rabs e<=r -> forall i, (i<13)%nat -> w e 0 i = wi (z e) i) -> forall j, (j<4)%nat -> J3 (fun e => out (w e (31/32)) j) (a j).
Proof. intros W Dx [O1 [O2 O3]] H. unfold fin3 in H. destruct (BigZ.leb (cz s) Un) eqn:Z1; [|discriminate]. cbn [negb] in H. destruct (complet (boite s)) as [X0|] eqn:HX; [|discriminate].
 assert (cz1: q (cz s)<=1). { rewrite <- q_Un. apply q_le. rewrite BigZ.spec_leb in Z1. now apply Z.leb_le in Z1. }
 assert (Lb: length (boite s) = 8%nat). { unfold boite. pose proof (w1 s W) as [Lc [F1 _]]. rewrite map2_len; auto. rewrite ray_len,Lc. symmetry. now apply forme_ok. }
 destruct (complet_ok x (boite s) X0 (boite_ok s W x Dx) Lb HX) as [Nx [L0 C0]].
 destruct O1 as [v1 [S1 [L1 I1]]]. destruct O2 as [v2 [S2 [L2 I2]]]. destruct O3 as [v3 [S3 [L3 I3]]].
 destruct (xb_ok s X1 v1 (dw1 D) (dn1 D) W cz1 S1 L1 I1) as [LX1 IX1]. destruct (xb_ok s X2 v2 (dw2 D) (dn2 D) W cz1 S2 L2 I2) as [LX2 IX2]. destruct (xb_ok s X3 v3 (dw3 D) (dn3 D) W cz1 S3 L3 I3) as [LX3 IX3].
 pose proof (compl3_ok x X1 X2 X3 X0 _ _ _ C0 IX1 IX2 IX3 LX1 LX2 LX3) as CA. destruct (compl3 X0 (xb s (dw1 D) (dn1 D)) (xb s (dw2 D) (dn2 D)) (xb s (dw3 D) (dn3 D))) as [[A1 A2] A3]. destruct CA as [[LA1 [LA2 LA3]] JA]. cbv zeta in H.
 set (c := cj x X1 X2 X3) in *. set (g := fun (h:jt->R) i => if Nat.ltb i 11 then h (c i) else 0). set (xx := g j0). set (aa := g j1). set (bb := g j2). set (cc := g j3).
 set (xB := fun i => Bj (nb i X0) (nb i A1) (nb i A2) (nb i A3)) in *.
 assert (Rx: forall i b, rj (eJ xx aa bb cc i b) (xB i)). { intros i b. unfold eJ,xx,aa,bb,cc,g,xB. destruct (Nat.ltb_spec i 11) as [h|h]. destruct (JA i h) as [q1 [q2 q3]]. unfold rj; cbn [j0 j1 j2 j3 c0_ c1_ c2_ c3_]. split; auto. unfold c. rewrite cj0 by auto. now apply C0.
   assert (N0: forall l:list bo, length l = 11%nat -> nb i l = Gen4.b0) by (intros l Hl; unfold nb; apply nth_overflow; lia). rewrite (N0 X0 L0),(N0 A1 LA1),(N0 A2 LA2),(N0 A3 LA3). unfold rj; cbn [j0 j1 j2 j3 c0_ c1_ c2_ c3_]. split; [exact (i_0 P Sc)|split; [exact (i_0 P Sc)|split; exact (i_0 P Sc)]]. }
 assert (RF: forall i, rj (Fj xx aa bb cc i) (evB p_base (fun i _ => xB i) (nth i o_base 0%nat) false)) by (intro i; unfold Fj; apply rj_ev; exact Rx).
 set (A1b := adb (adb (mub (xB 6%nat) (xB 6%nat)) (mub (xB 7%nat) (xB 7%nat))) (adb (mub (xB 2%nat) (evB p_base (fun i _ => xB i) (nth 6 o_base 0%nat) false)) (mub (xB 3%nat) (evB p_base (fun i _ => xB i) (nth 7 o_base 0%nat) false)))) in *.
 assert (R1: rj (a1j xx aa bb cc) A1b) by (unfold a1j,A1b,xj; apply rj_ad; [apply rj_ad; [exact (rj_mu _ _ _ _ (Rx 6%nat false) (Rx 6%nat false))|exact (rj_mu _ _ _ _ (Rx 7%nat false) (Rx 7%nat false))]|apply rj_ad; [exact (rj_mu _ _ _ _ (Rx 2%nat false) (RF 6%nat))|exact (rj_mu _ _ _ _ (Rx 3%nat false) (RF 7%nat))]]).
 match type of H with (match isq ?t with _ => _ end) = _ => change t with A1b in H end. destruct (isq A1b) as [Hb|] eqn:EI; [|discriminate H]. destruct (isq_ok _ _ _ R1 EI) as [P1 Rh]. rewrite a1j0 in P1. fold (hj xx aa bb cc) in Rh.
 assert (P1': 0<a1f (full x)) by exact P1.
 split; [exact P1'|].
 set (Kb := mub Hb Hb) in *. set (Ab := frb 32 31 (adb (mub (xB 2%nat) (xB 6%nat)) (mub (xB 3%nat) (xB 7%nat)))) in *.
 assert (Rj: forall i, (i<13)%nat -> rj (J13 xx aa bb cc i) (if Nat.ltb i 11 then xB i else if Nat.eqb i 11 then Kb else Ab)). { intros i Hi. unfold J13. destruct (Nat.ltb i 11). apply Rx. destruct (Nat.eqb i 11). now apply rj_mu. unfold Ab,sgj,xj. apply rj_fr. reflexivity. apply rj_ad; apply rj_mu; apply Rx. }
 match type of H with (match runb _ _ _ _ _ _ ?t with _ => _ end) = _ => change t with (l13 c0_ xB Kb Ab++l13 c1_ xB Kb Ab++l13 c2_ xB Kb Ab++l13 c3_ xB Kb Ab) in H end.
 destruct (runb p_jf o_jf N K aT 48 (l13 c0_ xB Kb Ab++l13 c1_ xB Kb Ab++l13 c2_ xB Kb Ab++l13 c3_ xB Kb Ab)) as [V|] eqn:RU; [|discriminate H].
 assert (HX52: forall k i, (k<4)%nat -> (i<13)%nat -> inb (jc k (J13 xx aa bb cc i)) (nth (13*k+i) (l13 c0_ xB Kb Ab++l13 c1_ xB Kb Ab++l13 c2_ xB Kb Ab++l13 c3_ xB Kb Ab) Gen4.b0)). { intros k i Hk Hi. rewrite nth413 by auto. destruct (Rj i Hi) as [q0 [q1 [q2 q3]]]. cas k 4%nat; try lia; rewrite l13_n by auto; assumption. }
 assert (LX52: length (l13 c0_ xB Kb Ab++l13 c1_ xB Kb Ab++l13 c2_ xB Kb Ab++l13 c3_ xB Kb Ab) = 52%nat) by reflexivity. destruct (runF N K _ V (J13 xx aa bb cc) LX52 HX52 RU) as [Z [SZ [Z0 [LV ZV]]]].
 set (yB := fun i => Bj (nb i V) (nb (13+i) V) (nb (26+i) V) (nb (39+i) V)) in *. set (Y := fun i => Z (31/32) i false).
 assert (Ry: forall i, (i<13)%nat -> rj (Y i) (yB i)). { intros i Hi. apply rj_b. intros k Hk. pose proof (ZV i false k Hi Hk) as q0. cas k 4%nat; try lia; exact q0. }
 set (qB := mub (yB 9%nat) (yB 9%nat)) in *. match type of H with (match isq ?t with _ => _ end) = _ => change t with (mub (adb (mub (yB 2%nat) (yB 2%nat)) (mub (yB 3%nat) (yB 3%nat))) (yB 9%nat)) in H end. destruct (isq (mub (adb (mub (yB 2%nat) (yB 2%nat)) (mub (yB 3%nat) (yB 3%nat))) (yB 9%nat))) as [Gb|] eqn:EG; [|discriminate H].
 set (lj := jmu (jad (jmu (Y 2%nat) (Y 2%nat)) (jmu (Y 3%nat) (Y 3%nat))) (Y 9%nat)). assert (Rl: rj lj (mub (adb (mub (yB 2%nat) (yB 2%nat)) (mub (yB 3%nat) (yB 3%nat))) (yB 9%nat))) by (apply rj_mu; [apply rj_ad; apply rj_mu; apply Ry; lia|apply Ry; lia]).
 destruct (isq_ok _ _ _ Rl EG) as [Pl Rg]. set (gj_ := isj (/sqrt (j0 lj)) lj) in *. set (q2 := jmu (Y 9%nat) (Y 9%nat)). assert (Rq: rj q2 qB) by (apply rj_mu; apply Ry; lia).
 set (a := fun j => match j with 0%nat => jfa (-1) (jmu (jad (jmu (Y 0%nat) (Y 2%nat)) (jmu (Y 1%nat) (Y 3%nat))) q2) | 1%nat => jfa (-1) (jmu (jsu (jmu (Y 1%nat) (Y 2%nat)) (jmu (Y 0%nat) (Y 3%nat))) q2)
   | 2%nat => jfa (-1) (jmu (jad (jmu (Y 4%nat) (Y 2%nat)) (jmu (Y 5%nat) (Y 3%nat))) gj_) | _ => jfa (-1) (jmu (jsu (jmu (Y 5%nat) (Y 2%nat)) (jmu (Y 4%nat) (Y 3%nat))) gj_) end).
 injection H as <-. split; [reflexivity|]. exists a. split.
 - intros j Hj. assert (Ra: rj (a j) (nth j [fb3 (-1) (mub (adb (mub (yB 0%nat) (yB 2%nat)) (mub (yB 1%nat) (yB 3%nat))) qB);fb3 (-1) (mub (sub (mub (yB 1%nat) (yB 2%nat)) (mub (yB 0%nat) (yB 3%nat))) qB);fb3 (-1) (mub (adb (mub (yB 4%nat) (yB 2%nat)) (mub (yB 5%nat) (yB 3%nat))) Gb);fb3 (-1) (mub (sub (mub (yB 5%nat) (yB 2%nat)) (mub (yB 4%nat) (yB 3%nat))) Gb)] (yB 0%nat))).
   { cas j 4%nat; try lia; unfold a; cbn [nth]; apply rj_fa,rj_mu; auto; first [apply rj_ad|apply rj_su]; apply rj_mu; apply Ry; lia. }
   destruct Ra as [_ [r1 [r2 r3]]]. cas j 4%nat; try lia; auto.
 - intros z w M r r0 Hz Hf Hw Hw0 j Hj. destruct (jb_bg 13 p_fin (oo o_fin) oo_fin Z (31/32) ltac:(lra) SZ) as [MZ [mz BZ]]. set (M' := Rmax 0 M+MZ). pose proof (Rmax_l 0 M). pose proof (Rmax_r 0 M).
   assert (Hj3: forall i, (i<11)%nat -> J3 (fun e => z e i) (xj xx aa bb cc i)). { intros i Hi. apply (J3_ext (fun e => full (z e) i)). exists r. split; auto. intros e He. symmetry. now apply Hf. eapply J3_eq; [|exact (cj_J3 x X1 X2 X3 z Nx Hz i Hi)]. unfold xj,eJ,xx,aa,bb,cc,g. replace (Nat.ltb i 11) with true by (symmetry; now apply Nat.ltb_lt). fold c. destruct (c i); reflexivity. }
   pose proof (wi_J3 xx aa bb cc z P1 Hj3) as HW.
   assert (JF: forall i, (i<13)%nat -> J3 (fun e => w e (31/32) i) (Y i)). { intros i Hi. unfold Y. apply (jet_flot 13 p_fin (oo o_fin) op_fin oo_fin Z (31/32) M' (fun e t i (_:bool) => w e t i) r); auto; try lra.
     - unfold M'. lra. - intros t k b Ht Hk. destruct (BZ t k b Ht Hk) as [e0 [e1 [e2 e3]]]. unfold jb,M'. repeat split; lra.
     - intros e He. destruct (Hw e He) as [K1 K2]. split. intros t k b Ht Hk. rewrite ch_fin by auto. now apply K1. intros t Ht k b Hk. pose proof (K2 t k Ht Hk). unfold M'. lra.
     - intros k b Hk. rewrite Z0 by auto. apply (J3_ext (fun e => wi (z e) k)). exists r. split; auto. intros e He. symmetry. now apply Hw0. now apply HW. }
   assert (JG: J3 (fun e => /sqrt ((w e (31/32) 2%nat*w e (31/32) 2%nat+w e (31/32) 3%nat*w e (31/32) 3%nat)*w e (31/32) 9%nat)) gj_). { apply (J3_isq (fun e => (w e (31/32) 2%nat*w e (31/32) 2%nat+w e (31/32) 3%nat*w e (31/32) 3%nat)*w e (31/32) 9%nat) lj); auto. apply J3_mult; [apply J3_plus; apply J3_mult; apply JF; lia|apply JF; lia]. }
   assert (JQ: J3 (fun e => w e (31/32) 9%nat*w e (31/32) 9%nat) q2) by (apply J3_mult; apply JF; lia).
   assert (Jf: forall f u, J3 f u -> J3 (fun e => -1*f e) (jfa (-1) u)). { intros f u Hu. eapply J3_eq; [|apply (J3_scal (-1)); exact Hu]. reflexivity. }
   cas j 4%nat; try lia; unfold out,a; apply Jf; apply J3_mult; auto; first [apply J3_plus|apply J3_moins]; apply J3_mult; apply JF; lia. Qed.
