(* Un pas pour toute une case, sans compter les alignements (d'apres Pas.v et Pasok3.v, question 6). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3. Import ListNotations.
Section Nv. Context {n:nat}. Local Open Scope bigZ_scope.
Definition pasL (s:etat n) (c:cert n) : option (etat n) :=
 if negb (BigZ.ltb 0 (ha c) && BigZ.leb 0 (hb c)) then None else
 match runp (dsb c) p_base o_base (cN c) 8 (ha c) (hb c) (cP s++map (tro (cD c)) (pa s)) with None => None | Some (V0,w0) =>
 match runp (dsp c) p_plein o_plein (cM c) 8 (ha c) (hb c) (boite (cL c) s++map (tro (cL c)) (pa s)++colo (cB s)) with None => None | Some (V1,w1) =>
 let S0 := fin (horl c) 0 in let c0 := pc0 n (horl c) in let va := tn S0-BigZ.abs c0 in
 if negb (BigZ.leb 0 (c0-va) && BigZ.ltb (c0+va) Un) then None else
 repr s (ck c) (cL c) (evA (cD c) (cE c) S0 V0 w0) (evM (cL c) (tro (cL c) S0) V1 w1) (ns s) end end.
End Nv.
Open Scope R_scope.
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X). Notation val := (Poly.val X n).
Let d_tro := Poly2.d_tro X HX (n:=n). Let d_fin := Poly2.d_fin X (n:=n).
Theorem pasL_ok (s:etat n) (k:cert n) (s':etat n) (x:vec) : formeE s -> point X s x -> pasL s k = Some s' -> formeE s' /\ vt s' = vt s /\ exists f B T, 0<=T<B /\ solB f (-B) B /\ (forall i, (i<9)%nat -> f 0 i = x i) /\ point X s' (Sl (2^ck k) (f T)).
Proof. intros [LP [Lpa [LB [Lr Ln]]]] [c0 [w [Hc0 [Hw [Hx0 Hp0]]]]] E. pose proof u1p as U1. unfold pasL in E.
 destruct (BigZ.ltb 0 (ha k)) eqn:Ea; [|discriminate]. destruct (BigZ.leb 0 (hb k)) eqn:Eb; [|discriminate]. cbn [andb negb] in E.
 rewrite BigZ.spec_ltb in Ea. apply Z.ltb_lt in Ea. rewrite BigZ.spec_leb in Eb. apply Z.leb_le in Eb. change (zz 0%bigZ) with 0%Z in Ea,Eb.
 set (h := hh (ha k) (hb k)). assert (h0: 0<h). { unfold h,hh. apply Rmult_lt_0_compat. now apply IZR_lt. apply Rinv_0_lt_compat,IZR_lt,p2; auto. }
 set (c := fun i => if Nat.ltb i 6 then c0 i else x i). assert (c6: forall i, (i<6)%nat -> c i = c0 i) by (intros i Hi; unfold c; now replace (Nat.ltb i 6) with true by (symmetry; now apply Nat.ltb_lt)). assert (c9: forall i, (6<=i)%nat -> c i = x i) by (intros i Hi; unfold c; now replace (Nat.ltb i 6) with false by (symmetry; now apply Nat.ltb_ge)).
 assert (Hc: forall i, (i<6)%nat -> dans (c i) (nth i (cP s) t0)) by (intros i Hi; rewrite c6 by auto; auto).
 assert (Hp: forall i, (i<3)%nat -> dans (x (6+i)%nat) (nth i (pa s) t0) /\ c (6+i)%nat = x (6+i)%nat) by (intros i Hi; split; [auto|apply c9; lia]).
 assert (Hx: forall i, (i<6)%nat -> x i = c i+som 6 (fun j => w j*Bij s i j)) by (intros i Hi; rewrite c6 by auto; auto).
 destruct (runp (dsb k) p_base o_base (cN k) 8 (ha k) (hb k) (cP s++map (tro (cD k)) (pa s))) as [[V0 w0]|] eqn:R0; [|discriminate].
 destruct (runp (dsp k) p_plein o_plein (cM k) 8 (ha k) (hb k) (boite (cL k) s++map (tro (cL k)) (pa s)++colo (cB s))) as [[V1 w1]|] eqn:R1; [|discriminate]. cbv zeta in E.
 set (S0 := fin (horl k) 0%bigZ) in *. set (sl := (pc0 n (horl k)-(tn S0-BigZ.abs (pc0 n (horl k))))%bigZ) in *. set (sh := (pc0 n (horl k)+(tn S0-BigZ.abs (pc0 n (horl k))))%bigZ) in *.
 destruct (BigZ.leb 0 sl) eqn:Es1; [|discriminate]. destruct (BigZ.ltb sh Un) eqn:Es2; [|discriminate]. cbn [andb negb] in E.
 (* premier calcul : le centre *)
 set (y0 := fun i (_:bool) => c i). destruct okB as [OB1 [OB2 OB3]].
 destruct (runp_ok X (dsb k) p_base o_base 9 (cN k) 8 (ha k) (hb k) _ V0 w0 y0 HX OB1 OB2 OB3 (Z.lt_le_incl _ _ Ea) Eb (len_X1 s LP Lpa (cD k)) (fun i t Hi => X1_ok X HX s c x LP Lpa Lr Hc Hp (cD k) y0 (fun _ _ _ => eq_refl) i t Hi) R0) as [BB [LV0 [LW0 [FV0 TV0]]]]. fold h in BB,FV0,TV0.
 (* second calcul : le centre, le point et les colonnes *)
 destruct okP as [OP1 [OP2 OP3]].
 destruct (runp_ok X (dsp k) p_plein o_plein 45 (cM k) 8 (ha k) (hb k) _ V1 w1 (xP c x (Bij s)) HX OP1 OP2 OP3 (Z.lt_le_incl _ _ Ea) Eb (len_X2 s LP Lpa LB Lr (cL k)) (fun i t Hi => X2_ok X HX s c x w LP Lpa LB Lr Hc Hp Hw Hx (cL k) i t Hi) R1) as [BP [LV1 [LW1 [FV1 TV1]]]]. fold h in BP,FV1,TV1.
 assert (Pc: par c x) by (repeat split; apply c9; lia).
 pose (f := fz h c x (Bij s)). pose (g := gz h c x (Bij s)). pose (d := dz h c x (Bij s)).
 pose proof (sol_f h c x (Bij s) h0 BP) as Sf. fold f in Sf. pose proof (sol_g h c x (Bij s) h0 BP) as Sg. fold g in Sg.
 assert (H00: -h<0<h) by lra.
 assert (f0: forall i, (i<9)%nat -> f 0 i = c i) by (intros i Hi; unfold f,fz; rewrite z00,xP_lt by auto; reflexivity). assert (g0: forall i, (i<9)%nat -> g 0 i = x i) by (intros i Hi; unfold g,gz; rewrite z00,xP_lt by auto; reflexivity).
 (* le centre du premier calcul est celui du second *)
 set (cz := fun t i => Y 9 p_base (oo o_base) h y0 (t/h) i false).
 assert (Scz: solB cz (-h) h) by (apply (sol_comp (fun t => Y 9 p_base (oo o_base) h y0 (t/h)) (-h) h false); now apply (sol_Y 9 p_base (oo o_base) opB ooB)).
 assert (cz0: forall i, (i<9)%nat -> cz 0 i = f 0 i). { intros i Hi. rewrite f0 by auto. unfold cz. replace (0/h) with 0 by (unfold Rdiv; ring). now rewrite Y0. }
 assert (Ecz: forall t, -h<t<h -> forall i, (i<9)%nat -> cz t i = f t i) by (apply (uniB cz f (-h) h 0 Scz Sf H00 cz0)).
 (* l'heure *)
 set (sg := val (horl k)/u1). pose proof (d_fin (horl k)) as DS. fold S0 in DS. fold sg in DS. pose proof (heure X HX (horl k)) as HL. cbv zeta in HL. fold S0 in HL.
 assert (Hsg: iz sl/u1<=sg<=iz sh/u1). { unfold sg. pose proof iu as I1. destruct HL as [HL1 HL2]. split; (apply Rmult_le_compat_r; [apply Rlt_le; exact I1|]); [exact HL1|exact HL2]. }
 assert (Sg01: 0<=sg<1). { rewrite BigZ.spec_leb in Es1. apply Z.leb_le in Es1. rewrite BigZ.spec_ltb in Es2. apply Z.ltb_lt in Es2. apply IZR_le in Es1. apply IZR_lt in Es2. change (IZR (zz 0%bigZ)) with 0 in Es1. change (IZR (zz sh)<iz Un) in Es2. rewrite Un_ok in Es2. pose proof iu as I1. split.
  - apply Rle_trans with (iz sl/u1); [|apply Hsg]. unfold Rdiv. apply Rmult_le_pos; [exact Es1|apply Rlt_le; exact I1]. - apply Rle_lt_trans with (iz sh/u1); [apply Hsg|]. apply Rmult_lt_reg_r with u1; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 set (T := h*sg). assert (Th: T/h = sg) by (unfold T; field; lra). assert (T0: 0<=T<h) by (unfold T; split; nra). assert (TI: -h<T<h) by lra. assert (As: Rabs sg<1) by (rewrite Rabs_right; lra).
 pose proof (repr_ok X HX s s' (ck k) (cL k) (evA (cD k) (cE k) S0 V0 w0) (evM (cL k) (tro (cL k) S0) V1 w1) (ns s) (f T) (g T) w (fun j => d j T)) as RR0.
 destruct RR0 as [F1 [F2 [F3 F4]]]; auto.
 - intros i Hi. unfold evA. rewrite nth_seq_map by auto. apply d_tro; auto. rewrite <- Ecz by (auto; lia). unfold cz. rewrite Th. unfold Gen2.Y. destruct (FV0 i false ltac:(lia)) as [G1 G2]. apply (valp_ok X HX (cD k) sg S0 (coef 9 p_base (oo o_base) h y0 i false) (cN k)); auto; try (apply BB; lia); intro M0; apply TV0; lia.
 - intros j Hj. unfold nl,evM. rewrite nth_seq_map by auto. now rewrite map_length,seq_length.
 - intros i j Hi Hj. unfold nt,nl,evM. rewrite nth_seq_map by auto. rewrite nth_seq_map by auto. unfold d,dz,zz_. rewrite Th. unfold Gen2.Y. assert (Q: (9+6*j+i<45)%nat) by lia. destruct (FV1 (9+6*j+i)%nat false Q) as [G1 G2]. apply (valp_ok X HX (cL k) sg (tro (cL k) S0) (coef 45 p_plein (oo o_plein) h (xP c x (Bij s)) (9+6*j+i)%nat false) (cM k)); auto; try (now apply d_tro); try (apply BP; exact Q); intro M0; apply TV1; exact Q.
 - intros i Hi. apply (dif h c x (Bij s) w h0 Pc Hx BP T TI i Hi).
 - intros i Hi. rewrite (par_cst g (-h) h Sg T 0 (6+i)%nat TI H00) by lia. rewrite g0 by lia. auto.
 - split; auto. split; auto. exists g,h,T. split; [exact T0|]. split; [exact Sg|]. split; [exact g0|exact F4]. Qed.
End Uv.
