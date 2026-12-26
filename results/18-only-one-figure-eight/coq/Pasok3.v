(* Justesse d'un pas : enonce complet. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Zeros Compte Val Point2 Repere Pasok Pasok2. Import ListNotations. Open Scope R_scope.
Lemma nth_seq_map {A} (f:nat->A) n i z : (i<n)%nat -> nth i (map f (seq 0 n)) z = f i.
Proof. intro H. rewrite (nth_indep _ z (f 0%nat)) by (rewrite map_length,seq_length; auto). rewrite (map_nth f). now rewrite seq_nth. Qed.
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X). Notation val := (Poly.val X n).
Let d_ad := Poly2.d_ad X (n:=n). Let d_su := Poly2.d_su X (n:=n). Let d_sc := Poly2.d_sc X (n:=n). Let d_dot := Poly2.d_dot X HX (n:=n). Let d_tro := Poly2.d_tro X HX (n:=n). Let d_elar := Poly2.d_elar X (n:=n). Let d_cst := Poly2.d_cst X (n:=n). Let d_00 := Poly2.d_00 X (n:=n). Let d_fin := Poly2.d_fin X (n:=n). Let d_tdv := Poly2.d_tdv X HX (n:=n). Let d_eq := Poly2.d_eq X (n:=n). Let dans_n := Poly2.dans_n X HX (n:=n). Let dans_e := Poly2.dans_e X (n:=n).
Definition trajet (s s':etat n) (k:nat) (x:vec) := exists f B T, 0<=T<B /\ solB f (-B) B /\ (forall i, (i<9)%nat -> f 0 i = x i) /\ (forall q, (q<3)%nat -> avance (nq q (ns s)) (nq q (ns s')) (fun t => f t (2*q)%nat) 0 T /\ forall u, 0<=u<=T -> Rabs (f u (2*q)%nat)<=64) /\ point X s' (Sl (2^k) (f T)).
Theorem pas_ok s k s' x : formeE s -> point X s x -> pas s k = Some s' -> formeE s' /\ vt s' = vt s /\ trajet s s' (ck k) x.
Proof. intros [LP [Lpa [LB [Lr Ln]]]] [c0 [w [Hc0 [Hw [Hx0 Hp0]]]]] E. pose proof u1p as U1. unfold pas in E.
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
 destruct (compter V1 w1 sl sh (ns s)) as [n'|] eqn:Ec; [|discriminate].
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
 destruct (compter_ok X HX V1 w1 sl sh (ns s) n' (fun q => coef 45 p_plein (oo o_plein) h (xP c x (Bij s)) (2*q)%nat true) (cM k) sg) as [Ln' [Sg01 Cz]]; auto.
 { intros q Hq. assert (Q: (2*q<45)%nat) by lia. split. apply BP; auto. split. apply (FV1 (2*q)%nat true Q). intro M. apply (TV1 (2*q)%nat true M Q). }
 set (T := h*sg). assert (Th: T/h = sg) by (unfold T; field; lra). assert (T0: 0<=T<h) by (unfold T; split; nra). assert (TI: -h<T<h) by lra. assert (As: Rabs sg<1) by (rewrite Rabs_right; lra).
 pose proof (repr_ok X HX s s' (ck k) (cL k) (evA (cD k) (cE k) S0 V0 w0) (evM (cL k) (tro (cL k) S0) V1 w1) n' (f T) (g T) w (fun j => d j T)) as RR0.
 destruct RR0 as [F1 [F2 [F3 F4]]]; auto.
 - intros i Hi. unfold evA. rewrite nth_seq_map by auto. apply d_tro; auto. rewrite <- Ecz by (auto; lia). unfold cz. rewrite Th. unfold Gen2.Y. destruct (FV0 i false ltac:(lia)) as [G1 G2]. apply (valp_ok X HX (cD k) sg S0 (coef 9 p_base (oo o_base) h y0 i false) (cN k)); auto; try (apply BB; lia); intro M0; apply TV0; lia.
 - intros j Hj. unfold nl,evM. rewrite nth_seq_map by auto. now rewrite map_length,seq_length.
 - intros i j Hi Hj. unfold nt,nl,evM. rewrite nth_seq_map by auto. rewrite nth_seq_map by auto. unfold d,dz,zz_. rewrite Th. unfold Gen2.Y. assert (Q: (9+6*j+i<45)%nat) by lia. destruct (FV1 (9+6*j+i)%nat false Q) as [G1 G2]. apply (valp_ok X HX (cL k) sg (tro (cL k) S0) (coef 45 p_plein (oo o_plein) h (xP c x (Bij s)) (9+6*j+i)%nat false) (cM k)); auto; try (now apply d_tro); try (apply BP; exact Q); intro M0; apply TV1; exact Q.
 - intros i Hi. apply (dif h c x (Bij s) w h0 Pc Hx BP T TI i Hi).
 - intros i Hi. rewrite (par_cst g (-h) h Sg T 0 (6+i)%nat TI H00) by lia. rewrite g0 by lia. auto.
 - split; auto. split; auto. exists g,h,T. split; [exact T0|]. split; [exact Sg|]. split; [exact g0|]. split; [|exact F4]. intros q Hq. destruct (Cz q Hq) as [Cz1 Cz2]. split.
   + rewrite F2. replace 0 with (h*0) by ring. unfold T. pose proof (av_affine _ _ _ 0 sg h h0 Cz1) as Q. eapply av_ext; [| |exact Q]; [nra|]. intros t Ht. reflexivity.
   + intros u Hu. change (g u (2*q)%nat) with (PSeries (coef 45 p_plein (oo o_plein) h (xP c x (Bij s)) (2*q)%nat true) (u/h)). apply Cz2. split. apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto]. rewrite <- Th. unfold Rdiv. apply Rmult_le_compat_r; [apply Rlt_le,Rinv_0_lt_compat; auto|lra]. Qed.
End Uv.
