(* Justesse des calculs de Loc.v, deuxieme partie : l'energie K, et la moyenne des b comme solution de K = 0. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Compte Repere Pasok Depart Loc Locok1. Require Ham. Import ListNotations. Open Scope R_scope.
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X). Notation val := (Poly.val X n). Notation d3 := (Locok1.d3 (n:=n) X).
Let d_ad := Poly2.d_ad X (n:=n). Let d_su := Poly2.d_su X (n:=n). Let d_sc := Poly2.d_sc X (n:=n). Let d_dot := Poly2.d_dot X HX (n:=n). Let d_tro := Poly2.d_tro X HX (n:=n). Let d_elar := Poly2.d_elar X (n:=n). Let d_cst := Poly2.d_cst X (n:=n). Let d_00 := Poly2.d_00 X (n:=n). Let d_fin := Poly2.d_fin X (n:=n). Let d_eq := Poly2.d_eq X (n:=n).
Let d_un := Depart.d_un X (n:=n). Let ma_ok := Pasok.ma_ok X HX (n:=n). Let d_exact := Depart.d_exact X (n:=n). Let d_mu := Locok1.d_mu X HX (n:=n). Let d_cm := Locok1.d_cm X HX (n:=n). Let d_crat := Locok1.d_crat X (n:=n). Let d_dot2 := Locok1.d_dot2 X HX (n:=n). Let d_dot3 := Locok1.d_dot3 X HX (n:=n). Let d_sc' := Locok1.d_sc' X (n:=n). Let sup_ok := Locok1.sup_ok X HX (n:=n).
Lemma rrr_ok D a1 a2 a3 t : d3 a1 a2 a3 t -> d3 (a2*a2+a3*a3) (a1*a1+a3*a3) (a1*a1+a2*a2) (fst (rrr D t)) /\ dans (a1*a1+a2*a2+a3*a3) (snd (rrr D t)).
Proof. destruct t as [[x y] z]. intros [H1 [H2 H3]]. unfold rrr. cbn [fst snd]. split; [split; [|split]|]; repeat apply d_ad; now apply d_mu. Qed.
Lemma mone x a : dans x a -> dans (-x) (tsc (-1) a). Proof. intro H. eapply d_sc'; [exact H|]. change (iz (-1)%bigZ) with (-1). ring. Qed.
Lemma mmm_ok D a1 a2 a3 b1 b2 b3 t u : d3 a1 a2 a3 t -> d3 b1 b2 b3 u -> d3 (a3*b2-a2*b3) (a1*b3-a3*b1) (a2*b1-a1*b2) (mmm D t u).
Proof. destruct t as [[x y] z]. destruct u as [[x' y'] z']. intros [H1 [H2 H3]] [K1 [K2 K3]]. unfold mmm. split; [|split].
 - eapply d_eq. apply d_dot2; [exact H3|apply mone,H2|exact K2|exact K3]. ring.
 - eapply d_eq. apply d_dot2; [exact H1|apply mone,H3|exact K3|exact K1]. ring.
 - eapply d_eq. apply d_dot2; [exact H2|apply mone,H1|exact K1|exact K2]. ring. Qed.
Lemma Kt_ok D r1 r2 r3 s m1 m2 m3 b1 b2 b3 e tr ts tm_ tb te : d3 r1 r2 r3 tr -> dans s ts -> d3 m1 m2 m3 tm_ -> d3 b1 b2 b3 tb -> dans e te ->
 dans (r1*(s*b1*b1+m1*m1)+r2*(s*b2*b2+m2*m2)+r3*(s*b3*b3+m3*m3)-8*(r1*r2+r2*r3+r3*r1)+8*e*r1*r2*r3) (Kt D tr ts tm_ tb te).
Proof. destruct tr as [[x1 x2] x3]. destruct tm_ as [[y1 y2] y3]. destruct tb as [[z1 z2] z3]. intros [R1 [R2 R3]] S [M1 [M2 M3]] [B1 [B2 B3]] E. unfold Kt.
 assert (G: forall b m tb tm, dans b tb -> dans m tm -> dans (s*b*b+m*m) (tdot D [mu D ts tb;tm] [tb;tm])). { intros b m tb tm Hb Hm. apply d_dot2; auto. }
 eapply d_eq. apply d_ad. apply d_dot3; [exact R1|exact R2|exact R3|apply G|apply G|apply G]; eassumption. apply d_ad. eapply d_sc'; [apply d_ad; [apply d_mu; [exact R1|exact R2]|apply d_mu; [exact R3|apply d_ad; [exact R1|exact R2]]]|reflexivity]. eapply d_sc'; [apply d_mu; [exact E|apply d_mu; [apply d_mu; [exact R1|exact R2]|exact R3]]|reflexivity].
 change (iz (-8)%bigZ) with (-8). change (iz 8%bigZ) with 8. ring. Qed.
Lemma ajb_ok b o1 o2 o3 tb t : dans b tb -> d3 o1 o2 o3 t -> d3 (b+o1) (b+o2) (b+o3) (ajb tb t).
Proof. destruct t as [[x y] z]. intros B [H1 [H2 H3]]. unfold ajb,Loc.m3. split; [|split]; now apply d_ad. Qed.
Definition ex_ (t:tm n) := coh t /\ er t = 0%bigZ.
Lemma ex_e0 t : coh t -> ex_ (t_e0 t). Proof. intros [A B]. split; [split; auto|reflexivity]. Qed.
Lemma itb_ex D k a r s o e : forall bm, ex_ bm -> ex_ (itb D k a r s o e bm).
Proof. induction k as [|k IH]; intros bm H; cbn [itb]; auto. apply IH. apply ex_e0. apply fin_coh. Qed.
Lemma bmoy_ok D kb a o e a1 a2 a3 o1 o2 o3 ev b bm del : d3 a1 a2 a3 a -> d3 o1 o2 o3 o -> dans ev e -> bmoy D kb a o e = Some (bm,del) -> Rabs (b-rq qBe)<=1/8 ->
 Ham.Kh a1 (b+o1) a2 (b+o2) a3 (b+o3) ev = 0 -> (exists bv, dans bv bm /\ Rabs (b-bv)*u1<=iz del) /\ 0<=iz del.
Proof. intros Ha Ho He E Hb HK. unfold bmoy in E. destruct (rrr D a) as [r s] eqn:Er. destruct (rrr_ok D _ _ _ _ Ha) as [Hr Hs]. rewrite Er in Hr,Hs. cbn [fst snd] in Hr,Hs.
 set (bm0 := itb D kb (Loc.m3 t_e0 a) (Loc.m3 t_e0 r) (t_e0 s) (Loc.m3 t_e0 o) (t_e0 e) (t_e0 (crat qBe))) in *.
 assert (Xb: ex_ bm0). { apply itb_ex. apply ex_e0. apply (d_crat qBe). reflexivity. } clearbody bm0. destruct Xb as [Cb Eb]. pose proof (d_exact bm0 Cb Eb) as Db. set (bv := val (co bm0)/u1) in *.
 cbv zeta in E. pose proof (ajb_ok _ _ _ _ _ _ Db Ho) as Hbb. set (bb := ajb bm0 o) in *. clearbody bb. pose proof (mmm_ok D _ _ _ _ _ _ _ _ Ha Hbb) as Hm. set (mm := mmm D a bb) in *. clearbody mm.
 pose proof (Kt_ok D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr Hs Hm Hbb He) as HKt. pose proof (ma_ok _ _ HKt) as Hres. set (res := ma (Kt D r s mm bb e)) in *. clearbody res. clear HKt.
 destruct a as [[ta1 ta2] ta3]. destruct r as [[tr1 tr2] tr3]. destruct mm as [[tm1 tm2] tm3]. destruct bb as [[tb1 tb2] tb3]. destruct Ha as [A1 [A2 A3]]. destruct Hr as [R1 [R2 R3]]. destruct Hm as [M1 [M2 M3]]. destruct Hbb as [B1 [B2 B3]].
 set (r1 := a2*a2+a3*a3) in *. set (r2 := a1*a1+a3*a3) in *. set (r3 := a1*a1+a2*a2) in *. set (sv := a1*a1+a2*a2+a3*a3) in *. set (m1 := a3*(bv+o2)-a2*(bv+o3)) in *. set (m2 := a1*(bv+o3)-a3*(bv+o1)) in *. set (m3 := a2*(bv+o1)-a1*(bv+o2)) in *.
 pose proof (d_su _ _ _ _ A3 A2) as N1. pose proof (d_su _ _ _ _ A1 A3) as N2. pose proof (d_su _ _ _ _ A2 A1) as N3. set (n1 := tsu ta3 ta2) in *. set (n2 := tsu ta1 ta3) in *. set (n3 := tsu ta2 ta1) in *. clearbody n1 n2 n3.
 set (L := tsc 2 (tdot D [tr1;tr2;tr3] [tdot D [s;tm1] [tb1;n1];tdot D [s;tm2] [tb2;n2];tdot D [s;tm3] [tb3;n3]])) in *.
 assert (HL: dans (2*(r1*(sv*(bv+o1)+m1*(a3-a2))+r2*(sv*(bv+o2)+m2*(a1-a3))+r3*(sv*(bv+o3)+m3*(a2-a1)))) L). { unfold L. eapply d_sc'; [|reflexivity]. apply d_dot3; auto; apply d_dot2; auto. }
 set (C2 := tdot D [tr1;tr2;tr3] [tad s (mu D n1 n1);tad s (mu D n2 n2);tad s (mu D n3 n3)]) in *.
 assert (HC: dans (r1*(sv+(a3-a2)*(a3-a2))+r2*(sv+(a1-a3)*(a1-a3))+r3*(sv+(a2-a1)*(a2-a1))) C2). { unfold C2. apply d_dot3; auto; apply d_ad; auto; apply d_mu; auto. }
 pose proof (sup_ok _ _ HL) as SL. pose proof (ma_ok _ _ HC) as SC. set (Lv := 2*(r1*(sv*(bv+o1)+m1*(a3-a2))+r2*(sv*(bv+o2)+m2*(a1-a3))+r3*(sv*(bv+o3)+m3*(a2-a1)))) in *. set (Cv := r1*(sv+(a3-a2)*(a3-a2))+r2*(sv+(a1-a3)*(a1-a3))+r3*(sv+(a2-a1)*(a2-a1))) in *.
 clearbody L C2. set (pe := (-sup L-(BigZ.shiftr (ma C2) 2+1))%bigZ) in *.
 pose proof (ma_ok _ _ (d_su _ _ _ _ Db (d_crat qBe eq_refl))) as Hdb. set (db := ma (tsu bm0 (crat qBe))) in *. clearbody db.
 destruct (BigZ.ltb 0 pe) eqn:T1; [|discriminate]. destruct (BigZ.ltb (8*db) Un) eqn:T2; [|discriminate]. cbn [andb] in E. injection E as <- <-. apply zlt in T1,T2. rewrite zmul,Un_ok in T2. change (iz 8%bigZ) with 8 in T2. change (iz 0%bigZ) with 0 in T1.
 pose proof u1p as U. assert (Hd: Rabs (b-bv)<=1/4). { assert (Rabs (bv-rq qBe)<1/8) by (apply Rmult_lt_reg_r with u1; auto; lra). replace (b-bv) with ((b-rq qBe)-(bv-rq qBe)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. }
 assert (Hpe: iz pe<=-Lv*u1-Rabs Cv*u1/4). { unfold pe. rewrite zsub,zopp,zadd. pose proof (BigZ.spec_shiftr (ma C2) 2) as Q. rewrite Z.shiftr_div_pow2 in Q by discriminate. change (2^zz 2%bigZ)%Z with 4%Z in Q. pose proof (div_bas (zz (ma C2)) 4 ltac:(lia)) as [_ K]. rewrite <- Q in K. change (iz 1%bigZ) with 1. lra. }
 set (d := b-bv) in *. assert (Hq: d*(Lv+d*Cv) = -(r1*(sv*(bv+o1)*(bv+o1)+m1*m1)+r2*(sv*(bv+o2)*(bv+o2)+m2*m2)+r3*(sv*(bv+o3)*(bv+o3)+m3*m3)-8*(r1*r2+r2*r3+r3*r1)+8*ev*r1*r2*r3)).
 { match goal with |- _ = -?K0 => cut (Ham.Kh a1 (b+o1) a2 (b+o2) a3 (b+o3) ev = K0+d*(Lv+d*Cv)) end. rewrite HK. intro Q. lra. replace b with (bv+d) by (unfold d; ring). clearbody d. unfold Lv,Cv,m1,m2,m3,r1,r2,r3,sv. Ham.hd. ring. }
 match type of Hq with _ = -?K0 => set (ro := K0) in * end.
 assert (Hneg: Lv+d*Cv<=-(iz pe/u1)). { assert (d*Cv<=Rabs Cv/4). { eapply Rle_trans; [apply Rle_abs|]. rewrite Rabs_mult. pose proof (Rabs_pos Cv). nra. } apply Rmult_le_reg_r with u1; auto. replace (-(iz pe/u1)*u1) with (-iz pe) by (field; lra). nra. }
 assert (Hdp: Rabs d*iz pe<=iz res). { apply Rle_trans with (Rabs d*Rabs (Lv+d*Cv)*u1). { rewrite Rmult_assoc. apply Rmult_le_compat_l. apply Rabs_pos. rewrite Rabs_left1. 2:{ assert (0<iz pe/u1) by (apply Rdiv_lt_0_compat; lra). lra. } apply Rmult_le_reg_r with (/u1). now apply Rinv_0_lt_compat. rewrite Rmult_assoc,Rinv_r by lra. unfold Rdiv in Hneg. lra. } rewrite <- Rabs_mult,Hq,Rabs_Ropp. exact Hres. }
 assert (Z1: (0<zz pe)%Z) by (apply lt_IZR; exact T1). assert (Z2: iz (BigZ.shiftl res P/pe+1)%bigZ>=iz res*u1/iz pe). { rewrite zadd,BigZ.spec_div. change (iz 1%bigZ) with 1. rewrite shl by (rewrite P56; discriminate). pose proof (div_bas (zz res*2^zz P) (zz pe) Z1) as [_ K]. rewrite mult_IZR in K. unfold Num.un. lra. }
 assert (Z3: Rabs d*u1<=iz res*u1/iz pe). { apply Rmult_le_reg_r with (iz pe); auto. replace (iz res*u1/iz pe*iz pe) with (iz res*u1) by (field; lra). nra. }
 assert (Z4: Rabs d*u1<=iz (BigZ.shiftl res P/pe+1)%bigZ) by lra. split. exists bv. split; auto. eapply Rle_trans; [|exact Z4]. apply Rmult_le_pos; [apply Rabs_pos|lra]. Qed.
End Uv.
