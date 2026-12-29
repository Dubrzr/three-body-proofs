(* Justesse des calculs de Loc.v, troisieme partie : l'etat reconstruit, et le champ. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Compte Repere Pasok Depart Loc Locok1 Locok2. Require Ham. Import ListNotations. Open Scope R_scope.
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X). Notation val := (Poly.val X n). Notation d3 := (Locok1.d3 (n:=n) X).
Let d_ad := Poly2.d_ad X (n:=n). Let d_su := Poly2.d_su X (n:=n). Let d_sc := Poly2.d_sc X (n:=n). Let d_dot := Poly2.d_dot X HX (n:=n). Let d_elar := Poly2.d_elar X (n:=n). Let d_cst := Poly2.d_cst X (n:=n). Let d_00 := Poly2.d_00 X (n:=n). Let d_eq := Poly2.d_eq X (n:=n). Let d_fa := Poly2.d_fa X (n:=n).
Let d_un := Depart.d_un X (n:=n). Let d_mu := Locok1.d_mu X HX (n:=n). Let d_cm := Locok1.d_cm X HX (n:=n). Let d_crat := Locok1.d_crat X (n:=n). Let d_dot2 := Locok1.d_dot2 X HX (n:=n). Let d_dot3 := Locok1.d_dot3 X HX (n:=n). Let d_sc' := Locok1.d_sc' X (n:=n). Let mone := Locok2.mone X (n:=n).
Lemma d_demi : dans (/2) (cst (BigZ.shiftr Un 1)).
Proof. eapply d_eq; [apply d_cst|]. pose proof u1p as U. assert (E: (zz (BigZ.shiftr Un 1)*2 = zz Un)%Z). { rewrite BigZ.spec_shiftr. change (zz Un) with (2^56)%Z. reflexivity. } apply (f_equal IZR) in E. rewrite mult_IZR in E. fold (iz Un) in E. rewrite Un_ok in E. replace (iz (BigZ.shiftr Un 1)) with (u1/2) by lra. field. lra. Qed.
Lemma loc_ok D kb y1 y2 y3 z3 zt e b zd ty tz3 tzt te tz ta tb bm del : y1+y2+y3 = 0 -> d3 y1 y2 y3 ty -> dans z3 tz3 -> dans zt tzt -> dans e te -> loc D kb ty tz3 tzt te = Some (tz,ta,tb,bm,del) ->
 zd*(1+rq qNB*y3/2+rq qNC*z3) = zt-rq qNA*((y1-y2)*y3)-rq qNB*((y1-y2)*z3)/2+rq qND*(e*(y1-y2)) ->
 let z1 := (zd-z3)/2 in let z2 := -(zd+z3)/2 in let o1 := rq qOp*y1+rq qOm*z1 in let o2 := rq qOp*y2+rq qOm*z2 in let o3 := rq qOp*y3+rq qOm*z3 in
 Rabs (b-rq qBe)<=1/8 -> Ham.Kh (1+(y1+z1)) (b+o1) (1+(y2+z2)) (b+o2) (1+(y3+z3)) (b+o3) e = 0 ->
 d3 z1 z2 z3 tz /\ d3 (1+(y1+z1)) (1+(y2+z2)) (1+(y3+z3)) ta /\ 0<=iz del /\ exists bv, d3 (bv+o1) (bv+o2) (bv+o3) tb /\ dans bv bm /\ Rabs (b-bv)*u1<=iz del.
Proof. intros Sy Hy H3 Ht He E Ez z1 z2 o1 o2 o3 Hb HK. unfold loc in E. destruct ty as [[t1 t2] t3]. destruct Hy as [Y1 [Y2 Y3]].
 match type of E with context[match ?q with _ => _ end] => destruct q as [id|] eqn:Eid; [|discriminate] end.
 assert (Hd: dans (1+rq qNB*y3/2+rq qNC*z3) (tad un (tdot D [t3;tz3] [cm D (1%Z,2%Z) (crat qNB);crat qNC]))). { eapply d_eq. apply d_ad. exact d_un. apply d_dot2; [exact Y3|exact H3| |]. apply d_cm. reflexivity. apply d_crat. reflexivity. apply d_crat. reflexivity. unfold rq at 1. cbn [fst snd]. field. }
 destruct (Locok1.invD_ok X HX D _ _ _ Hd Eid) as [Nz Hid]. clear Eid. cbv zeta in E.
 set (num := tad tzt (tdot D [cm D qNA (tsu t1 t2);cm D qNB (tsu t1 t2);cm D qND te] [tsc (-1) t3;cm D ((-1)%Z,2%Z) tz3;tsu t1 t2])) in *.
 assert (Hn: dans (zt-rq qNA*((y1-y2)*y3)-rq qNB*((y1-y2)*z3)/2+rq qND*(e*(y1-y2))) num). { eapply d_eq. apply d_ad. exact Ht. apply d_dot3. apply d_cm. reflexivity. apply d_su; eassumption. apply d_cm. reflexivity. apply d_su; eassumption. apply d_cm. reflexivity. exact He. apply mone. exact Y3. apply d_cm. reflexivity. exact H3. apply d_su; eassumption. replace (rq ((-1)%Z,2%Z)) with (-(1/2)) by (unfold rq; cbn [fst snd]; lra). field. }
 clearbody num. set (de := 1+rq qNB*y3/2+rq qNC*z3) in *. clearbody de. assert (Hzd: dans zd (mu D num id)). { eapply d_eq. apply d_mu; eassumption. rewrite <- Ez. field. exact Nz. } set (tzd := mu D num id) in *. clearbody tzd.
 assert (Z1: dans z1 (mu D (cst (BigZ.shiftr Un 1)) (tsu tzd tz3))). { eapply d_eq. apply d_mu. apply d_demi. apply d_su; eassumption. unfold z1. field. }
 assert (Z2: dans z2 (mu D (cst (BigZ.shiftr Un 1)) (tsc (-1) (tad tzd tz3)))). { eapply d_eq. apply d_mu. apply d_demi. apply mone. apply d_ad; eassumption. unfold z2. field. }
 set (tz1 := mu D (cst (BigZ.shiftr Un 1)) (tsu tzd tz3)) in *. set (tz2 := mu D (cst (BigZ.shiftr Un 1)) (tsc (-1) (tad tzd tz3))) in *. clearbody tz1 tz2. cbn [z3w] in E.
 assert (Go: forall y z a b, dans y a -> dans z b -> dans (rq qOp*y+rq qOm*z) (tdot D [a;b] [crat qOp;crat qOm])). { intros y z a b' Ha Hb'. eapply d_eq. apply d_dot2. exact Ha. exact Hb'. apply d_crat; reflexivity. apply d_crat; reflexivity. ring. }
 set (ta' := (tad un (tad t1 tz1),tad un (tad t2 tz2),tad un (tad t3 tz3))) in *. set (to' := (tdot D [t1;tz1] [crat qOp;crat qOm],tdot D [t2;tz2] [crat qOp;crat qOm],tdot D [t3;tz3] [crat qOp;crat qOm])) in *.
 assert (HA: d3 (1+(y1+z1)) (1+(y2+z2)) (1+(y3+z3)) ta'). { unfold ta'. split; [|split]; (apply d_ad; [exact d_un|apply d_ad; assumption]). }
 assert (HO: d3 o1 o2 o3 to'). { unfold to'. split; [|split]; apply Go; assumption. } clearbody ta' to'.
 destruct (bmoy D kb ta' to' te) as [[bm' del']|] eqn:Ebm; [|discriminate]. injection E as <- <- <- <- <-.
 destruct (bmoy_ok X HX D kb _ _ _ _ _ _ _ _ _ _ _ _ _ HA HO He Ebm Hb HK) as [[bv [B1 B2]] B3]. split; [split; [|split]; assumption|]. split; [exact HA|]. split; [exact B3|]. exists bv. split; [|split; assumption]. now apply (Locok2.ajb_ok X). Qed.
(* evaluation d'un programme sans derivee *)
Lemma opT_ok D len o E (e:env R) : okop len o -> (forall i s, (i<len)%nat -> dans (e i s) (nth i E t0)) -> forall s, dans (opR o e s) (opT D o E).
Proof. intros O H s. destruct o; cbn [okop opT] in *; unfold opR; cbn [opA]; [apply d_ad|apply d_su|apply d_mu|apply d_mu|apply d_mu|apply d_fa]; apply H; tauto. Qed.
Lemma evT_ok D p : forall len E (e:env R), okp len p -> (forall i s, (i<len)%nat -> dans (e i s) (nth i E t0)) -> forall i s, (i<length p+len)%nat -> dans (evR p e i s) (nth i (evT D p E) t0).
Proof. induction p as [|o p IH]; intros len E e O H i s Hi; cbn [evT length] in *. now apply H. destruct O as [O1 O2]. unfold evR. cbn [ev]. apply (IH (S len)); auto. 2:lia. intros [|j] s' Hj; cbn [nth cs]. now apply (opT_ok D len). apply H. lia. Qed.
Lemma nth_mp {A B} (f:A->B) l d d' : forall i, (i<length l)%nat -> nth i (map f l) d = f (nth i l d').
Proof. induction l as [|a l IH]; intros [|i] H; cbn [length map nth] in *; try lia; auto. apply IH. lia. Qed.
Lemma sorties_ok D p outs L (e:env R) i : okp 9 p -> (forall j s, (j<9)%nat -> dans (e j s) (nth j L t0)) -> (i<length outs)%nat -> (nth i outs 0%nat<length p+9)%nat -> dans (evR p e (nth i outs 0%nat) false) (nth i (map (fun o => nth o (evT D p L) t0) outs) t0).
Proof. intros O H Hi Hj. rewrite (nth_mp _ outs t0 0%nat) by exact Hi. now apply (evT_ok D p 9%nat). Qed.
Lemma champR1 (z:env R) i : champ p_base (oo o_base) z i false = evR p_base z (nth i o_base 0%nat) false.
Proof. unfold champ,oo. reflexivity. Qed.
Lemma champR2 (x:vec) i : (i<9)%nat -> champ p_base (oo o_base) (fun k _ => x k) i false = F x i.
Proof. intro H. rewrite champ_base by exact H. apply F_ext. intros; reflexivity. Qed.
Lemma champR (x:vec) i : (i<9)%nat -> evR p_base (fun k _ => x k) (nth i o_base 0%nat) false = F x i.
Proof. intro H. rewrite <- champR1. now apply champR2. Qed.
Lemma lob : length o_base = 9%nat. Proof. reflexivity. Qed.
Local Opaque p_base o_base.
Lemma champT_ok D L (x:vec) : (forall i, (i<9)%nat -> dans (x i) (nth i L t0)) -> forall i, (i<9)%nat -> dans (F x i) (nth i (champT D L) t0).
Proof. intros H i Hi. rewrite <- champR by exact Hi. unfold champT. cbv zeta. apply sorties_ok. apply opB. intros j s Hj. now apply H. now rewrite lob. apply (ooB i Hi). Qed.
End Uv.
