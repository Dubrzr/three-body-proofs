(* Le bloc : couverture par des cases, et le calcul. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Compte Repere Pasok Depart Loc Locok1 Locok2 Locok3 Bloc1. Require Ham. Import ListNotations. Open Scope R_scope.
(* intervalle [a,b]/65536 comme polynome de degre un en X i *)
Definition nx (v:R) (a b:Z) := if Z.eqb a b then 0 else (2*(v*65536)-IZR (a+b))/IZR (b-a).
Lemma nx_b v a b : IZR a<=v*65536<=IZR b -> Rabs (nx v a b)<=1.
Proof. intros [H K]. unfold nx. destruct (Z.eqb_spec a b). rewrite Rabs_R0. lra. assert (D: (a<b)%Z). { assert (a<=b)%Z by (apply le_IZR; lra). lia. } assert (0<IZR (b-a)) by (apply IZR_lt; lia). apply Rabs_le. unfold Rdiv. split; apply Rmult_le_reg_r with (IZR (b-a)); auto; rewrite Rmult_assoc,Rinv_l by lra; rewrite ?plus_IZR,?minus_IZR; lra. Qed.
Section Iv.
Context {n:nat}. Variable X:nat->R.
Lemma iz_u17 z : iz (BigZ.shiftr (u16 z) 1) = IZR z/131072*u1.
Proof. assert (E: (zz (BigZ.shiftr (u16 z) 1)*2 = zz (u16 z))%Z). { rewrite BigZ.spec_shiftr. change (zz 1%bigZ) with 1%Z. rewrite Z.shiftr_div_pow2 by lia. change (2^1)%Z with 2%Z. assert (Q: exists k, zz (u16 z) = (k*2)%Z). { unfold u16. rewrite shl by (rewrite BigZ.spec_sub,P56; cbv; discriminate). rewrite BigZ.spec_of_Z,BigZ.spec_sub,P56. change (2^(56-zz 16%bigZ))%Z with (2^39*2)%Z. exists (z*2^39)%Z. ring. } destruct Q as [k ->]. now rewrite Z.div_mul. }
 apply (f_equal IZR) in E. rewrite mult_IZR in E. fold (iz (u16 z)) in E. rewrite iz_u16 in E. unfold Num.un in *. lra. Qed.
Lemma ivl_ok i v a b : (i<n)%nat -> IZR a<=v*65536<=IZR b -> X i = nx v a b -> dans X v (ivl n i a b).
Proof. intros Hi [H K] E. unfold ivl. eapply d_eq. apply (d_ll X). exact Hi. rewrite !iz_u17,E. pose proof u1p as U. unfold nx. destruct (Z.eqb_spec a b) as [->|D]. rewrite plus_IZR. replace (b-b)%Z with 0%Z by lia. assert (v*65536 = IZR b) by lra. replace v with (IZR b/65536) by lra. field. lra.
 assert (0<IZR (b-a)). { apply IZR_lt. assert (a<=b)%Z by (apply le_IZR; lra). lia. } rewrite plus_IZR. rewrite minus_IZR in *. field. lra. Qed.
End Iv.
Inductive af := Fe | Cu (d:nat) (g h:af).
Definition mil (a b:Z) := ((a+b)/2)%Z.
Definition cut (d:nat) (s:bool) (c:cf) := match d with
 | O => if s then Cf (los c) (mil (a0 c) (a1 c)) (a1 c) (e0 c) (e1 c) (g0 c) (g1 c) else Cf (los c) (a0 c) (mil (a0 c) (a1 c)) (e0 c) (e1 c) (g0 c) (g1 c)
 | S O => if s then Cf (los c) (a0 c) (a1 c) (mil (e0 c) (e1 c)) (e1 c) (g0 c) (g1 c) else Cf (los c) (a0 c) (a1 c) (e0 c) (mil (e0 c) (e1 c)) (g0 c) (g1 c)
 | _ => if s then Cf (los c) (a0 c) (a1 c) (e0 c) (e1 c) (mil (g0 c) (g1 c)) (g1 c) else Cf (los c) (a0 c) (a1 c) (e0 c) (e1 c) (g0 c) (mil (g0 c) (g1 c)) end.
Fixpoint pavf (f:cf->bool) (t:af) (c:cf) : bool := match t with Fe => f c | Cu d g h => pavf f g (cut d false c) && pavf f h (cut d true c) end.
Definition inb (c:cf) (al be z:R) := IZR (a0 c)<=al*65536<=IZR (a1 c) /\ IZR (e0 c)<=be*65536<=IZR (e1 c) /\ IZR (g0 c)<=z*65536<=IZR (g1 c).
Lemma pavf_ok f (Q:R->R->R->Prop) l : (forall c al be z, los c = l -> inb c al be z -> f c = true -> Q al be z) -> forall t c al be z, los c = l -> inb c al be z -> pavf f t c = true -> Q al be z.
Proof. intro H. induction t as [|d g IHg h IHh]; intros c al be z L [A [B C]] E; cbn [pavf] in E. now apply (H c); auto; repeat split.
 apply andb_true_iff in E as [E1 E2]. assert (T: forall a b v, IZR a<=v<=IZR b -> v<=IZR (mil a b) \/ IZR (mil a b)<=v) by (intros; lra).
 destruct d as [|[|d]]; [destruct (Rle_lt_dec (al*65536) (IZR (mil (a0 c) (a1 c))))|destruct (Rle_lt_dec (be*65536) (IZR (mil (e0 c) (e1 c))))|destruct (Rle_lt_dec (z*65536) (IZR (mil (g0 c) (g1 c))))].
 all: match type of E1 with pavf _ _ ?c1 = true => match type of E2 with pavf _ _ ?c2 = true => first [apply (IHg c1 al be z); [exact L|unfold inb; cbn [a0 a1 e0 e1 g0 g1 cut]; lra|exact E1]|apply (IHh c2 al be z); [exact L|unfold inb; cbn [a0 a1 e0 e1 g0 g1 cut]; lra|exact E2]] end end. Qed.
(* un etat normalise du bloc est dans un losange *)
Definition yv (l:nat) (al be:R) (j:nat) : R := match l,j with O,O => al | O,S O => be-al | O,_ => -be | S O,O => -be | S O,S O => al | S O,_ => be-al | _,O => be-al | _,S O => -be | _,_ => al end.
Lemma losange x : InN x -> exists l al be, (l<3)%nat /\ 0<=al<=s16 nRho /\ 0<=be<=s16 nRho /\ forall j, (j<3)%nat -> yy x j = yv l al be j.
Proof. intro I. pose proof (sy0 x (N_a x I)) as S. pose proof (N_y x I 0%nat ltac:(lia)) as H0. pose proof (N_y x I 1%nat ltac:(lia)) as H1. pose proof (N_y x I 2%nat ltac:(lia)) as H2. apply Rabs_le_between in H0,H1,H2. set (y0 := yy x 0) in *. set (y1 := yy x 1) in *. set (y2 := yy x 2) in *.
 assert (C: (0<=y0 /\ y2<=0) \/ (y0<=0 /\ 0<=y1) \/ (y1<=0 /\ 0<=y2)) by lra. destruct C as [C|[C|C]].
 - exists 0%nat,y0,(-y2). repeat split; try lia; try lra. intros j Hj. cas j 3%nat; try lia; cbn [yv]; fold y0 y1 y2; lra.
 - exists 1%nat,y1,(-y0). repeat split; try lia; try lra. intros j Hj. cas j 3%nat; try lia; cbn [yv]; fold y0 y1 y2; lra.
 - exists 2%nat,y2,(-y1). repeat split; try lia; try lra. intros j Hj. cas j 3%nat; try lia; cbn [yv]; fold y0 y1 y2; lra. Qed.
Definition Xc (c:cf) (al be z d e:R) (i:nat) : R := match i with 0 => nx al (a0 c) (a1 c) | 1 => nx be (e0 c) (e1 c) | 2 => nx z (g0 c) (g1 c) | 3 => nx d (-nZd) nZd | 4 => nx e 0%Z nE1 | _ => 0%R end%nat.
Lemma s16b v z : Rabs v<=s16 z -> IZR (-z)<=v*65536<=IZR z. Proof. intro H. apply Rabs_le_between in H. unfold s16 in H. rewrite opp_IZR. lra. Qed.
Lemma cell_X c al be x : inb c al be (zc x 2) -> InN x -> let X := Xc c al be (zc x 2) (zrd x) (x 8%nat) in (forall i, Rabs (X i)<=1) /\ dans X al (ivl 5 0 (a0 c) (a1 c)) /\ dans X be (ivl 5 1 (e0 c) (e1 c)) /\ dans X (zrd x) (ivl 5 3 (-nZd) nZd) /\ dans X (x 8%nat) (ivl 5 4 0 nE1).
Proof. intros [A [B C]] I X. pose proof (s16b _ _ (N_d x I)) as D. assert (E: IZR 0<=x 8%nat*65536<=IZR nE1). { pose proof (N_e x I) as E. unfold s16 in E. lra. }
 split. { intros i. unfold X. do 5 (destruct i as [|i]; [cbn [Xc]; now apply nx_b|]). cbn [Xc]. rewrite Rabs_R0. lra. }
 repeat split; apply ivl_ok; auto; lia. Qed.
Lemma yl_ok X l al be (ta tb:tm 5) : (forall i, Rabs (X i)<=1) -> (l<3)%nat -> dans X al ta -> dans X be tb -> Locok1.d3 X (yv l al be 0) (yv l al be 1) (yv l al be 2) (yl l ta tb).
Proof. intros HX Hl A B. cas l 3%nat; try lia; cbn [yv yl]; (split; [|split]); first [assumption|apply Poly2.d_su; assumption|apply (Locok2.mone X); assumption]. Qed.
Section Cal.
Variables (D kb:nat).
Lemma f1_ok l : forall c al be z, los c = l -> inb c al be z -> essf1 D kb c = true -> (l<3)%nat -> forall x, InN x -> (forall j, (j<3)%nat -> yy x j = yv l al be j) -> zc x 2 = z ->
 Rabs (dz3 x+rq qLa*zr3 x)<rq qLa*s16 nZs /\ Rabs (dzd x+rq qLa*zrd x)<rq qLa*s16 nZd /\ mA x<0 /\ Rabs (bb x-rq qBe)<1/10.
Proof. intros c al be z L IB E Hl x I Hy Ez. subst z. destruct (cell_X c al be x IB I) as [HX [A [B [C E1]]]]. unfold essf1 in E. eapply (face1_ok (Xc c al be (zc x 2) (zrd x) (x 8%nat)) HX D kb x); [exact I| | | | |exact E]; auto.
 - rewrite !Hy by lia. rewrite L. now apply yl_ok. - apply ivl_ok; auto. apply IB. Qed.
Lemma f2_ok l s : forall c al be z, los c = l -> inb c al be z -> essf2 D kb c s = true -> (l<3)%nat -> forall x, InN x -> (forall j, (j<3)%nat -> yy x j = yv l al be j) -> zc x 2 = s16 (if s then nZm else (-nZm)%Z) -> z = zc x 2 -> s16 nZs<Rabs (zr3 x).
Proof. intros c al be z L IB E Hl x I Hy Ez ->. destruct (cell_X c al be x IB I) as [HX [A [B [C E1]]]]. unfold essf2 in E. eapply (face2_ok (Xc c al be (zc x 2) (zrd x) (x 8%nat)) HX D kb x); [exact I| | | | |exact E]; auto.
 - rewrite !Hy by lia. rewrite L. now apply yl_ok. - rewrite Ez. apply Locok1.d_u16. Qed.
End Cal.
Definition f00 := Cu 2 (Cu 0 (Cu 1 (Fe) (Cu 0 (Cu 2 (Fe) (Fe)) (Fe))) (Cu 2 (Cu 1 (Cu 2 (Cu 0 (Fe) (Fe)) (Fe)) (Cu 2 (Cu 0 (Fe) (Fe)) (Fe))) (Cu 0 (Fe) (Cu 2 (Fe) (Fe))))) (Cu 0 (Cu 1 (Fe) (Cu 2 (Fe) (Fe))) (Cu 2 (Cu 0 (Fe) (Cu 0 (Fe) (Cu 1 (Fe) (Fe)))) (Cu 0 (Fe) (Cu 1 (Fe) (Fe))))).
Definition f01 := Fe.
Definition f02 := Cu 0 (Fe) (Cu 1 (Fe) (Fe)).
Definition f10 := Cu 2 (Cu 0 (Cu 2 (Cu 1 (Fe) (Fe)) (Fe)) (Cu 2 (Cu 2 (Cu 1 (Fe) (Fe)) (Fe)) (Cu 0 (Fe) (Cu 2 (Fe) (Fe))))) (Cu 0 (Cu 2 (Fe) (Cu 1 (Fe) (Cu 2 (Fe) (Cu 2 (Fe) (Cu 0 (Cu 1 (Fe) (Cu 1 (Fe) (Cu 2 (Fe) (Cu 0 (Fe) (Fe))))) (Cu 1 (Fe) (Fe))))))) (Cu 2 (Cu 0 (Fe) (Cu 2 (Fe) (Fe))) (Cu 1 (Fe) (Cu 0 (Cu 2 (Fe) (Cu 2 (Fe) (Fe))) (Fe))))).
Definition f11 := Fe.
Definition f12 := Fe.
Definition f20 := Cu 2 (Cu 1 (Cu 0 (Fe) (Fe)) (Cu 0 (Cu 2 (Cu 2 (Cu 1 (Fe) (Cu 0 (Fe) (Fe))) (Fe)) (Fe)) (Fe))) (Cu 1 (Cu 2 (Fe) (Cu 0 (Fe) (Fe))) (Cu 0 (Cu 2 (Cu 1 (Fe) (Cu 0 (Fe) (Fe))) (Cu 1 (Cu 2 (Fe) (Cu 0 (Fe) (Fe))) (Cu 2 (Fe) (Cu 0 (Cu 2 (Fe) (Cu 0 (Fe) (Fe))) (Cu 2 (Fe) (Cu 1 (Fe) (Fe))))))) (Cu 2 (Fe) (Cu 1 (Fe) (Cu 2 (Fe) (Cu 0 (Cu 2 (Fe) (Cu 1 (Fe) (Cu 2 (Fe) (Cu 0 (Fe) (Fe))))) (Cu 2 (Fe) (Cu 1 (Fe) (Cu 2 (Fe) (Cu 0 (Fe) (Fe))))))))))).
Definition f21 := Fe.
Definition f22 := Fe.
Definition cT (l:nat) := Cf l 0 nRho 0 nRho (-nZm) nZm. Definition cP (l:nat) (s:bool) := let z := if s then nZm else (-nZm)%Z in Cf l 0 nRho 0 nRho z z.
Definition D5 := 5%nat. Definition kb5 := 5%nat.
Definition fT (l:nat) := match l with O => f00 | S O => f10 | _ => f20 end. Definition fP (l:nat) (s:bool) := match l with O => if s then f02 else f01 | S O => if s then f12 else f11 | _ => if s then f22 else f21 end.
Definition cal1 l := pavf (essf1 D5 kb5) (fT l) (cT l). Definition cal2 l s := pavf (fun c => essf2 D5 kb5 c s) (fP l s) (cP l s).
Definition okl (l:nat) := cal1 l && (cal2 l false && cal2 l true).
Lemma ok0 : okl 0 = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma ok1 : okl 1 = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
Lemma ok2 : okl 2 = true. Proof. vm_cast_no_check (eq_refl true). Time Qed.
