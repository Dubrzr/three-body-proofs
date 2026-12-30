(* Depart et bilan d'un lien : theoreme. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk.
Import ListNotations. Open Scope R_scope.
Definition bienb (F:repere) := Nat.eqb (length (rc F)) 4 && Nat.eqb (length (rB F)) 4 && forallb (fun c => Nat.eqb (length c) 4) (rB F).
Definition cC F i := nth i (rc F) 0%bigZ.
Definition cB F j i := nth i (nth j (rB F) []) 0%bigZ.
Definition pt F (x:nat->R) i := vr (cC F i)+(x 0%nat*vr (cB F 0 i)+x 1%nat*vr (cB F 1 i)+x 2%nat*vr (cB F 2 i)+x 3%nat*vr (cB F 3 i)).
Definition etat0 I w F x := [w; ee w; aa I w; pt F x 0; pt F x 1; pt F x 2; pt F x 3; rr (pt F x 0-aa I w) (pt F x 1); rr (pt F x 0+aa I w) (pt F x 1)].
Lemma bien_ok F : bienb F = true -> length (rc F) = 4%nat /\ length (rB F) = 4%nat /\ forall j, (j<4)%nat -> length (nth j (rB F) []) = 4%nat.
Proof. unfold bienb. intro H. apply andb_prop in H. destruct H as [H H3]. apply andb_prop in H. destruct H as [H1 H2]. apply Nat.eqb_eq in H1,H2. split; auto. split; auto. intros j Hj. rewrite forallb_forall in H3. apply Nat.eqb_eq. apply H3. apply nth_In. lia. Qed.
Lemma pt_sub F j x x' i : (j<4)%nat -> (forall k, (k<4)%nat -> k<>j -> x k = x' k) -> pt F x i-pt F x' i = (x j-x' j)*vr (cB F j i).
Proof. intros Hj H. unfold pt. destruct j as [|[|[|[|j]]]]; try lia; rewrite <- ?(H 0%nat),<- ?(H 1%nat),<- ?(H 2%nat),<- ?(H 3%nat) by lia; ring. Qed.
Lemma vr_abs m : Rabs (vr m)*u56 = Rabs (IZR (zz m)). Proof. unfold vr,Rdiv. pose proof u0. rewrite Rabs_mult,(Rabs_right (/u56)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). field. lra. Qed.
Section KB.
Variable kb:BigZ.t. Hypothesis HK:(0<=zz kb)%Z. Notation ro := (rho kb). Notation gr := (gr kb). Notation depart := (depart kb). Notation boite := (boite kb).
Lemma terme1 x m : -ro<=x<=ro -> Rabs (x*vr m)*u56<=ro*Rabs (IZR (zz m)).
Proof. intro H. rewrite Rabs_mult,Rmult_assoc,vr_abs. apply Rmult_le_compat_r. apply Rabs_pos. apply Rabs_le. lra. Qed.
Lemma gr_ok F x i : length (rB F) = 4%nat -> boite 4 x -> inb (pt F x i) (gr F i).
Proof. intros L B. unfold Lien.gr,lig. apply (mk_ok P Sc HS HP). fold u56. unfold cC,cB,pt. destruct F as [c B0]. cbn [rc rB] in *. destruct B0 as [|b0 [|b1 [|b2 [|b3 [|b4 B0]]]]]; try discriminate. unfold cC,cB. cbn [rc rB nth map fold_right].
 eapply Rle_trans; [|apply (ro_sh kb HK)]. rewrite !BigZ.spec_add,!BigZ.spec_abs,!plus_IZR,!abs_IZR. change (zz 0%bigZ) with 0%Z. set (V:=vr (nth i c 0%bigZ)).
 assert (E: V*u56 = IZR (zz (nth i c 0%bigZ))) by (unfold V,vr; pose proof u0; field; lra).
 pose proof (terme1 (x 0%nat) (nth i b0 0%bigZ) (B 0%nat ltac:(lia))) as T0. pose proof (terme1 (x 1%nat) (nth i b1 0%bigZ) (B 1%nat ltac:(lia))) as T1. pose proof (terme1 (x 2%nat) (nth i b2 0%bigZ) (B 2%nat ltac:(lia))) as T2. pose proof (terme1 (x 3%nat) (nth i b3 0%bigZ) (B 3%nat ltac:(lia))) as T3.
 set (p0:=x 0%nat*vr (nth i b0 0%bigZ)) in *. set (p1:=x 1%nat*vr (nth i b1 0%bigZ)) in *. set (p2:=x 2%nat*vr (nth i b2 0%bigZ)) in *. set (p3:=x 3%nat*vr (nth i b3 0%bigZ)) in *.
 replace ((V+(p0+p1+p2+p3))*u56-IZR (zz (nth i c 0%bigZ))) with ((p0+p1+p2+p3)*u56) by (rewrite <- E; ring). rewrite Rabs_mult,(Rabs_right u56) by (pose proof u0; lra). pose proof u0.
 assert (A: Rabs (p0+p1+p2+p3)<=Rabs p0+Rabs p1+Rabs p2+Rabs p3) by (pose proof (Rabs_triang (p0+p1+p2) p3); pose proof (Rabs_triang (p0+p1) p2); pose proof (Rabs_triang p0 p1); lra). pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ H) A) as R0. eapply Rle_trans; [exact R0|]. replace ((Rabs p0+Rabs p1+Rabs p2+Rabs p3)*u56) with (Rabs p0*u56+(Rabs p1*u56+(Rabs p2*u56+(Rabs p3*u56+0)))) by ring.
 rewrite !(Rmult_plus_distr_l ro),Rmult_0_r. apply Rplus_le_compat; [exact T0|]. apply Rplus_le_compat; [exact T1|]. apply Rplus_le_compat; [exact T2|]. apply Rplus_le_compat; [exact T3|]. apply Rle_refl. Qed.
Definition col0 (I:bool) W F c := let a := ab I W in let X := gr F 0 in let Y := gr F 1 in let X1 := plus Sc X (opp a) in let X2 := plus Sc X a in let bx := ex (nth 0%nat c 0%bigZ) in let by_ := ex (nth 1%nat c 0%bigZ) in let l := fun Xi => plus Sc (mul P Sc (plus Sc Xi Xi) bx) (mul P Sc (plus Sc Y Y) by_) in
  [z0; z0; z0; bx; by_; ex (nth 2%nat c 0%bigZ); ex (nth 3%nat c 0%bigZ); opp (mul P Sc (qb X1 Y) (l X1)); opp (mul P Sc (qb X2 Y) (l X2))].
Lemma pente_g X X' Y Y' XF YF bx by_ t : inb X XF -> inb X' XF -> inb Y YF -> inb Y' YF -> okg XF YF = true -> X-X' = t*vr bx -> Y-Y' = t*vr by_ ->
 exists k, inb k (opp (mul P Sc (qb XF YF) (plus Sc (mul P Sc (plus Sc XF XF) (ex bx)) (mul P Sc (plus Sc YF YF) (ex by_))))) /\ rr X Y-rr X' Y' = t*k.
Proof. intros HX HX' HY HY' O EX EY. destruct (gb_ok X Y XF YF HX HY O) as [P1 _]. destruct (gb_ok X' Y' XF YF HX' HY' O) as [P2 _]. set (q:=(rr X Y)^2*(rr X' Y')^2/(rr X Y+rr X' Y')).
 exists (-(q*((X+X')*vr bx+(Y+Y')*vr by_))). split.
 - apply (opp_ok P Sc). apply (mul_ok P Sc HS HP). now apply qb_ok. apply (plus_ok P Sc HS HP); apply (mul_ok P Sc HS HP); try apply ex_ok; now apply (plus_ok P Sc HS HP).
 - rewrite (rr_sub X Y X' Y' P1 P2). fold q. rewrite EX,EY. ring. Qed.
Theorem depart_ok I W F : bienb F = true -> fst (depart I W F) = true -> inv P Sc kb outs 4 (etat0 I (vr W) F) (snd (depart I W F)).
Proof. intros HF O. destruct (bien_ok F HF) as (L1&L2&L3). change (snd (depart I W F)) with (Et [ex W; eb W; ab I W; ex (cC F 0); ex (cC F 1); ex (cC F 2); ex (cC F 3); gb (plus Sc (ex (cC F 0)) (opp (ab I W))) (ex (cC F 1)); gb (plus Sc (ex (cC F 0)) (ab I W)) (ex (cC F 1))] (map (col0 I W F) (rB F))).
 change (okg (plus Sc (gr F 0) (opp (ab I W))) (gr F 1) && okg (plus Sc (gr F 0) (ab I W)) (gr F 1) && okg (plus Sc (ex (cC F 0)) (opp (ab I W))) (ex (cC F 1)) && okg (plus Sc (ex (cC F 0)) (ab I W)) (ex (cC F 1)) = true) in O.
 apply andb_prop in O. destruct O as [O O4]. apply andb_prop in O. destruct O as [O O3]. apply andb_prop in O. destruct O as [O1 O2]. pose proof (ab_ok I W) as HA.
 split; [reflexivity|]. split; [|split; [|split]].
 - intros x x' H. unfold etat0,pt. now rewrite <- !(H 0%nat),<- !(H 1%nat),<- !(H 2%nat),<- !(H 3%nat) by lia.
 - cbn [eC]. unfold etat0. assert (E: forall i, pt F (fun _ => 0) i = vr (cC F i)) by (intro i; unfold pt; ring). rewrite !E. repeat (apply Forall2_cons; [first [apply ex_ok|apply eb_ok|exact HA|idtac]|]); try apply Forall2_nil.
   + apply gb_ok; auto. apply (plus_ok P Sc HS HP). apply ex_ok. now apply (opp_ok P Sc). apply ex_ok. + apply gb_ok; auto. apply (plus_ok P Sc HS HP). apply ex_ok. exact HA. apply ex_ok.
 - cbn [eS]. now rewrite map_length.
 - intros j Hj x x' Bx Bx' H T. cbn [eS]. rewrite (nth_indep _ [] (col0 I W F [])) by (rewrite map_length; eapply Nat.lt_le_trans; [exact Hj|apply Nat.eq_le_incl; symmetry; exact L2]). rewrite map_nth. unfold col0. fold (cB F j 0) (cB F j 1) (cB F j 2) (cB F j 3).
   pose proof (gr_ok F x 0 L2 Bx) as G0. pose proof (gr_ok F x' 0 L2 Bx') as G0'. pose proof (gr_ok F x 1 L2 Bx) as G1. pose proof (gr_ok F x' 1 L2 Bx') as G1'. pose proof (opp_ok P Sc _ _ HA) as HO.
   pose proof (fun i => pt_sub F j x x' i Hj H) as S. set (t:=x j-x' j) in *. set (a:=aa I (vr W)) in *.
   destruct (pente_g (pt F x 0-a) (pt F x' 0-a) (pt F x 1) (pt F x' 1) (plus Sc (gr F 0) (opp (ab I W))) (gr F 1) (cB F j 0) (cB F j 1) t) as [k1 [K1 E1]]; auto. now apply (plus_ok P Sc HS HP). now apply (plus_ok P Sc HS HP). replace (pt F x 0-a-(pt F x' 0-a)) with (pt F x 0-pt F x' 0) by ring. apply S.
   destruct (pente_g (pt F x 0+a) (pt F x' 0+a) (pt F x 1) (pt F x' 1) (plus Sc (gr F 0) (ab I W)) (gr F 1) (cB F j 0) (cB F j 1) t) as [k2 [K2 E2]]; auto. now apply (plus_ok P Sc HS HP). now apply (plus_ok P Sc HS HP). replace (pt F x 0+a-(pt F x' 0+a)) with (pt F x 0-pt F x' 0) by ring. apply S.
   exists [0;0;0;vr (cB F j 0);vr (cB F j 1);vr (cB F j 2);vr (cB F j 3);k1;k2]. split; [|split; [reflexivity|]].
   + repeat (apply Forall2_cons; [first [exact K1|exact K2|apply (z0_ok P Sc HS HP)|apply ex_ok]|]). apply Forall2_nil.
   + intro i. unfold etat0. fold a. do 9 (destruct i as [|i]; [cbn [nth]; auto; try ring|]). destruct i; cbn [nth]; ring. Qed.
End KB.
