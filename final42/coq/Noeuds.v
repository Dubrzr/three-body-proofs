(* Relations exactes entre les noeuds du reseau : symetries, inclusions, continuite du temps, sens de rotation. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk ControleOk2 Cones Cones2 Phys Passage Passage2 Passage3 Passage5 Passage6.
Import ListNotations.
Section Code. Local Open Scope bigZ_scope.
Definition eqz (a b:BigZ.t) := BigZ.eqb a b.
Definition tout4 (f:nat->bool) := f 0%nat && f 1%nat && f 2%nat && f 3%nat.
Definition cc (F:repere) i := nth i (rc F) 0. Definition bb (F:repere) j i := nth i (nth j (rB F) []) 0.
(* F' est l'image de F par le demi-tour (x,y,u,v) -> -(x,y,u,v) *)
Definition oppb (F F':repere) := tout4 (fun i => eqz (cc F' i) (-cc F i) && eqz (bb F' 0 i) (-bb F 0 i) && eqz (bb F' 1 i) (bb F 1 i) && eqz (bb F' 2 i) (bb F 2 i) && eqz (bb F' 3 i) (-bb F 3 i)).
(* F est symetrique : s = signes de la symetrie sur (x,y,u,v) *)
Definition symb (s:nat->BigZ.t) (F:repere) := tout4 (fun i => eqz (cc F i) (s i*cc F i) && eqz (bb F 3 i) (s i*bb F 0 i) && eqz (bb F 2 i) (s i*bb F 1 i)).
Definition s1 (i:nat) := match i with 0%nat | 3%nat => 1 | _ => -1 end.   (* S_y et renversement du temps *)
Definition s0 (i:nat) := match i with 0%nat | 1%nat => 1 | _ => -1 end.   (* renversement du temps seul *)
(* F est une partie de H : coordonnee j de H = t j + r j * coordonnee j de F, en 4096emes *)
Definition partb (e:BigZ.t) (H F:repere) (t r:nat->BigZ.t) := tout4 (fun i => eqz (BigZ.shiftl (cc F i-e*cc H i) 36) (e*(t 0%nat*bb H 0 i+t 1%nat*bb H 1 i+t 2%nat*bb H 2 i+t 3%nat*bb H 3 i)) && tout4 (fun j => eqz (4096*bb F j i) (e*(r j*bb H j i)))) &&
 tout4 (fun j => BigZ.leb (BigZ.abs (t j)+BigZ.abs (r j)) 4096).
Definition ln (a b c d:BigZ.t) (j:nat) := match j with 0%nat => a | 1%nat => b | 2%nat => c | _ => d end.
(* sens de rotation de l'etoile autour de l'origine en tout point du noeud *)
Definition Lb (F:repere) := moins (mul P Sc (gr 24 F 0) (gr 24 F 3)) (mul P Sc (gr 24 F 1) (gr 24 F 2)).
(* un lien commence ou le precedent finit : meme noeud, meme instant (ou changement de carte en w=1) *)
Definition dz (m:maillon) := fold_right (fun p s => pa p+s) 0 (pas_de (mg m)).
Definition fz (m:maillon) := mW m+BigZ.shiftl (dz m) (P-14).
Definition tempsb (m m':maillon) := if Bool.eqb (mI m) (mI m') then eqz (mW m') (fz m) else eqz (fz m) UN && eqz (mW m') (-UN).
Fixpoint tempsl (l:list maillon) := match l with m::l0 => match l0 with m'::_ => tempsb m m' && tempsl l0 | [] => true end | [] => true end.
(* la position de K donnee au depart d'un lien est bien, au demi-tour pres, une de celles qui sont verifiees dans la liste fins *)
Definition eqs (a b:list BigZ.t) := Nat.eqb (length a) (length b) && forallb (fun p => eqz (fst p) (snd p)) (combine a b).
Fixpoint cherche (W:BigZ.t) (l:list (pas_t*list (list BigZ.t))) (w:BigZ.t) (c:list BigZ.t) : bool := match l with [] => false | (p,L)::l => (eqz w W && existsb (eqs c) L) || cherche W l (w+BigZ.shiftl (pa p) (P-14)) c end.
Definition situe (fins:list maillon) (s:BigZ.t) (m:maillon) := match mg m with Boucle _ cK => existsb (fun f => Bool.eqb (mI f) (mI m) && match mg f with Fin l => cherche (mW m) l (mW f) (map (fun x => s*x) cK) | _ => false end) fins | _ => false end.
Fixpoint situes (fins:list maillon) (s:BigZ.t) (l:list maillon) : bool := match l with [] => true | m::l0 => situe fins s m && situes fins (match l0 with m'::_ => if mI m' && eqz (mW m') 0 then -s else s | [] => s end) l0 end.
Definition b14 (m:maillon) := forallb (fun p => eqz (pb p) 14) (pas_de (mg m)).
End Code.
Open Scope R_scope.
Fixpoint suivent (l:list maillon) : Prop := match l with m::l0 => match l0 with m'::_ => mF' m = mF m' /\ suivent l0 | [] => True end | [] => True end.
Lemma eqz_ok a b : eqz a b = true -> zz a = zz b. Proof. intro H. unfold eqz in H. rewrite BigZ.spec_eqb in H. now apply Z.eqb_eq in H. Qed.
Lemma tout4_ok f : tout4 f = true -> forall i, (i<4)%nat -> f i = true.
Proof. intros H i Hi. unfold tout4 in H. apply andb_prop in H. destruct H as [H H3]. apply andb_prop in H. destruct H as [H H2]. apply andb_prop in H. destruct H as [H0 H1]. do 4 (destruct i as [|i]; [assumption|]). lia. Qed.
Lemma vrz a b : zz a = zz b -> vr a = vr b. Proof. intro H. unfold vr. now rewrite H. Qed.
Definition demi (x:nat->R) (j:nat) := match j with 1%nat | 2%nat => -x j | _ => x j end.
Theorem opp_ok F F' : oppb F F' = true -> forall x r, (r<4)%nat -> pt F' x r = -pt F (demi x) r.
Proof. intros H x r Hr. pose proof (tout4_ok _ H r Hr) as K. cbv beta in K. apply andb_prop in K. destruct K as [K K3]. apply andb_prop in K. destruct K as [K K2]. apply andb_prop in K. destruct K as [K K1]. apply andb_prop in K. destruct K as [Kc K0].
 apply eqz_ok in Kc,K0,K1,K2,K3. unfold pt,demi. change (cC F' r) with (cc F' r). change (cC F r) with (cc F r). change (cB F') with (bb F'). change (cB F) with (bb F). rewrite (vrz _ _ Kc),(vrz _ _ K0),(vrz _ _ K1),(vrz _ _ K2),(vrz _ _ K3),!vr_opp. ring. Qed.
Lemma vr_mul a b : vr (a*b)%bigZ = IZR (zz a)*vr b. Proof. unfold vr. rewrite BigZ.spec_mul,mult_IZR. unfold Rdiv. ring. Qed.
Theorem sym_ok s F : symb s F = true -> forall x r, (r<4)%nat -> pt F (inv4 x) r = IZR (zz (s r))*pt F x r \/ zz (s r) <> 1%Z /\ zz (s r) <> (-1)%Z.
Proof. intros H x r Hr. destruct (Z.eq_dec (zz (s r)) 1) as [E|N1]; [left|destruct (Z.eq_dec (zz (s r)) (-1)) as [E|N2]; [left|right; auto]]; pose proof (tout4_ok _ H r Hr) as K; cbv beta in K; apply andb_prop in K; destruct K as [K K2]; apply andb_prop in K; destruct K as [Kc K3]; apply eqz_ok in Kc,K2,K3;
  unfold pt,inv4; cbn [Nat.sub]; change (cC F r) with (cc F r); change (cB F) with (bb F); rewrite (vrz _ _ K2),(vrz _ _ K3),!vr_mul,E; pose proof (vrz _ _ Kc) as Q; rewrite vr_mul,E in Q; rewrite Q at 1; try ring; lra. Qed.
Definition coo (t r:nat->BigZ.t) (x:nat->R) (j:nat) := IZR (zz (t j))/2^36+IZR (zz (r j))/4096*x j.
Lemma p36 : (2:R)^36 = IZR (2^36). Proof. rewrite (pow_IZR 2 36). reflexivity. Qed.
Theorem part_ok e H F t r : partb e H F t r = true -> (forall x i, (i<4)%nat -> pt F x i = IZR (zz e)*pt H (coo t r x) i) /\ (forall x, boite 24%bigZ 4 x -> boite 24%bigZ 4 (coo t r x)).
Proof. intro K. unfold partb in K. apply andb_prop in K. destruct K as [K B]. split.
 - intros x i Hi. pose proof (tout4_ok _ K i Hi) as Q. cbv beta in Q. apply andb_prop in Q. destruct Q as [Qc Q]. pose proof (tout4_ok _ Q 0%nat ltac:(lia)) as Q0. pose proof (tout4_ok _ Q 1%nat ltac:(lia)) as Q1. pose proof (tout4_ok _ Q 2%nat ltac:(lia)) as Q2. pose proof (tout4_ok _ Q 3%nat ltac:(lia)) as Q3. cbv beta in Q0,Q1,Q2,Q3. apply eqz_ok in Qc,Q0,Q1,Q2,Q3.
   apply vrz in Q0,Q1,Q2,Q3. rewrite !vr_mul in Q0,Q1,Q2,Q3. change (IZR (zz 4096%bigZ)) with 4096 in *.
   assert (Qc': 2^36*(vr (cc F i)-IZR (zz e)*vr (cc H i)) = IZR (zz e)*(IZR (zz (t 0%nat))*vr (bb H 0 i)+IZR (zz (t 1%nat))*vr (bb H 1 i)+IZR (zz (t 2%nat))*vr (bb H 2 i)+IZR (zz (t 3%nat))*vr (bb H 3 i))).
   { rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2 in Qc by (vm_compute; discriminate). change (2^zz 36%bigZ)%Z with (2^36)%Z in Qc. rewrite BigZ.spec_sub,!BigZ.spec_mul,!BigZ.spec_add,!BigZ.spec_mul in Qc. apply (f_equal IZR) in Qc. rewrite !mult_IZR,minus_IZR,!plus_IZR,!mult_IZR in Qc. rewrite p36. unfold vr. pose proof u0 as U. apply Rmult_eq_reg_r with u56; [|lra]. field_simplify; [|lra|lra]. lra. }
   unfold pt,coo. change (cC F i) with (cc F i). change (cC H i) with (cc H i). change (cB F) with (bb F). change (cB H) with (bb H). assert (P3: 0<2^36) by (apply pow_lt; lra).
   assert (C1: vr (cc F i) = IZR (zz e)*vr (cc H i)+IZR (zz e)*(IZR (zz (t 0%nat))/2^36*vr (bb H 0 i)+IZR (zz (t 1%nat))/2^36*vr (bb H 1 i)+IZR (zz (t 2%nat))/2^36*vr (bb H 2 i)+IZR (zz (t 3%nat))/2^36*vr (bb H 3 i))). { apply Rmult_eq_reg_l with (2^36); [|lra]. field_simplify; [|lra..]. lra. }
   rewrite C1. replace (vr (bb F 0 i)) with (IZR (zz e)*(IZR (zz (r 0%nat))*vr (bb H 0 i))/4096) by lra. replace (vr (bb F 1 i)) with (IZR (zz e)*(IZR (zz (r 1%nat))*vr (bb H 1 i))/4096) by lra. replace (vr (bb F 2 i)) with (IZR (zz e)*(IZR (zz (r 2%nat))*vr (bb H 2 i))/4096) by lra. replace (vr (bb F 3 i)) with (IZR (zz e)*(IZR (zz (r 3%nat))*vr (bb H 3 i))/4096) by lra. field; try (apply pow_nonzero; lra); try lra.
 - intros x Bx j Hj. pose proof (tout4_ok _ B j Hj) as Q. cbv beta in Q. apply leb_le in Q. rewrite BigZ.spec_add,!BigZ.spec_abs in Q. change (zz 4096%bigZ) with 4096%Z in Q. apply IZR_le in Q. rewrite plus_IZR,!abs_IZR in Q. specialize (Bx j Hj).
   assert (RH: rho 24%bigZ = /2^24). { unfold rho. change (zz 24%bigZ) with 24%Z. f_equal. rewrite (pow_IZR 2 24). reflexivity. } rewrite RH in *. assert (A: Rabs (x j)<=/2^24) by (now apply Rabs_le). unfold coo.
   assert (E36: IZR (zz (t j))/2^36 = IZR (zz (t j))/4096*/2^24) by (replace (2^36) with (4096*2^24) by ring; field; apply pow_nonzero; lra). rewrite E36. apply Rabs_le_between. eapply Rle_trans. apply Rabs_triang. assert (P4: 0</2^24) by (apply Rinv_0_lt_compat,pow_lt; lra). unfold Rdiv. rewrite !Rabs_mult,(Rabs_pos_eq (/2^24)),(Rabs_pos_eq (/4096)) by lra.
   assert (Rabs (IZR (zz (r j)))*/4096*Rabs (x j)<=Rabs (IZR (zz (r j)))*/4096*/2^24). { apply Rmult_le_compat_l; auto. apply Rmult_le_pos. apply Rabs_pos. lra. } assert ((Rabs (IZR (zz (t j)))+Rabs (IZR (zz (r j))))*/4096*/2^24<=1*/2^24). { apply Rmult_le_compat_r; lra. } lra. Qed.
