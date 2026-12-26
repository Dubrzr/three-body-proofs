(* Justesse d'un pas : tout point de la case suit un vrai mouvement, dont l'arrivee est dans la case suivante et dont les zeros sont comptes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Zeros Compte Val Point2 Repere. Import ListNotations. Open Scope R_scope.
Definition nq (q:nat) (l:list (nat*bool)) := nth q l (0%nat,true).
Definition formeE {n} (s:etat n) := length (cP s) = 6%nat /\ length (pa s) = 3%nat /\ forme (cB s) = true /\ length (rh s) = 6%nat /\ length (ns s) = 3%nat.
Definition point {n} (X:nat->R) (s:etat n) (x:vec) := exists c w, (forall i, (i<6)%nat -> dans X (c i) (nth i (cP s) t0)) /\ (forall j, (j<6)%nat -> Rabs (w j)*u1<=iz (nz j (rh s))) /\
 (forall i, (i<6)%nat -> x i = c i+som 6 (fun j => w j*Bij s i j)) /\ (forall i, (i<3)%nat -> dans X (x (6+i)%nat) (nth i (pa s) t0)).
Lemma av_affine x x' G a b c : 0<c -> avance x x' G a b -> avance x x' (fun t => G (t/c)) (c*a) (c*b).
Proof. intros C [k [Z E]]. exists k. split. - pose proof (zer_affine G a b k c 0 C Z) as Q. rewrite !Rplus_0_r in Q. eapply zer_ext; [|exact Q]. intros t _. cbv beta. now rewrite Rminus_0_r. - replace (c*a/c) with a by (field; lra). replace (c*b/c) with b by (field; lra). exact E. Qed.
Lemma av_ext x x' g g' a b : a<=b -> (forall t, a<=t<=b -> g t = g' t) -> avance x x' g a b -> avance x x' g' a b.
Proof. intros ab H [k [Z E]]. exists k. split. eapply zer_ext; [|exact Z]. intros; apply H; lra. rewrite <- !H by lra. exact E. Qed.
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X). Notation val := (Poly.val X n).
Let d_ad := Poly2.d_ad X (n:=n). Let d_su := Poly2.d_su X (n:=n). Let d_sc := Poly2.d_sc X (n:=n). Let d_dot := Poly2.d_dot X HX (n:=n). Let d_tro := Poly2.d_tro X HX (n:=n). Let d_elar := Poly2.d_elar X (n:=n). Let d_cst := Poly2.d_cst X (n:=n). Let d_00 := Poly2.d_00 X (n:=n). Let d_fin := Poly2.d_fin X (n:=n). Let d_tdv := Poly2.d_tdv X HX (n:=n). Let d_eq := Poly2.d_eq X (n:=n). Let dans_n := Poly2.dans_n X HX (n:=n). Let dans_e := Poly2.dans_e X (n:=n).
(* comptage sur les trois lettres *)
Lemma compter_ok V w slo shi l l' (f:nat->nat->R) N s : (forall q, (q<3)%nat -> bd (f q) /\ Forall2 dans (map (f q) (seq 0 (S N))) (fw (tm n) (nth (2*q) V (n0 (tm n)))) /\ forall M, Nf (tl N (f q)) M<=vu P (nth (2*q) w 0%bigN)) ->
 iz slo/u1<=s<=iz shi/u1 -> compter V w slo shi l = Some l' -> length l = 3%nat -> length l' = 3%nat /\ 0<=s<1 /\ forall q, (q<3)%nat -> avance (nq q l) (nq q l') (PSeries (f q)) 0 s /\ forall z, 0<=z<=s -> Rabs (PSeries (f q) z)<=64.
Proof. intros H Hs E L. apply len3 in L as [a [b [c ->]]]. unfold compter in E. destruct (compte1 V w slo shi 0 a) as [a'|] eqn:Ea; [|discriminate]. destruct (compte1 V w slo shi 1 b) as [b'|] eqn:Eb; [|discriminate]. destruct (compte1 V w slo shi 2 c) as [c'|] eqn:Ec; [|discriminate]. injection E as <-.
 assert (G: forall q x y, (q<3)%nat -> compte1 V w slo shi q x = Some y -> 0<=s<1 /\ avance x y (PSeries (f q)) 0 s /\ forall z, 0<=z<=s -> Rabs (PSeries (f q) z)<=64).
 { intros q x y Hq Q. destruct (H q Hq) as [B [F2 W]]. unfold compte1 in Q. pose proof (ints_ok (f q) N (BigZ.Pos (nth (2*q) w 0%bigN)) (map bol (fw (tm n) (nth (2*q) V (n0 (tm n))))) B) as K. specialize (K ltac:(rewrite <- (map_id (map (f q) (seq 0 (S N)))); eapply F2_map; [|exact F2]; intros; apply (bol_ok X); assumption) W _ _ _ _ _ _ _ Q s Hs ltac:(discriminate)) as [K1 [K2 [K3 K4]]].
   change (iz 0%bigZ) with 0 in *. unfold Rdiv in *. rewrite Rmult_0_l in *. split; auto. }
 split; [reflexivity|]. split. apply (G 0%nat a a'); auto. intros q Hq. cas q 3%nat; try lia; unfold nq; cbn [nth]; [apply (G 0%nat)|apply (G 1%nat)|apply (G 2%nat)]; auto; lia. Qed.
Lemma ma_ok x T : dans x T -> Rabs x*u1<=iz (ma T). Proof. intro H. pose proof (dans_n _ _ H) as K. pose proof u1p. rewrite Rabs_mult,(Rabs_right u1) in K by lra. unfold ma. now rewrite zadd. Qed.
Lemma poids_ok (f:list (tm n)->tm n) M r (w:nat->R) (Y:nat->R) : length M = 6%nat -> length r = 6%nat -> (forall j, (j<6)%nat -> dans (Y j) (f (nl j M))) -> (forall j, (j<6)%nat -> Rabs (w j)*u1<=iz (nz j r)) -> Rabs (som 6 (fun j => w j*Y j))*u1*u1<=iz (poids f M r).
Proof. intros LM Lr HY Hw. pose proof u1p as U. assert (E: iz (poids f M r) = som 6 (fun j => iz (ma (f (nl j M)))*iz (nz j r))). { apply len6 in LM as [a0 [a1 [a2 [a3 [a4 [a5 ->]]]]]]. apply len6 in Lr as [r0 [r1 [r2 [r3 [r4 [r5 ->]]]]]]. unfold poids. cbn [map2 somz som nl nz nth]. rewrite !zadd,!zmul,z0. ring. }
 rewrite E. apply Rle_trans with (som 6 (fun j => Rabs (w j*Y j))*u1*u1). { apply Rmult_le_compat_r. lra. apply Rmult_le_compat_r. lra. apply som_abs. }
 replace (som 6 (fun j => Rabs (w j*Y j))*u1*u1) with (som 6 (fun j => Rabs (w j*Y j)*u1*u1)) by (cbn [som]; ring). apply som_le. intros j Hj. rewrite Rabs_mult. pose proof (ma_ok _ _ (HY j Hj)) as A. pose proof (Hw j Hj) as B. pose proof (Rabs_pos (w j)). pose proof (Rabs_pos (Y j)).
 replace (Rabs (w j)*Rabs (Y j)*u1*u1) with ((Rabs (Y j)*u1)*(Rabs (w j)*u1)) by ring. apply Rmult_le_compat; auto; apply Rmult_le_pos; lra. Qed.
End Uv.
