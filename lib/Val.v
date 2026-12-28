(* Lectures dans les listes, boites, valeurs a l'heure de l'horloge, comptage : tout ce qui entoure le moteur dans un pas. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Zeros Compte. Import ListNotations. Open Scope R_scope.
Lemma len6 {A} (l:list A) : length l = 6%nat -> exists a b c d e f, l = [a;b;c;d;e;f].
Proof. intro H. do 6 (destruct l as [|? l]; [discriminate|]). destruct l; [|discriminate]. do 6 eexists. reflexivity. Qed.
Lemma len3 {A} (l:list A) : length l = 3%nat -> exists a b c, l = [a;b;c].
Proof. intro H. do 3 (destruct l as [|? l]; [discriminate|]). destruct l; [|discriminate]. do 3 eexists. reflexivity. Qed.
Lemma forme_ok {A} (M:list (list A)) : forme M = true -> length M = 6%nat /\ forall i, (i<6)%nat -> length (nl i M) = 6%nat.
Proof. unfold forme. rewrite andb_true_iff,forallb_forall. intros [H K]. apply Nat.eqb_eq in H. split; auto. intros i Hi. apply Nat.eqb_eq. apply K. apply nth_In. lia. Qed.
Lemma forme_mk {A} (M:list (list A)) : length M = 6%nat -> (forall i, (i<6)%nat -> length (nl i M) = 6%nat) -> forme M = true.
Proof. intros L H. unfold forme. rewrite L. cbn [Nat.eqb andb]. apply forallb_forall. intros l Hl. apply (In_nth _ _ []) in Hl as [i [Hi E]]. rewrite <- E. apply Nat.eqb_eq. apply H. lia. Qed.
Lemma shP1 c : iz c/u1<=iz (BigZ.shiftr c P+1)%bigZ. Proof. pose proof (shP c) as K. apply Rabs_le_between in K. rewrite zadd. change (iz 1%bigZ) with 1. unfold dcl in K. unfold Rdiv. lra. Qed.
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X). Notation val := (Poly.val X n).
Let d_ad := Poly2.d_ad X (n:=n). Let d_su := Poly2.d_su X (n:=n). Let d_sc := Poly2.d_sc X (n:=n). Let d_dot := Poly2.d_dot X HX (n:=n). Let d_tro := Poly2.d_tro X HX (n:=n). Let d_elar := Poly2.d_elar X (n:=n). Let d_cst := Poly2.d_cst X (n:=n). Let d_00 := Poly2.d_00 X (n:=n). Let d_fin := Poly2.d_fin X (n:=n). Let d_tdv := Poly2.d_tdv X HX (n:=n). Let d_eq := Poly2.d_eq X (n:=n). Let dans_n := Poly2.dans_n X HX (n:=n). Let dans_e := Poly2.dans_e X (n:=n).
(* depart du second calcul *)
Definition Bij (s:etat n) (i j:nat) : R := iz (nz j (nl i (cB s)))/u1.
Lemma sabs_ok l r (w:nat->R) : length l = 6%nat -> length r = 6%nat -> (forall j, (j<6)%nat -> Rabs (w j)*u1<=iz (nz j r)) -> Rabs (som 6 (fun j => w j*(iz (nz j l)/u1)))*u1<=iz (BigZ.shiftr (sabs l r) P+1)%bigZ.
Proof. intros L R0 H. pose proof u1p as U. pose proof iu as I. eapply Rle_trans; [|apply shP1]. apply len6 in L as [l0 [l1 [l2 [l3 [l4 [l5 ->]]]]]]. apply len6 in R0 as [r0 [r1 [r2 [r3 [r4 [r5 ->]]]]]].
 apply Rle_trans with (som 6 (fun j => Rabs (iz (nz j [l0;l1;l2;l3;l4;l5]))*(Rabs (w j)*u1))/u1).
 - apply Rmult_le_reg_r with (/u1); auto. rewrite Rmult_assoc,Rinv_r,Rmult_1_r by lra. eapply Rle_trans; [apply som_abs|]. right. cbn [som]. rewrite !Rabs_mult. unfold Rdiv. rewrite !Rabs_mult,(Rabs_right (/u1)) by lra. field. lra.
 - unfold Rdiv. apply Rmult_le_compat_r; [lra|]. pose proof (H 0%nat ltac:(lia)) as h0. pose proof (H 1%nat ltac:(lia)) as h1. pose proof (H 2%nat ltac:(lia)) as h2. pose proof (H 3%nat ltac:(lia)) as h3. pose proof (H 4%nat ltac:(lia)) as h4. pose proof (H 5%nat ltac:(lia)) as h5. cbn [sabs]. rewrite !zadd,!zmul,!zabs,z0. unfold nz in *. cbn [som nth] in *.
   repeat match goal with |- context [Rabs (iz ?a)*(Rabs ?b*u1)] => match goal with K : Rabs b*u1<=iz ?r |- _ => pose proof (Rmult_le_compat_l (Rabs (iz a)) _ _ (Rabs_pos _) K); clear K end end. lra. Qed.
Lemma nth_colo B i j : length B = 6%nat -> (i<6)%nat -> (j<6)%nat -> nth (6*j+i) (colo (n:=n) B) t0 = cst (nz j (nl i B)).
Proof. intros L Hi Hj. apply len6 in L as [l0 [l1 [l2 [l3 [l4 [l5 ->]]]]]]. cas j 6%nat; try lia; (cas i 6%nat; try lia; reflexivity). Qed.
Lemma len_colo B : length B = 6%nat -> length (colo (n:=n) B) = 36%nat. Proof. intro L. apply len6 in L as [l0 [l1 [l2 [l3 [l4 [l5 ->]]]]]]. reflexivity. Qed.
Lemma nth_map0 {A} (f:A->A) l i z : (i<length l)%nat -> nth i (map f l) z = f (nth i l z). Proof. intro H. rewrite (nth_indep _ z (f z)) by (now rewrite map_length). apply map_nth. Qed.
Section Etat.
Variables (s:etat n)(c x:nat->R)(w:nat->R).
Hypotheses (LP:length (cP s) = 6%nat)(Lpa:length (pa s) = 3%nat)(LB:forme (cB s) = true)(Lr:length (rh s) = 6%nat).
Hypothesis Hc : forall i, (i<6)%nat -> dans (c i) (nth i (cP s) t0).
Hypothesis Hp : forall i, (i<3)%nat -> dans (x (6+i)%nat) (nth i (pa s) t0) /\ c (6+i)%nat = x (6+i)%nat.
Hypothesis Hw : forall j, (j<6)%nat -> Rabs (w j)*u1<=iz (nz j (rh s)).
Hypothesis Hx : forall i, (i<6)%nat -> x i = c i+som 6 (fun j => w j*Bij s i j).
Lemma len_X1 D : length (cP s++map (tro D) (pa s)) = 9%nat. Proof. rewrite app_length,map_length,LP,Lpa. reflexivity. Qed.
Lemma X1_ok D (y:env R) : (forall i t, (i<9)%nat -> y i t = c i) -> forall i t, (i<9)%nat -> dans (y i t) (nth i (cP s++map (tro D) (pa s)) t0).
Proof. intros Hy i t Hi. rewrite Hy by auto. destruct (Nat.lt_ge_cases i 6) as [A|A]. rewrite app_nth1 by lia. auto. rewrite app_nth2 by lia. rewrite LP. rewrite nth_map0 by lia. apply d_tro. destruct (Hp (i-6)%nat ltac:(lia)) as [H1 H2]. replace (6+(i-6))%nat with i in * by lia. now rewrite H2. Qed.
Lemma len_boite D : length (boite D s) = 6%nat. Proof. unfold boite. rewrite map2_len. exact LP. unfold ray. rewrite map_length. apply forme_ok in LB as [L _]. lia. Qed.
Lemma boite_ok D i : (i<6)%nat -> dans (c i) (nth i (boite D s) t0) /\ dans (x i) (nth i (boite D s) t0).
Proof. intro Hi. pose proof (forme_ok _ LB) as [L K]. unfold boite. rewrite (map2_nth _ (cP s) (ray (cB s) (rh s)) t0 0%bigZ) by (unfold ray; rewrite ?map_length; lia).
 replace (nth i (ray (cB s) (rh s)) 0%bigZ) with (BigZ.shiftr (sabs (nl i (cB s)) (rh s)) P+1)%bigZ. 2:{ unfold ray,nl. rewrite (nth_indep _ 0%bigZ ((fun l => BigZ.shiftr (sabs l (rh s)) P+1)%bigZ [])) by (rewrite map_length; lia). now rewrite (map_nth (fun l => BigZ.shiftr (sabs l (rh s)) P+1)%bigZ). }
 pose proof (sabs_ok (nl i (cB s)) (rh s) w (K i Hi) Lr Hw) as Q. split; (eapply d_elar; [apply d_tro,Hc,Hi|]).
 - unfold Rminus. rewrite Rplus_opp_r,Rabs_R0,Rmult_0_l. eapply Rle_trans; [|exact Q]. apply Rmult_le_pos. apply Rabs_pos. apply Rlt_le,u1p.
 - rewrite (Hx i Hi). replace (c i+som 6 (fun j => w j*Bij s i j)-c i) with (som 6 (fun j => w j*Bij s i j)) by ring. exact Q. Qed.
Lemma len_X2 D : length (boite D s++map (tro D) (pa s)++colo (cB s)) = 45%nat. Proof. rewrite !app_length,map_length,len_boite,Lpa,len_colo by (now apply forme_ok in LB as [L _]). reflexivity. Qed.
Lemma X2_ok D i t : (i<45)%nat -> dans (xP c x (Bij s) i t) (nth i (boite D s++map (tro D) (pa s)++colo (cB s)) t0).
Proof. intro Hi. pose proof (forme_ok _ LB) as [L _]. pose proof (len_boite D) as L6. destruct (Nat.lt_ge_cases i 6) as [A|A]. - rewrite xP_lt by lia. rewrite app_nth1 by lia. destruct (boite_ok D i A). destruct t; auto.
 - rewrite app_nth2,L6 by lia. destruct (Nat.lt_ge_cases i 9) as [B|B]. + rewrite xP_lt by lia. rewrite app_nth1 by (rewrite map_length; lia). rewrite nth_map0 by lia. apply d_tro. destruct (Hp (i-6)%nat ltac:(lia)) as [H1 H2]. replace (6+(i-6))%nat with i in * by lia. destruct t; auto. now rewrite H2.
   + rewrite app_nth2 by (rewrite map_length; lia). rewrite map_length,Lpa. set (j := ((i-9)/6)%nat). set (k := ((i-9) mod 6)%nat). assert (E: (i-9 = 6*j+k)%nat) by (unfold j,k; apply Nat.div_mod; lia). assert (Hk: (k<6)%nat) by (apply Nat.mod_upper_bound; lia). assert (Hj: (j<6)%nat) by (unfold j; apply Nat.div_lt_upper_bound; lia).
     replace (i-6-3)%nat with (6*j+k)%nat by lia. replace i with (9+6*j+k)%nat by lia. rewrite xP_ge by auto. rewrite nth_colo by auto. unfold Bij. apply d_cst. Qed.
End Etat.
(* Horner sur des polynomes *)
Lemma horp_ok D s S l : forall L acc A, Forall2 dans l L -> dans s S -> dans acc A -> dans (hr l s acc) (horp D S L A).
Proof. induction l as [|c l IH]; intros L acc A H Hs HA; inversion H; subst; cbn [hr horp]; auto. apply IH; auto. apply d_ad; auto. replace (acc*s) with (Gen3.sp [acc] [s]) by (cbn; ring). apply d_dot; auto. Qed.
Lemma valp_ok D s S f N x q : dans s S -> Rabs s<1 -> bd f -> Forall2 dans (map f (seq 0 (Datatypes.S N))) (fw (tm n) x) -> rv (tm n) x = rev (fw (tm n) x) -> (forall M, Nf (tl N f) M<=vu P q) -> dans (PSeries f s) (valp D S (rv (tm n) x) q).
Proof. intros HS S1 B H R0 W. unfold valp. apply (d_elar (hr (rev (map f (seq 0 (Datatypes.S N)))) s 0)). - apply horp_ok; auto using d_00. rewrite R0. now apply F2_rev.
 - rewrite hr_som. pose proof (reste f N _ s B W S1) as Q. rewrite sf_som in Q. rewrite Rmult_0_l,Rplus_0_l. change (iz (BigZ.Pos q)) with (IZR (BigN.to_Z q)). unfold vu in Q. pose proof u1p as U. apply Rmult_le_compat_r with (r := u1) in Q; [|lra]. unfold Rdiv in Q. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in Q by lra. exact Q. Qed.
(* l'horloge *)
Lemma heure (L:pt n) : let S0 := fin L 0%bigZ in let c0 := pc0 n L in let va := (tn S0-BigZ.abs c0)%bigZ in iz (c0-va)%bigZ<=val L<=iz (c0+va)%bigZ.
Proof. cbv zeta. pose proof (c0_ok X HX (fin L 0%bigZ) (fin_coh L _)) as K. unfold c0 in K. change (co (fin L 0%bigZ)) with L in K. set (c0 := pc0 n L) in *. apply Rabs_le_between in K. rewrite zsub,zadd,zsub,zabs. lra. Qed.
End Uv.
