(* Un pas du moteur a differences, traduit en termes de mouvements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2. Import ListNotations. Open Scope R_scope.
(* pente de 1/r entre deux etats, dans la direction d *)
Definition pen (g g' x x' y y' dx dy:R) := -(g*g*(g'*g')/(g+g'))*(x+x')*dx+-(g*g*(g'*g')/(g+g'))*(y+y')*dy.
Definition ext (s s' d:vec) : vec := fun i => match i with
 | 8 => pen (full s 8%nat) (full s' 8%nat) (s 0%nat) (s' 0%nat) (s 1%nat) (s' 1%nat) (d 0%nat) (d 1%nat)
 | 9 => pen (full s 9%nat) (full s' 9%nat) (s 2%nat) (s' 2%nat) (s 3%nat) (s' 3%nat) (d 2%nat) (d 3%nat)
 | 10 => pen (full s 10%nat) (full s' 10%nat) (X1 s) (X1 s') (Y1 s) (Y1 s') (X1 d) (Y1 d) | _ => d i end%nat.
Lemma ext_lt s s' d i : (i<8)%nat -> ext s s' d i = d i. Proof. intro H. cas i 8%nat; try lia; reflexivity. Qed.
Lemma pen_ok g g' x x' y y' : bonp g (x*x+y*y) -> bonp g' (x'*x'+y'*y') -> g-g' = pen g g' x x' y y' (x-x') (y-y').
Proof. intros [G E] [G' E']. unfold pen. set (r := x*x+y*y) in *. set (r' := x'*x'+y'*y') in *. transitivity (-(g*g*(g'*g')/(g+g'))*(r-r')); [|unfold r,r'; ring].
 assert (H: g*g*(g'*g')*(r-r') = g'*g'-g*g) by (transitivity ((g*g*r)*(g'*g')-(g'*g'*r')*(g*g)); [ring|rewrite E,E'; ring]). replace (-(g*g*(g'*g')/(g+g'))*(r-r')) with (-(g*g*(g'*g')*(r-r'))/(g+g')) by (field; lra). rewrite H. field. lra. Qed.
Lemma ext_diff s s' i : net s -> net s' -> (i<11)%nat -> full s i-full s' i = ext s s' (fun k => s k-s' k) i.
Proof. intros N N' Hi. destruct (full_bon s N) as [A [B C]]. destruct (full_bon s' N') as [A' [B' C']]. unfold r3,r2,r1 in *. cas i 11%nat; try lia; try reflexivity; unfold ext.
 - rewrite (pen_ok _ _ _ _ _ _ A A'). reflexivity. - rewrite (pen_ok _ _ _ _ _ _ B B'). reflexivity.
 - rewrite (pen_ok _ _ _ _ _ _ C C'). unfold X1,Y1. cbn [full]. unfold pen. ring. Qed.
Lemma ext_som s s' n (a:nat->R) (u:nat->vec) i : ext s s' (fun k => som n (fun j => a j*u j k)) i = som n (fun j => a j*ext s s' (u j) i).
Proof. induction n as [|n IH]. - cas i 11%nat; cbn [ext som]; unfold pen,X1,Y1; cbn [som]; ring. - cbn [som]. rewrite <- IH. clear IH. cas i 11%nat; cbn [ext som]; unfold pen,X1,Y1; cbn [som]; ring. Qed.
Lemma ext_ext s s' d d' i : (forall k, (k<8)%nat -> d k = d' k) -> (i<11)%nat -> ext s s' d i = ext s s' d' i.
Proof. intros H Hi. cas i 11%nat; try lia; cbn [ext]; unfold X1,Y1; rewrite ?H by lia; reflexivity. Qed.
Definition ei (j:nat) : vec := fun k => if Nat.eqb k j then 1 else 0.
Lemma som_ei n (d:vec) k : (k<n)%nat -> som n (fun j => d j*ei j k) = d k.
Proof. intro H. assert (Z: forall m, (m<=k)%nat -> som m (fun j => d j*ei j k) = 0). { induction m as [|m IH]; intro Hm; cbn [som]; auto. rewrite IH by lia. unfold ei. replace (Nat.eqb k m) with false by (symmetry; apply Nat.eqb_neq; lia). ring. }
 replace n with (S k+(n-S k))%nat by lia. induction (n-S k)%nat as [|m IH]. - rewrite Nat.add_0_r. cbn [som]. rewrite Z by lia. unfold ei. rewrite Nat.eqb_refl. ring.
 - rewrite Nat.add_succ_r. cbn [som]. rewrite IH. unfold ei. replace (Nat.eqb k (S k+m)) with false by (symmetry; apply Nat.eqb_neq; lia). ring. Qed.
Lemma ext_base s s' d i : (i<11)%nat -> ext s s' d i = som 8 (fun j => d j*ext s s' (ei j) i).
Proof. intro Hi. rewrite <- (ext_som s s' 8 d ei i). apply ext_ext; auto. intros k Hk. symmetry. now apply som_ei. Qed.
(* depart du programme complet *)
Definition xP (s s':vec) : env R := fun i t => if Nat.ltb i 11 then (if t then full s' i else full s i) else ext s s' (ei ((i-11)/11)) ((i-11) mod 11)%nat.
Lemma xP_lt s s' i t : (i<11)%nat -> xP s s' i t = if t then full s' i else full s i. Proof. intro H. unfold xP. now replace (Nat.ltb i 11) with true by (symmetry; now apply Nat.ltb_lt). Qed.
Lemma dm j k : (k<11)%nat -> ((11+11*j+k-11)/11 = j /\ (11+11*j+k-11) mod 11 = k)%nat.
Proof. intro H. replace (11+11*j+k-11)%nat with (k+j*11)%nat by lia. rewrite Nat.div_add,Nat.mod_add by lia. rewrite Nat.div_small,Nat.mod_small by lia. auto. Qed.
Lemma xP_ge s s' j k t : (k<11)%nat -> xP s s' (11+11*j+k)%nat t = ext s s' (ei j) k.
Proof. intro H. unfold xP. replace (Nat.ltb (11+11*j+k) 11) with false by (symmetry; apply Nat.ltb_ge; lia). destruct (dm j k H) as [-> ->]. reflexivity. Qed.
Lemma opP : okp 99 p_plein. Proof. apply okpb_ok,okP. Qed.
Lemma ooP i : (i<99)%nat -> (oo o_plein i<length p_plein+99)%nat. Proof. apply oo_ok; apply okP. Qed.
Notation YP a s s' := (Y 99 p_plein (oo o_plein) (HH a) (xP s s')).
Definition Phi (a:BigZ.t) (s:vec) : vec := fun i => YP a s s sig i false.
Definition TT (a:BigZ.t) := sig*HH a.
(* un mouvement (11 nombres) de x a y en un temps T, sur un voisinage de [0,T] ; et une variation le long de ce mouvement *)
Definition vole (x:vec) (T:R) (y:vec) (f:R->vec) (e:R) := 0<e /\ solB f (-e) (T+e) /\ (forall i, (i<11)%nat -> f 0 i = x i) /\ (forall i, (i<11)%nat -> f T i = y i).
Section Pas.
Variables (a:BigZ.t)(N K:nat)(X V:list bo). Hypotheses (Ha:(0<zz a)%Z)(LX:length X = 99%nat)(HR:runb p_plein o_plein N K a 48 X = Some V).
Definition dansX (s s':vec) := net s /\ net s' /\ (forall i, (i<11)%nat -> inb (full s i) (nth i X b0) /\ inb (full s' i) (nth i X b0)) /\ (forall j k, (j<8)%nat -> (k<11)%nat -> inb (ext s s' (ei j) k) (nth (11+11*j+k) X b0)).
Lemma T0 : 0<TT a /\ TT a<HH a. Proof. pose proof (HH0 a Ha). unfold TT,sig. lra. Qed.
Section Paire.
Variables s s':vec. Hypothesis D : dansX s s'.
Lemma enc i t : (i<99)%nat -> inb (xP s s' i t) (nth i X b0).
Proof. intro Hi. destruct D as [_ [_ [D1 D2]]]. destruct (Nat.lt_ge_cases i 11) as [H|H]. rewrite xP_lt by auto. destruct (D1 i H). destruct t; auto. replace i with (11+11*((i-11)/11)+(i-11) mod 11)%nat by (pose proof (Nat.div_mod (i-11) 11); lia).
 assert ((i-11) mod 11<11)%nat by (apply Nat.mod_upper_bound; lia). rewrite xP_ge by auto. apply D2; auto. apply Nat.div_lt_upper_bound; lia. Qed.
Lemma run_ : bde 99 (coef 99 p_plein (oo o_plein) (HH a) (xP s s')) /\ length V = 99%nat /\ forall i t, (i<99)%nat -> inb (YP a s s' sig i t) (nth i V b0).
Proof. destruct okP as [O1 [O2 O3]]. exact (runb_ok p_plein o_plein 99 N K a X V (xP s s') O1 O2 O3 Ha LX (fun i t H => enc i t H) HR). Qed.
Definition zz_ (t:R) := YP a s s' (t/HH a).
Lemma sol_z : sol 99 p_plein (oo o_plein) zz_ (-HH a) (HH a). Proof. apply (sol_Y 99 p_plein (oo o_plein) opP ooP). apply run_. now apply HH0. Qed.
Definition fz (t:R) : vec := fun i => zz_ t i false. Definition gz (t:R) : vec := fun i => zz_ t i true. Definition dz (j:nat) (t:R) : vec := fun k => zz_ t (11+11*j+k)%nat false.
Lemma sol_f : solB fz (-HH a) (HH a). Proof. intros t Ht i Hi. pose proof (sol_z t Ht i false ltac:(lia)) as Q. rewrite champ_plein0 in Q by auto. exact Q. Qed.
Lemma sol_g : solB gz (-HH a) (HH a). Proof. intros t Ht i Hi. pose proof (sol_z t Ht i true ltac:(lia)) as Q. rewrite champ_plein0 in Q by auto. exact Q. Qed.
Lemma sol_d j : (j<8)%nat -> solV fz gz (dz j) (-HH a) (HH a). Proof. intros J t Ht i Hi. pose proof (sol_z t Ht (11+11*j+i)%nat false ltac:(lia)) as Q. rewrite champ_plein1 in Q by auto. exact Q. Qed.
Lemma z00 i t : zz_ 0 i t = xP s s' i t. Proof. unfold zz_. replace (0/HH a) with 0 by (unfold Rdiv; ring). apply Y0. Qed.
Lemma f0 i : (i<11)%nat -> fz 0 i = full s i. Proof. intro H. unfold fz. now rewrite z00,xP_lt. Qed.
Lemma g0 i : (i<11)%nat -> gz 0 i = full s' i. Proof. intro H. unfold gz. now rewrite z00,xP_lt. Qed.
Lemma d0 j k : (k<11)%nat -> dz j 0 k = ext s s' (ei j) k. Proof. intro H. unfold dz. now rewrite z00,xP_ge. Qed.
Lemma zT i t : zz_ (TT a) i t = YP a s s' sig i t. Proof. unfold zz_. f_equal. unfold TT. field. apply Rgt_not_eq,HH0,Ha. Qed.
Lemma I0 : -HH a<0<HH a. Proof. pose proof (HH0 a Ha). lra. Qed. Lemma IT : -HH a<TT a<HH a. Proof. pose proof T0. lra. Qed.
End Paire.
(* le flot ne depend que du depart *)
Lemma Phi_f s s' : dansX s s' -> dansX s s -> forall i, (i<11)%nat -> fz s s' (TT a) i = Phi a s i.
Proof. intros D D1 i Hi. unfold Phi. rewrite <- zT. change (zz_ s s (TT a) i false) with (fz s s (TT a) i). apply (uniB _ _ _ _ 0 (sol_f s s' D) (sol_f s s D1) (I0) ltac:(intros k Hk; now rewrite !f0) _ (IT) i Hi). Qed.
Lemma Phi_g s s' : dansX s s' -> dansX s' s' -> forall i, (i<11)%nat -> gz s s' (TT a) i = Phi a s' i.
Proof. intros D D1 i Hi. unfold Phi. rewrite <- zT. change (zz_ s' s' (TT a) i false) with (fz s' s' (TT a) i). apply (uniB _ _ _ _ 0 (sol_g s s' D) (sol_f s' s' D1) (I0) ltac:(intros k Hk; now rewrite g0,f0) _ (IT) i Hi). Qed.
Lemma Phi_bon s : dansX s s -> net (Phi a s) /\ forall i, (i<11)%nat -> Phi a s i = full (Phi a s) i.
Proof. intro D. assert (B: bonG (fz s s (TT a))). { apply (bon_flot (fz s s) (-HH a) (HH a) 0 (sol_f s s D) I0); [|exact IT]. destruct (full_bon s (proj1 D)) as [A [B C]]. unfold bonG,r3,r2,r1,X1,Y1. rewrite !f0 by lia. auto. }
 apply bon_full in B as [Nt Et]. assert (Q: forall i, (i<11)%nat -> fz s s (TT a) i = Phi a s i) by (intros; apply Phi_f; auto). split. - apply (net_ext (fz s s (TT a))); auto. intros; apply Q; lia.
 - intros i Hi. rewrite <- Q by auto. rewrite Et. apply full_ext; auto. intros; apply Q; lia. Qed.
Theorem pas_vol s : dansX s s -> exists f e, vole (full s) (TT a) (full (Phi a s)) f e.
Proof. intro D. pose proof T0 as [t1 t2]. exists (fz s s),(HH a-TT a). split; [lra|]. split; [|split]. - pose proof (sol_f s s D) as Q. intros t Ht. apply Q. lra. - intros; now apply f0. - intros i Hi. rewrite (Phi_f s s D D i Hi). apply Phi_bon; auto. Qed.
Theorem pas_dif s s' : dansX s s' -> dansX s s -> dansX s' s' -> exists M:nat->nat->R, (forall i j, (i<8)%nat -> (j<8)%nat -> inb (M i j) (nth (11+11*j+i) V b0)) /\ forall i, (i<8)%nat -> Phi a s i-Phi a s' i = som 8 (fun j => (s j-s' j)*M i j).
Proof. intros D D1 D2. exists (fun i j => dz s s' j (TT a) i). split. - intros i j Hi Hj. unfold dz. rewrite zT. apply run_; auto. lia.
 - intros i Hi. rewrite <- (Phi_f s s' D D1),<- (Phi_g s s' D D2) by lia. set (f := fz s s'). set (g := gz s s'). set (w := fun j => s j-s' j).
   apply (uniV f g (fun t k => f t k-g t k) (fun t k => som 8 (fun j => w j*dz s s' j t k)) (-HH a) (HH a) 0); try lia.
   + apply (sol_f _ _ D). + apply (sol_g _ _ D). + intros t Ht k Hk. rewrite <- F_L. apply dsub. apply (sol_f _ _ D t Ht k Hk). apply (sol_g _ _ D t Ht k Hk).
   + intros t Ht k Hk. rewrite L_som. apply (som_der 8 (fun t j => w j*dz s s' j t k)). intros j Hj. apply dsca. apply (sol_d _ _ D j Hj t Ht k Hk). + exact I0.
   + intros k Hk. cbv beta. unfold f,g. rewrite f0,g0 by auto. rewrite (ext_diff s s' k (proj1 D) (proj1 (proj2 D)) Hk). rewrite (ext_base s s' (fun k => s k-s' k) k Hk). cbn [som]. rewrite !d0 by auto. reflexivity. + exact IT. Qed.
End Pas.
