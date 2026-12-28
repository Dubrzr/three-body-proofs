(* Le flot : unicite, parametres constants, et difference de deux mouvements voisins = combinaison des colonnes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ. Import ListNotations. Open Scope R_scope.
Notation F := Nd.F. Notation L := Nd.L. Notation vec := (nat->R).
Definition par (x x':vec) := x 6%nat = x' 6%nat /\ x 7%nat = x' 7%nat /\ x 8%nat = x' 8%nat.
Definition solB (f:R->vec) A B := forall t, A<t<B -> forall i, (i<9)%nat -> is_derive (fun t => f t i) t (F (f t) i).
Definition solV (f g u:R->vec) A B := forall t, A<t<B -> forall i, (i<6)%nat -> is_derive (fun t => u t i) t (L (f t) (g t) (u t) i).
Definition pe (x x':vec) : env R := fun i s => if s then x' i else x i.
Notation solP := (sol 9 p_base (oo o_base)).
Lemma pair_sol f g A B : solB f A B -> solB g A B -> solP (fun t => pe (f t) (g t)) A B.
Proof. intros H K t Ht i s Hi. rewrite champ_base by auto. destruct s; [apply (K t Ht i Hi)|apply (H t Ht i Hi)]. Qed.
Lemma sol_comp z A B s : solP z A B -> solB (fun t i => z t i s) A B.
Proof. intros H t Ht i Hi. pose proof (H t Ht i s Hi) as D. rewrite champ_base in D by auto. exact D. Qed.
Lemma opB : okp 9 p_base. Proof. apply okpb_ok,okB. Qed.
Lemma ooB i : (i<9)%nat -> (oo o_base i<length p_base+9)%nat. Proof. apply oo_ok; apply okB. Qed.
Lemma uniB f g A B t0 : solB f A B -> solB g A B -> A<t0<B -> (forall i, (i<9)%nat -> f t0 i = g t0 i) -> forall t, A<t<B -> forall i, (i<9)%nat -> f t i = g t i.
Proof. intros H K H0 E t Ht i Hi. apply (unicite 9 p_base (oo o_base) opB ooB _ _ A B t0 (pair_sol f f A B H H) (pair_sol g g A B K K) H0) with (t := t) (s := false); auto. intros j s Hj. destruct s; apply E; auto. Qed.
Definition pu (x x' u:vec) : env R := fun i s => if Nat.ltb i 9 then if s then x' i else x i else u (i-9)%nat.
Lemma pu_lt x x' u i s : (i<9)%nat -> pu x x' u i s = if s then x' i else x i. Proof. intro H. unfold pu. now replace (Nat.ltb i 9) with true by (symmetry; now apply Nat.ltb_lt). Qed.
Lemma pu_ge x x' u i s : pu x x' u (9+i)%nat s = u i. Proof. unfold pu. replace (Nat.ltb (9+i) 9) with false by (symmetry; apply Nat.ltb_ge; lia). f_equal. lia. Qed.
Lemma opU : okp 15 p_un. Proof. apply okpb_ok,okU. Qed.
Lemma ooU i : (i<15)%nat -> (oo o_un i<length p_un+15)%nat. Proof. apply oo_ok; apply okU. Qed.
Lemma sol_pu f g u A B : solB f A B -> solB g A B -> solV f g u A B -> sol 15 p_un (oo o_un) (fun t => pu (f t) (g t) (u t)) A B.
Proof. intros H K U t Ht i s Hi. destruct (Nat.lt_ge_cases i 9) as [Q|Q].
 - rewrite champ_un0 by auto. apply (is_derive_ext (fun t => if s then g t i else f t i)). intro; now rewrite pu_lt by auto. rewrite (F_ext _ (if s then g t else f t)) by (intros k Hk; rewrite pu_lt by auto; destruct s; reflexivity). destruct s; [exact (K t Ht i Q)|exact (H t Ht i Q)].
 - replace i with (9+(i-9))%nat by lia. set (j := (i-9)%nat). assert (J: (j<6)%nat) by (unfold j; lia). rewrite champ_un1 by auto. apply (is_derive_ext (fun t => u t j)). intro; now rewrite pu_ge. rewrite (L_ext2 _ _ (f t) (g t)); [|intros k Hk; now rewrite pu_lt by auto..]. rewrite (L_ext _ _ _ (u t)) by (intros k Hk; now rewrite pu_ge). apply U; auto. Qed.
Lemma uniV f g u w A B t0 : solB f A B -> solB g A B -> solV f g u A B -> solV f g w A B -> A<t0<B -> (forall i, (i<6)%nat -> u t0 i = w t0 i) -> forall t, A<t<B -> forall i, (i<6)%nat -> u t i = w t i.
Proof. intros H K U W H0 E t Ht i Hi. pose proof (unicite 15 p_un (oo o_un) opU ooU _ _ A B t0 (sol_pu f g u A B H K U) (sol_pu f g w A B H K W) H0) as Q. specialize (Q ltac:(intros j s Hj; cbv beta; unfold pu; destruct (Nat.ltb_spec j 9); auto; apply E; lia) t Ht (9+i)%nat false ltac:(lia)). cbv beta in Q. now rewrite !pu_ge in Q. Qed.
Lemma dadd (f g:R->R) (t a b:R) : is_derive f t a -> is_derive g t b -> is_derive (fun t => f t+g t) t (a+b). Proof. intros. now apply (is_derive_plus (V:=R_NormedModule) f g). Qed.
Lemma dsub (f g:R->R) (t a b:R) : is_derive f t a -> is_derive g t b -> is_derive (fun t => f t-g t) t (a-b). Proof. intros. now apply (is_derive_minus (V:=R_NormedModule) f g). Qed.
Lemma dmul (f g:R->R) (t a b:R) : is_derive f t a -> is_derive g t b -> is_derive (fun t => f t*g t) t (a*g t+f t*b). Proof. intros H K. apply (is_derive_mult f g t a b H K). intros; apply Rmult_comm. Qed.
Lemma dcst (c t:R) : is_derive (fun _:R => c) t 0. Proof. apply (is_derive_const (V:=R_NormedModule)). Qed.
Lemma dopp (f:R->R) (t a:R) : is_derive f t a -> is_derive (fun t => -f t) t (-a). Proof. intros. now apply (is_derive_opp (V:=R_NormedModule) f). Qed.
Lemma dsca (f:R->R) (c t a:R) : is_derive f t a -> is_derive (fun t => c*f t) t (c*a). Proof. intros. now apply (is_derive_scal f). Qed.
Lemma dval (f:R->R) (t a b:R) : is_derive f t a -> a = b -> is_derive f t b. Proof. now intros H <-. Qed.
Lemma cont_der (f:R->R) t l : is_derive f t l -> continuous f t. Proof. intro H. apply (ex_derive_continuous f). now exists l. Qed.
Lemma cste (f:R->R) A B : (forall t, A<t<B -> is_derive f t 0) -> forall x y, A<x<B -> A<y<B -> f x = f y.
Proof. intros H x y Hx Hy. destruct (MVT_gen f x y (fun _ => 0)) as [c [_ E]]. - intros z Hz. apply H. unfold Rmin,Rmax in Hz. destruct (Rle_dec x y); lra. - intros z Hz. apply continuity_pt_filterlim. apply (cont_der f z 0). apply H. unfold Rmin,Rmax in Hz. destruct (Rle_dec x y); lra. - lra. Qed.
Lemma F_par x i : (6<=i<9)%nat -> F x i = 0. Proof. intro H. cas i 9%nat; try lia; cbn [Nd.F]; unfold Nd.v119,facR; ring. Qed.
Lemma par_cst f A B : solB f A B -> forall s t i, A<s<B -> A<t<B -> (6<=i<9)%nat -> f s i = f t i.
Proof. intros H s t i Hs Ht Hi. apply (cste (fun t => f t i) A B); auto. intros z Hz. eapply dval. apply (H z Hz i). lia. now apply F_par. Qed.
Lemma L_som x x' n (a:nat->R) (u:nat->vec) i : L x x' (fun k => som n (fun j => a j*u j k)) i = som n (fun j => a j*L x x' (u j) i).
Proof. induction n as [|n IH]; cbn [som]. - replace (fun k:nat => 0) with (fun k:nat => 0*u 0%nat k). rewrite L_scal. ring. apply FunctionalExtensionality.functional_extensionality. intro; ring. - rewrite L_plus,L_scal,IH. reflexivity. Qed.
Lemma opP : okp 45 p_plein. Proof. apply okpb_ok,okP. Qed.
Lemma ooP i : (i<45)%nat -> (oo o_plein i<length p_plein+45)%nat. Proof. apply oo_ok; apply okP. Qed.
(* depart du programme complet : centre c, point x, colonnes M *)
Definition xP (c x:vec) (M:nat->nat->R) : env R := fun i s => if Nat.ltb i 9 then (if s then x i else c i) else M ((i-9) mod 6)%nat ((i-9)/6)%nat.
Lemma xP_lt c x M i s : (i<9)%nat -> xP c x M i s = if s then x i else c i. Proof. intro H. unfold xP. now replace (Nat.ltb i 9) with true by (symmetry; now apply Nat.ltb_lt). Qed.
Lemma dm6 j k : (k<6)%nat -> ((9+6*j+k-9)/6 = j /\ (9+6*j+k-9) mod 6 = k)%nat.
Proof. intro H. replace (9+6*j+k-9)%nat with (k+j*6)%nat by lia. rewrite Nat.div_add,Nat.mod_add by lia. rewrite Nat.div_small,Nat.mod_small by lia. auto. Qed.
Lemma xP_ge c x M j k s : (k<6)%nat -> xP c x M (9+6*j+k)%nat s = M k j.
Proof. intro H. unfold xP. replace (Nat.ltb (9+6*j+k) 9) with false by (symmetry; apply Nat.ltb_ge; lia). destruct (dm6 j k H) as [-> ->]. reflexivity. Qed.
Section Pas.
Variables (h:R)(c x:vec)(M:nat->nat->R)(w:nat->R). Hypotheses (h0:0<h)(Pc:par c x)(E:forall i, (i<6)%nat -> x i = c i+som 6 (fun j => w j*M i j)).
Notation co := (coef 45 p_plein (oo o_plein) h (xP c x M)). Hypothesis B : bde 45 co.
Definition zz_ (t:R) := Y 45 p_plein (oo o_plein) h (xP c x M) (t/h).
Lemma sol_z : sol 45 p_plein (oo o_plein) zz_ (-h) h. Proof. now apply (sol_Y 45 p_plein (oo o_plein) opP ooP). Qed.
Definition fz (t:R) : vec := fun i => zz_ t i false. Definition gz (t:R) : vec := fun i => zz_ t i true. Definition dz (j:nat) (t:R) : vec := fun k => zz_ t (9+6*j+k)%nat false.
Lemma sol_f : solB fz (-h) h. Proof. intros t Ht i Hi. pose proof (sol_z t Ht i false ltac:(lia)) as Q. rewrite champ_plein0 in Q by auto. exact Q. Qed.
Lemma sol_g : solB gz (-h) h. Proof. intros t Ht i Hi. pose proof (sol_z t Ht i true ltac:(lia)) as Q. rewrite champ_plein0 in Q by auto. exact Q. Qed.
Lemma sol_d j : (j<6)%nat -> solV fz gz (dz j) (-h) h. Proof. intros J t Ht i Hi. pose proof (sol_z t Ht (9+6*j+i)%nat false ltac:(lia)) as Q. rewrite champ_plein1 in Q by auto. exact Q. Qed.
Lemma z00 i s : zz_ 0 i s = xP c x M i s. Proof. unfold zz_. replace (0/h) with 0 by (unfold Rdiv; ring). apply Y0. Qed.
Lemma I0 : -h<0<h. Proof. lra. Qed.
Lemma parz t : -h<t<h -> par (gz t) (fz t).
Proof. intro Ht. pose proof (fun i H => par_cst _ _ _ sol_f t 0 i Ht I0 H) as Pf. pose proof (fun i H => par_cst _ _ _ sol_g t 0 i Ht I0 H) as Pg. destruct Pc as [P1 [P2 P3]]. unfold par. rewrite !Pf,!Pg by lia. unfold fz,gz. rewrite !z00,!xP_lt by lia. auto. Qed.
(* la difference est la combinaison des colonnes *)
Theorem dif t : -h<t<h -> forall i, (i<6)%nat -> gz t i = fz t i+som 6 (fun j => w j*dz j t i).
Proof. intros Ht i Hi. assert (Q: -gz t i+fz t i = -som 6 (fun j => w j*dz j t i)); [|lra].
 replace (-som 6 (fun j => w j*dz j t i)) with (som 6 (fun j => -w j*dz j t i)) by (cbn [som]; ring).
 replace (-gz t i+fz t i) with (fz t i-gz t i) by ring.
 apply (uniV fz gz (fun t k => fz t k-gz t k) (fun t k => som 6 (fun j => -w j*dz j t k)) (-h) h 0); try lia; auto using sol_f,sol_g,I0.
 - intros z Hz k Hk. rewrite <- F_L. apply dsub. apply (sol_f z Hz k); lia. apply (sol_g z Hz k); lia. destruct (parz z Hz) as [p1 [p2 p3]]. repeat split; symmetry; assumption.
 - intros z Hz k Hk. rewrite L_som. apply (som_der 6 (fun t j => -w j*dz j t k)). intros j Hj. apply dsca. apply (sol_d j Hj z Hz k Hk).
 - intros k Hk. cbv beta. unfold fz,gz. rewrite !z00,!xP_lt by lia. rewrite (E k Hk). cbn [som]. unfold dz. rewrite !z00,!xP_ge by auto. ring. Qed.
End Pas.
