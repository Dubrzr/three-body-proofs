(* Un pas : le flot, la difference de deux mouvements voisins, la variation le long d'un mouvement. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Ranalysis5. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog2 Pas2 Boule2 Champ2. Import ListNotations. Open Scope R_scope.
Definition r3 (x:vec) := x 0%nat*x 0%nat+x 1%nat*x 1%nat. Definition r2 (x:vec) := x 2%nat*x 2%nat+x 3%nat*x 3%nat. Definition r1 (x:vec) := X1 x*X1 x+Y1 x*Y1 x.
Definition bonp (g r:R) := 0<g /\ g*g*r = 1.
Definition bonG (x:vec) := bonp (x 8%nat) (r3 x) /\ bonp (x 9%nat) (r2 x) /\ bonp (x 10%nat) (r1 x).
Definition net (s:vec) := 0<r3 s /\ 0<r2 s /\ 0<r1 s.
Definition full (s:vec) : vec := fun i => match i with 8 => /sqrt (r3 s) | 9 => /sqrt (r2 s) | 10 => /sqrt (r1 s) | _ => s i end%nat.
Lemma bonp_inv r : 0<r -> bonp (/sqrt r) r. Proof. intro H. pose proof (sqrt_lt_R0 r H) as S. pose proof (sqrt_sqrt r (Rlt_le _ _ H)) as Q. split. now apply Rinv_0_lt_compat. rewrite <- Q at 3. field. lra. Qed.
Lemma bonp_u g r : bonp g r -> 0<r /\ g = /sqrt r.
Proof. intros [G E]. assert (R0: 0<r). { apply Rnot_le_lt. intro N. assert (g*g*r<=0) by nra. lra. } split; auto. pose proof (sqrt_lt_R0 r R0) as S. pose proof (sqrt_sqrt r (Rlt_le _ _ R0)) as Q. set (u := sqrt r) in *. rewrite <- Q in E. assert (P: g*u = 1). { assert (0<g*u) by (apply Rmult_lt_0_compat; auto). nra. } apply Rmult_eq_reg_r with u; [|lra]. rewrite Rinv_l by lra. exact P. Qed.
Lemma full_bon s : net s -> bonG (full s). Proof. intros [A [B C]]. repeat split; try apply (bonp_inv _ A); try apply (bonp_inv _ B); apply (bonp_inv _ C). Qed.
Lemma bon_full x : bonG x -> net x /\ forall i, x i = full x i.
Proof. intros [A [B C]]. apply bonp_u in A as [A1 A2]. apply bonp_u in B as [B1 B2]. apply bonp_u in C as [C1 C2]. split. repeat split; auto. intro i. cas i 11%nat; cbn [full]; auto. Qed.
Lemma full_lt s i : (i<8)%nat -> full s i = s i. Proof. intro H. cas i 8%nat; try lia; reflexivity. Qed.
Lemma net_ext s s' : (forall i, (i<4)%nat -> s i = s' i) -> net s -> net s'.
Proof. intros H [A [B C]]. unfold net,r3,r2,r1,X1,Y1 in *. rewrite <- !H by lia. auto. Qed.
Lemma full_ext s s' : (forall i, (i<8)%nat -> s i = s' i) -> forall i, (i<11)%nat -> full s i = full s' i.
Proof. intros H i Hi. cas i 11%nat; try lia; cbn [full]; unfold r3,r2,r1,X1,Y1; rewrite ?H by lia; reflexivity. Qed.
(* solutions *)
Definition solB (f:R->vec) A B := forall t, A<t<B -> forall i, (i<11)%nat -> is_derive (fun t => f t i) t (F (f t) i).
Definition solV (f g u:R->vec) A B := forall t, A<t<B -> forall i, (i<11)%nat -> is_derive (fun t => u t i) t (L (f t) (g t) (u t) i).
Definition pe (x x':vec) : env R := fun i s => if s then x' i else x i.
Notation solP := (sol 11 p_base (oo o_base)).
Lemma pair_sol f g A B : solB f A B -> solB g A B -> solP (fun t => pe (f t) (g t)) A B.
Proof. intros H K t Ht i s Hi. rewrite champ_base by auto. destruct s; [apply (K t Ht i Hi)|apply (H t Ht i Hi)]. Qed.
Lemma sol_comp z A B s : solP z A B -> solB (fun t i => z t i s) A B.
Proof. intros H t Ht i Hi. pose proof (H t Ht i s Hi) as D. rewrite champ_base in D by auto. exact D. Qed.
Lemma opB : okp 11 p_base. Proof. apply okpb_ok,okB. Qed.
Lemma ooB i : (i<11)%nat -> (oo o_base i<length p_base+11)%nat. Proof. apply oo_ok; apply okB. Qed.
Lemma uniB f g A B t0 : solB f A B -> solB g A B -> A<t0<B -> (forall i, (i<11)%nat -> f t0 i = g t0 i) -> forall t, A<t<B -> forall i, (i<11)%nat -> f t i = g t i.
Proof. intros H K H0 E t Ht i Hi. apply (unicite 11 p_base (oo o_base) opB ooB _ _ A B t0 (pair_sol f f A B H H) (pair_sol g g A B K K) H0) with (t := t) (s := false); auto. intros j s Hj. destruct s; apply E; auto. Qed.
(* le programme a une difference sert a l'unicite pour l'equation lineaire *)
Definition pu (x x' u:vec) : env R := fun i s => if Nat.ltb i 11 then if s then x' i else x i else u (i-11)%nat.
Lemma pu_lt x x' u i s : (i<11)%nat -> pu x x' u i s = if s then x' i else x i. Proof. intro H. unfold pu. now replace (Nat.ltb i 11) with true by (symmetry; now apply Nat.ltb_lt). Qed.
Lemma pu_ge x x' u i s : pu x x' u (11+i)%nat s = u i. Proof. unfold pu. replace (Nat.ltb (11+i) 11) with false by (symmetry; apply Nat.ltb_ge; lia). f_equal. lia. Qed.
Lemma opU : okp 22 p_un. Proof. apply okpb_ok,okU. Qed.
Lemma ooU i : (i<22)%nat -> (oo o_un i<length p_un+22)%nat. Proof. apply oo_ok; apply okU. Qed.
Lemma sol_pu f g u A B : solB f A B -> solB g A B -> solV f g u A B -> sol 22 p_un (oo o_un) (fun t => pu (f t) (g t) (u t)) A B.
Proof. intros H K U t Ht i s Hi. destruct (Nat.lt_ge_cases i 11) as [Q|Q].
 - rewrite champ_un0 by auto. apply (is_derive_ext (fun t => if s then g t i else f t i)). intro; now rewrite pu_lt by auto. rewrite (F_ext _ (if s then g t else f t)) by (intros k Hk; rewrite pu_lt by auto; destruct s; reflexivity). destruct s; [exact (K t Ht i Q)|exact (H t Ht i Q)].
 - replace i with (11+(i-11))%nat by lia. set (j := (i-11)%nat). assert (J: (j<11)%nat) by (unfold j; lia). rewrite champ_un1 by auto. apply (is_derive_ext (fun t => u t j)). intro; now rewrite pu_ge. rewrite (L_ext2 _ _ (f t) (g t)); [|intros k Hk; now rewrite pu_lt by auto..]. rewrite (L_ext _ _ _ (u t)) by (intros k Hk; now rewrite pu_ge). apply U; auto. Qed.
Lemma uniV f g u w A B t0 : solB f A B -> solB g A B -> solV f g u A B -> solV f g w A B -> A<t0<B -> (forall i, (i<11)%nat -> u t0 i = w t0 i) -> forall t, A<t<B -> forall i, (i<11)%nat -> u t i = w t i.
Proof. intros H K U W H0 E t Ht i Hi. pose proof (unicite 22 p_un (oo o_un) opU ooU _ _ A B t0 (sol_pu f g u A B H K U) (sol_pu f g w A B H K W) H0) as Q. specialize (Q ltac:(intros j s Hj; cbv beta; unfold pu; destruct (Nat.ltb_spec j 11); auto; apply E; lia) t Ht (11+i)%nat false ltac:(lia)). cbv beta in Q. now rewrite !pu_ge in Q. Qed.
(* derivees en termes de reels ordinaires *)
Lemma dadd (f g:R->R) (t a b:R) : is_derive f t a -> is_derive g t b -> is_derive (fun t => f t+g t) t (a+b). Proof. intros. now apply (is_derive_plus (V:=R_NormedModule) f g). Qed.
Lemma dsub (f g:R->R) (t a b:R) : is_derive f t a -> is_derive g t b -> is_derive (fun t => f t-g t) t (a-b). Proof. intros. now apply (is_derive_minus (V:=R_NormedModule) f g). Qed.
Lemma dmul (f g:R->R) (t a b:R) : is_derive f t a -> is_derive g t b -> is_derive (fun t => f t*g t) t (a*g t+f t*b). Proof. intros H K. apply (is_derive_mult f g t a b H K). intros; apply Rmult_comm. Qed.
Lemma dcst (c t:R) : is_derive (fun _:R => c) t 0. Proof. apply (is_derive_const (V:=R_NormedModule)). Qed.
Lemma dopp (f:R->R) (t a:R) : is_derive f t a -> is_derive (fun t => -f t) t (-a). Proof. intros. now apply (is_derive_opp (V:=R_NormedModule) f). Qed.
Lemma dsca (f:R->R) (c t a:R) : is_derive f t a -> is_derive (fun t => c*f t) t (c*a). Proof. intros. now apply (is_derive_scal f). Qed.
Lemma dval (f:R->R) (t a b:R) : is_derive f t a -> a = b -> is_derive f t b. Proof. now intros H <-. Qed.
(* la relation g^2 r^2 = 1 se conserve *)
Lemma cont_der (f:R->R) t l : is_derive f t l -> continuous f t. Proof. intro H. apply (ex_derive_continuous f). now exists l. Qed.
Lemma bon_paire (g x y u v:R->R) A B t0 : (forall t, A<t<B -> is_derive g t (-((x t*u t+y t*v t)*(g t*(g t*g t)))) /\ is_derive x t (u t) /\ is_derive y t (v t) /\ continuous u t /\ continuous v t) ->
  A<t0<B -> bonp (g t0) (x t0*x t0+y t0*y t0) -> forall t, A<t<B -> bonp (g t) (x t*x t+y t*y t).
Proof. intros H H0 [G0 E0] t1 H1. set (w := fun t => g t*g t*(x t*x t+y t*y t)-1). set (c := fun t => -(2*(g t*g t*(x t*u t+y t*v t)))).
 assert (Dw: forall t, A<t<B -> is_derive w t (c t*w t)). { intros t Ht. destruct (H t Ht) as [d1 [d2 [d3 _]]]. unfold w. eapply dval. apply dsub; [|apply dcst]. apply (dmul (fun t => g t*g t) (fun t => x t*x t+y t*y t)). apply (dmul g g); eassumption. apply (dadd (fun t => x t*x t) (fun t => y t*y t)). apply (dmul x x); eassumption. apply (dmul y y); eassumption. unfold c,w. ring. }
 assert (W: forall t, A<t<B -> w t = 0).
 { intros t Ht. set (a := Rmin t0 t). set (b := Rmax t0 t). assert (Hab: A<a /\ b<B /\ a<=b /\ a<=t0<=b /\ a<=t<=b) by (unfold a,b,Rmin,Rmax; destruct (Rle_dec t0 t); lra). destruct Hab as [Aa [Bb [ab [t0ab tab]]]].
   destruct (majf c a b ab) as [K [K0 HK]]. { intros z Hz. destruct (H z ltac:(lra)) as [d1 [d2 [d3 [d4 d5]]]]. pose proof (cont_der _ _ _ d1) as c1. pose proof (cont_der _ _ _ d2) as c2. pose proof (cont_der _ _ _ d3) as c3. unfold c. apply (continuous_opp (V:=R_NormedModule)). apply (continuous_mult (fun _ => 2)). apply continuous_const. apply (continuous_mult (fun t => g t*g t) (fun t => x t*u t+y t*v t)). now apply (continuous_mult g g). apply (continuous_plus (V:=R_NormedModule) (fun t => x t*u t) (fun t => y t*v t)). now apply (continuous_mult x u). now apply (continuous_mult y v). }
   pose proof (gron (fun t => w t*w t) (fun t => 2*c t*(w t*w t)) (2*K) a b t0 t ltac:(lra) t0ab tab) as Q. cbv beta in Q.
   assert (P: w t*w t<=0). { apply Q. - intros z Hz. eapply dval. apply (dmul w w); apply Dw; lra. ring.
     - intros z Hz. pose proof (HK z Hz) as h1. assert (h2: 0<=w z*w z) by nra. rewrite !Rabs_mult,(Rabs_right 2) by lra. rewrite <- Rabs_mult,(Rabs_right (w z*w z)) by lra. apply Rmult_le_compat_r; auto. lra. - replace (w t0) with 0. ring. unfold w. rewrite E0. ring. }
   nra. }
 assert (E1: g t1*g t1*(x t1*x t1+y t1*y t1) = 1) by (pose proof (W t1 H1) as Q; unfold w in Q; lra). split; auto.
 assert (NZ: forall t, A<t<B -> g t<>0). { intros t Ht Z. pose proof (W t Ht) as Q. unfold w in Q. rewrite Z in Q. lra. }
 destruct (Rlt_le_dec 0 (g t1)) as [P|P]; auto. exfalso. assert (Gn: g t1<0) by (destruct P; auto; exfalso; now apply (NZ t1)).
 assert (CC: forall t, A<t<B -> continuity_pt g t). { intros t Ht. apply continuity_pt_filterlim. destruct (H t Ht) as [d1 _]. exact (cont_der _ _ _ d1). }
 destruct (Rtotal_order t0 t1) as [L|[L|L]]. - destruct (IVT_interv (fun t => -g t) t0 t1) as [z [Hz Ez]]; try lra. intros t Ht. apply (continuity_pt_opp g). apply CC. lra. apply (NZ z). lra. lra. - subst t1. lra.
 - destruct (IVT_interv g t1 t0) as [z [Hz Ez]]; try lra. intros t Ht. apply CC. lra. apply (NZ z); lra. Qed.
Lemma solB_cont f A B t i : solB f A B -> A<t<B -> (i<11)%nat -> continuous (fun t => f t i) t. Proof. intros H Ht Hi. eapply cont_der. now apply H. Qed.
Lemma bon_flot f A B t0 : solB f A B -> A<t0<B -> bonG (f t0) -> forall t, A<t<B -> bonG (f t).
Proof. intros H H0 [P1 [P2 P3]] t Ht. assert (C: forall t i, A<t<B -> (i<11)%nat -> continuous (fun t => f t i) t) by (intros; eapply solB_cont; eauto).
 assert (Pl: forall (a b:R->R) t, continuous a t -> continuous b t -> continuous (fun t => a t+b t) t) by (intros; now apply (continuous_plus (V:=R_NormedModule) a b)).
 split; [|split].
 - apply (bon_paire (fun t => f t 8%nat) (fun t => f t 0%nat) (fun t => f t 1%nat) (fun t => f t 4%nat) (fun t => f t 5%nat) A B t0); auto. intros z Hz. split; [|split; [|split; [|split]]]; try (apply C; auto; lia). eapply dval. apply (H z Hz 8%nat). lia. cbn [F]. unfold facR,s3,G3,q3. ring. apply (H z Hz 0%nat); lia. apply (H z Hz 1%nat); lia.
 - apply (bon_paire (fun t => f t 9%nat) (fun t => f t 2%nat) (fun t => f t 3%nat) (fun t => f t 6%nat) (fun t => f t 7%nat) A B t0); auto. intros z Hz. split; [|split; [|split; [|split]]]; try (apply C; auto; lia). eapply dval. apply (H z Hz 9%nat). lia. cbn [F]. unfold facR,s2,G2,q2. ring. apply (H z Hz 2%nat); lia. apply (H z Hz 3%nat); lia.
 - apply (bon_paire (fun t => f t 10%nat) (fun t => X1 (f t)) (fun t => Y1 (f t)) (fun t => U1 (f t)) (fun t => V1 (f t)) A B t0); auto. intros z Hz. split; [|split; [|split; [|split]]]; try (unfold U1,V1; apply Pl; apply C; auto; lia). eapply dval. apply (H z Hz 10%nat). lia. cbn [F]. unfold facR,s1,G1,q1. ring.
   unfold X1,U1. apply (dadd (fun t => f t 0%nat) (fun t => f t 2%nat)). apply (H z Hz 0%nat); lia. apply (H z Hz 2%nat); lia. unfold Y1,V1. apply (dadd (fun t => f t 1%nat) (fun t => f t 3%nat)). apply (H z Hz 1%nat); lia. apply (H z Hz 3%nat); lia. Qed.
