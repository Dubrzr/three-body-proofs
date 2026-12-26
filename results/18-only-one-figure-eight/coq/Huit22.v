(* Existence d'une vraie solution qui suit la suite des pas : on recolle les series de Taylor. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Huit5 Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Val Ech Point2 Repere Mono Pasok Pasok3 Coupe Depart ProgH Huit1 Huit2 Huit3 Huit4 Huit10 Huit11 Huit12 Huit13 Huit14 Huit16. Import ListNotations. Open Scope R_scope.
Lemma Fh_ext x x' i : (i<12)%nat -> eg12 x x' -> Fh x i = Fh x' i.
Proof. intros Hi H. unfold eg12 in H. unfold Fh. rewrite (H 0%nat),(H 1%nat),(H 2%nat),(H 3%nat),(H 4%nat),(H 5%nat),(H 6%nat),(H 7%nat),(H 8%nat),(H 9%nat),(H 10%nat),(H 11%nat) by lia. reflexivity. Qed.
Lemma eg_sym x x' : eg12 x x' -> eg12 x' x. Proof. intros H i Hi. symmetry. now apply H. Qed.
Lemma eg_tr x y z : eg12 x y -> eg12 y z -> eg12 x z. Proof. intros H K i Hi. now rewrite H,K by auto. Qed.
(* recollement de deux solutions *)
Definition rec2 (f g:R->vec) (s t:R) : vec := if Rle_dec t s then f t else g t.
Lemma recol f g A1 B1 A2 B2 s : solF f A1 B1 -> solF g A2 B2 -> A1<s<B1 -> A2<s<B2 -> eg12 (f s) (g s) -> solF (rec2 f g s) A1 B2.
Proof. intros H K H1 H2 E t Ht i Hi. destruct (Rtotal_order t s) as [L|[->|G]].
 - unfold rec2 at 2. destruct (Rle_dec t s); [|lra]. apply (is_derive_ext_loc (fun t => f t i)). exists (mkposreal (s-t) ltac:(lra)). intros y Hy. unfold rec2. change (Rabs (y-t)<s-t) in Hy. apply Rabs_def2 in Hy. destruct (Rle_dec y s); [reflexivity|lra]. apply H; auto; lra.
 - unfold rec2 at 2. destruct (Rle_dec s s); [|lra]. apply (is_derive_ext (fun t => if Rle_dec t s then f t i else g t i)). intro y. unfold rec2. destruct (Rle_dec y s); reflexivity. apply colle. now apply E. now apply H. rewrite (Fh_ext _ _ i Hi E). now apply K.
 - unfold rec2 at 2. destruct (Rle_dec t s); [lra|]. apply (is_derive_ext_loc (fun t => g t i)). exists (mkposreal (t-s) ltac:(lra)). intros y Hy. unfold rec2. change (Rabs (y-t)<t-s) in Hy. apply Rabs_def2 in Hy. destruct (Rle_dec y s); [lra|reflexivity]. apply K; auto; lra. Qed.
Lemma dur_pos l : forall X C X' C', suiteD l X C = Some (X',C') -> 0<=dur l.
Proof. induction l as [|c l IH]; intros X C X' C' S; cbn [suiteD dur] in *. lra. destruct (ser c X) as [[V w]|]; [|discriminate]. destruct (serD c (map plat X++C)) as [[V2 w2]|]; [|discriminate]. destruct (bonpas c) eqn:Bp; [|discriminate]. destruct (constS c) eqn:Cs; [|discriminate]. destruct (bonS (fin (sS c) 0%bigZ)) eqn:Bs; [|discriminate]. cbn [andb] in S. destruct (monte (sD c) (fin (sS c) 0%bigZ) V w deux); [|discriminate].
 pose proof (IH _ _ _ _ S). pose proof (sg01 c Cs Bs). pose proof (hc0 c Bp). assert (0<=hc c*sgr c) by (apply Rmult_le_pos; lra). lra. Qed.
(* on prolonge vers l'arriere une solution qui part de l'etat final *)
Theorem prolonge l : forall X C X' C' u v x (g:R->vec) a b, Rabs u<=1 -> Rabs v<=1 -> RX X u v x -> suiteD l X C = Some (X',C') -> solF g a b -> a<0<b -> eg12 (g 0) (etl l x) ->
 exists z a', a'<0 /\ solF z a' (dur l+b) /\ eg12 (z 0) x /\ forall t, 0<=t<b -> eg12 (z (dur l+t)) (g t).
Proof. induction l as [|c l IH]; intros X C X' C' u v x g a b bu bv Ix S Sg ab E0; cbn [suiteD etl dur] in *.
 - exists g,a. rewrite Rplus_0_l. split; [lra|split; [exact Sg|split; [exact E0|]]]. intros t Ht. rewrite Rplus_0_l. intros i Hi. reflexivity.
 - destruct (ser c X) as [[V w]|] eqn:Se; [|discriminate]. destruct (serD c (map plat X++C)) as [[V2 w2]|]; [|discriminate]. destruct (bonpas c) eqn:Bp; [|discriminate]. destruct (constS c) eqn:Cs; [|discriminate]. destruct (bonS (fin (sS c) 0%bigZ)) eqn:Bs; [|discriminate]. cbn [andb] in S. destruct (monte (sD c) (fin (sS c) 0%bigZ) V w deux); [|discriminate].
   pose proof (sg01 c Cs Bs) as s01. pose proof (hc0 c Bp) as h0. destruct (IH _ _ _ _ u v (et c x (sgr c)) g a b bu bv (RX_pas c X V w u v x Bp Cs Bs Se bu bv Ix) S Sg ab E0) as [z1 [a1 [a10 [Sz [E1 E2]]]]]. pose proof (dur_pos _ _ _ _ _ S) as d0.
   pose proof (et_sol c X V w u v x Bp Se bu bv Ix) as Sf. set (h := hc c) in *. set (s := h*sgr c) in *. assert (Hs: 0<s<h) by (unfold s; split; [apply Rmult_lt_0_compat; lra|nra]). assert (es: s/h = sgr c) by (unfold s; field; lra).
   pose proof (solF_dec _ _ _ s Sz) as Sz'. assert (J: eg12 (et c x (s/h)) (z1 (s-s))). { rewrite es. replace (s-s) with 0 by ring. now apply eg_sym. }
   exists (rec2 (fun t => et c x (t/h)) (fun t => z1 (t-s)) s),(-h). split; [lra|]. split; [|split].
   + replace (s+dur l+b) with (dur l+b+s) by ring. apply (recol _ _ (-h) h (a1+s) (dur l+b+s) s Sf Sz'); auto; lra.
   + intros i Hi. unfold rec2. destruct (Rle_dec 0 s); [|lra]. replace (0/h) with 0 by (field; lra). apply et0.
   + intros t Ht. unfold rec2. destruct (Rle_dec (s+dur l+t) s) as [L|N].
     * assert (dur l = 0) by lra. assert (t = 0) by lra. subst t. replace (s+dur l+0) with s by lra. apply (eg_tr _ _ _ J). replace (s-s) with (dur l+0) by lra. apply E2. lra.
     * replace (s+dur l+t-s) with (dur l+t) by ring. now apply E2. Qed.
(* le long de la suite des pas, la derivee de l'aire reste positive *)
Lemma haut (z:R->vec) (A B:R) (Sz:solF z A B) (A0:A<0) l : forall X C X' C' s u v x, 0<=s -> s+dur l<B -> eg12 (z s) x -> Rabs u<=1 -> Rabs v<=1 -> RX X u v x -> suiteD l X C = Some (X',C') -> forall t, s<=t<=s+dur l -> l<>[] -> 0<dpR (z t).
Proof. induction l as [|c l IH]; intros X C X' C' s u v x Hs HB E bu bv Ix S t Ht Hl. now elim Hl. cbn [suiteD dur] in *.
 destruct (ser c X) as [[V w]|] eqn:Se; [|discriminate]. destruct (serD c (map plat X++C)) as [[V2 w2]|]; [|discriminate]. destruct (bonpas c) eqn:Bp; [|discriminate]. destruct (constS c) eqn:Cs; [|discriminate]. destruct (bonS (fin (sS c) 0%bigZ)) eqn:Bs; [|discriminate]. cbn [andb] in S. destruct (monte (sD c) (fin (sS c) 0%bigZ) V w deux) eqn:M; [|discriminate].
 pose proof (sg01 c Cs Bs) as s01. pose proof (hc0 c Bp) as h0. pose proof (dur_pos _ _ _ _ _ S) as d0. set (h := hc c) in *. assert (hs: 0<h*sgr c) by (apply Rmult_lt_0_compat; lra).
 destruct (Rle_dec t (s+h*sgr c)) as [L|N].
 - set (th := (t-s)/(h*sgr c)). assert (Hth: 0<=th<=1). { unfold th. split. apply Rle_mult_inv_pos; lra. apply (Rmult_le_reg_r (h*sgr c)); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
   assert (Et: s+h*(sgr c*th) = t) by (unfold th; field; split; lra). pose proof (monte_ok z A B u v (solF_h _ _ _ Sz) A0 bu bv c X V w s Bp Se (RX_inv z X u v x s Ix E) Hs (sD c) _ (sgr c) deux ltac:(intros u2 H2; now apply dsg) s01 M couvre2 th Hth) as Q. fold h in Q. rewrite Et in Q. apply Q. lra.
 - destruct l as [|c' l']. cbn [dur] in Ht. lra. refine (IH _ _ _ _ (s+h*sgr c) u v (et c x (sgr c)) _ _ _ bu bv (RX_pas c X V w u v x Bp Cs Bs Se bu bv Ix) S t _ _); try lra; [|discriminate]. apply (z_et z A B Sz c X V w u v x s Bp Se bu bv Ix); auto; fold h; lra. Qed.
