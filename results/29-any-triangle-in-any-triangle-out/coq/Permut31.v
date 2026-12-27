(* Changer le nom des etoiles : echanger 1 et 3, ou 2 et 3.  Tout ce qui precede se transporte. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Topo1 Vis Prog26 Outil26 Flot26 Base30 Chaine30 Conc30 Exis30 Euler30 Prog30 Flot30 Conv30 Etat30 Limite30 Rot30 Taille30 Triple30 Lcb30 Paire30 Corde30 Bornes30 Spin31 Exis31 Conc31 Rel31 Cordes31 Bornes31 Creux31 Vol30 Passage31. Open Scope R_scope.
(* A : echange 1 et 3 ;  B : echange 2 et 3 *)
Definition pA (x:vec) : vec := fun i => match i with 0%nat => x 2%nat | 1%nat => x 3%nat | 2%nat => x 0%nat | 3%nat => x 1%nat | 4%nat => x 6%nat | 5%nat => x 7%nat | 6%nat => x 4%nat | 7%nat => x 5%nat | 8%nat => -x 9%nat | 9%nat => x 8%nat
 | 10%nat => x 12%nat | 11%nat => x 13%nat | 12%nat => x 10%nat | 13%nat => x 11%nat | 14%nat => x 15%nat | 15%nat => x 14%nat | 16%nat => x 16%nat | 17%nat => x 19%nat | 18%nat => x 18%nat | 19%nat => x 17%nat | 21%nat => x 21%nat | 22%nat => x 22%nat | 23%nat => -x 24%nat | 24%nat => x 23%nat | _ => x i end.
Definition pA' (x:vec) : vec := fun i => match i with 0%nat => x 2%nat | 1%nat => x 3%nat | 2%nat => x 0%nat | 3%nat => x 1%nat | 4%nat => x 6%nat | 5%nat => x 7%nat | 6%nat => x 4%nat | 7%nat => x 5%nat | 8%nat => x 9%nat | 9%nat => -x 8%nat | 21%nat => x 21%nat | 22%nat => x 22%nat | 23%nat => x 24%nat | 24%nat => -x 23%nat | _ => x i end.
Definition pB (x:vec) : vec := fun i => match i with 0%nat => x 0%nat-x 2%nat | 1%nat => x 1%nat-x 3%nat | 2%nat => -x 2%nat | 3%nat => -x 3%nat | 4%nat => x 8%nat | 5%nat => x 9%nat | 6%nat => -x 7%nat | 7%nat => x 6%nat | 8%nat => x 4%nat | 9%nat => x 5%nat
 | 10%nat => x 10%nat-x 12%nat | 11%nat => x 11%nat-x 13%nat | 12%nat => -x 12%nat | 13%nat => -x 13%nat | 14%nat => x 16%nat | 15%nat => x 15%nat | 16%nat => x 14%nat | 17%nat => x 17%nat | 18%nat => x 19%nat | 19%nat => x 18%nat | 21%nat => (x 21%nat+x 24%nat-x 22%nat+x 23%nat)/2 | 22%nat => (x 21%nat+x 24%nat+x 22%nat-x 23%nat)/2 | 23%nat => (x 21%nat-x 24%nat+x 22%nat+x 23%nat)/2 | 24%nat => (x 22%nat+x 23%nat-x 21%nat+x 24%nat)/2 | _ => x i end.
Definition pB' (x:vec) : vec := fun i => match i with 0%nat => x 0%nat-x 2%nat | 1%nat => x 1%nat-x 3%nat | 2%nat => -x 2%nat | 3%nat => -x 3%nat | 4%nat => x 8%nat | 5%nat => x 9%nat | 6%nat => x 7%nat | 7%nat => -x 6%nat | 8%nat => x 4%nat | 9%nat => x 5%nat | 21%nat => (x 21%nat-x 24%nat+x 22%nat+x 23%nat)/2 | 22%nat => (x 22%nat+x 23%nat-x 21%nat+x 24%nat)/2 | 23%nat => (x 21%nat+x 24%nat-x 22%nat+x 23%nat)/2 | 24%nat => (x 21%nat+x 24%nat+x 22%nat-x 23%nat)/2 | _ => x i end.
Definition eA e := match e with 0%nat => 1%nat | 1%nat => 0%nat | _ => 2%nat end. Definition eB e := match e with 0%nat => 2%nat | 1%nat => 1%nat | _ => 0%nat end.
Lemma nr_op a b : nr (-a) (-b) = nr a b. Proof. unfold nr. f_equal. ring. Qed.
Lemma nsA e x : (e<3)%nat -> ns e (pA x) = ns (eA e) x. Proof. revert e. apply t3; unfold ns; cbn [s1 s2 pA eA]; auto. rewrite <- nr_op. f_equal; ring. Qed.
Lemma nsA' e x : (e<3)%nat -> ns e (pA' x) = ns (eA e) x. Proof. revert e. apply t3; unfold ns; cbn [s1 s2 pA' eA]; auto. rewrite <- nr_op. f_equal; ring. Qed.
Lemma nsB e x : (e<3)%nat -> ns e (pB x) = ns (eB e) x. Proof. revert e. apply t3; unfold ns; cbn [s1 s2 pB eB]; auto. apply nr_op. f_equal; ring. Qed.
Lemma nsB' e x : (e<3)%nat -> ns e (pB' x) = ns (eB e) x. Proof. revert e. apply t3; unfold ns; cbn [s1 s2 pB' eB]; auto. apply nr_op. f_equal; ring. Qed.
Lemma eAl e : (e<3)%nat -> (eA e<3)%nat /\ eA (eA e) = e. Proof. revert e. apply t3; cbn; split; auto; lia. Qed.
Lemma eBl e : (e<3)%nat -> (eB e<3)%nat /\ eB (eB e) = e. Proof. revert e. apply t3; cbn; split; auto; lia. Qed.
(* une transformation tau des points releves, qui envoie les masses n1 n2 n3 sur m1 m2 m3 *)
Section T.
Variables (m1 m2 m3 n1 n2 n3:R) (ta si:vec->vec) (pe:nat->nat).
Record perm := { p_ext : forall x y, ext10 x y -> ext10 (ta x) (ta y); p_rel : forall x, rel x -> rel (ta x); p_rel' : forall x, rel x -> rel (si x);
 p_dot : forall e, (e<3)%nat -> exists f, (f<3)%nat /\ forall x y, l1 e (ta x)*l1 e (ta y)+l2 e (ta x)*l2 e (ta y) = l1 f x*l1 f y+l2 f x*l2 f y;
 p_K : forall u, Kq m1 m2 m3 (ta u) = Kq n1 n2 n3 u; p_K' : forall u, Kq n1 n2 n3 (si u) = Kq m1 m2 m3 u; p_W : forall dl x, W m1 m2 m3 dl (ta x) = W n1 n2 n3 dl x; p_W' : forall dl x, W n1 n2 n3 dl (si x) = W m1 m2 m3 dl x;
 p_d : forall x y, ext4 (dfr (ta x) (ta y)) (ta (dfr x y)); p_inv : forall x, ext10 (ta (si x)) x; p_n : forall e x, (e<3)%nat -> (pe e<3)%nat /\ pe (pe e) = e /\ ns e (si x) = ns (pe e) x /\ ns e (ta x) = ns (pe e) x;
 p_v : forall x, ext4 (vt (si x)) (si (vt x)); p_e4 : forall x y, ext4 x y -> ext4 (ta x) (ta y) /\ ext4 (si x) (si y);
 p_dq : forall x i, (i<21)%nat -> dq30 (si x) i = si (dq30 x) i; p_der : forall (f:R->vec) l t, (forall i, (i<21)%nat -> is_derive (fun t => f t i) t (l i)) -> forall i, (i<21)%nat -> is_derive (fun t => si (f t) i) t (si l i);
 p_coh : forall x, Coh x -> Coh (si x); p_m : forall x, x 17%nat = m1 /\ x 18%nat = m2 /\ x 19%nat = m3 -> si x 17%nat = n1 /\ si x 18%nat = n2 /\ si x 19%nat = n3 /\ si x 20%nat = x 20%nat;
 p_acc : forall x i, (i<4)%nat -> acc m1 m2 m3 0 (ta x) i = ta (acc n1 n2 n3 0 x) i; p_der4 : forall (f:R->vec) l t, (forall i, (i<4)%nat -> is_derive (fun t => f t i) t (l i)) -> forall i, (i<4)%nat -> is_derive (fun t => ta (f t) i) t (ta l i);
 p_pr : forall x y e, (forall i, (i<4)%nat -> Rabs (x i-y i)<=e) -> forall i, (i<4)%nat -> Rabs (ta x i-ta y i)<=2*e /\ Rabs (si x i-si y i)<=2*e;
 p_xw : forall x y, exw x y -> exw (ta x) (ta y); p_xi : forall x y, xi (ta x) (ta y) = xi x y; p_sp : forall x, spr x -> spr (ta x) /\ spr (si x); p_iw : forall x, exw (ta (si x)) x; p_cw : forall (g:R->vec) t, cw4 g t -> cw4 (fun t => si (g t)) t }.
Hypothesis P : perm.
Lemma aS_p dl h X Y c : atteintS n1 n2 n3 dl h X Y c -> atteintS m1 m2 m3 dl h (ta X) (ta Y) c.
Proof. intros [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K eta e0) as [z [z0 Kz]]. exists z. split; auto. intros tau n A B. destruct (Kz tau n A B) as [Z [[[C1 C2] [C3 C4]] [H2 [H3 H4]]]]. exists (fun j => ta (Z j)). split; [split; [split|split]|split; [|split]].
 - intros j Hj. apply (p_rel P). now apply C1.
 - intros j e Hj He. destruct (p_dot P e He) as [f [Hf Ef]]. rewrite Ef. now apply C2.
 - intros j Hj. apply (p_sp P). now apply C3.
 - intros j Hj. rewrite (p_xi P). now apply C4.
 - split. apply (p_ext P). exact (proj1 H2). apply (p_xw P). exact (proj2 H2).
 - split. apply (p_ext P). exact (proj1 H3). apply (p_xw P). exact (proj2 H3).
 - eapply Rle_trans; [|exact H4]. right. unfold Chaine30.Cst. apply som_ext. intros j Hj. rewrite (p_W P). f_equal. f_equal. rewrite <- (p_K P). apply Kq_ext. apply (p_d P). Qed.
Lemma mv_p dl f A B : mv m1 m2 m3 dl f A B -> mv n1 n2 n3 dl (fun t => si (f t)) A B.
Proof. intros [S [AB [C [E1 [E2 [E3 E4]]]]]]. split; [|split; [exact AB|split; [now apply (p_coh P)|]]]. 2:{ destruct (p_m P (f 0) (conj E1 (conj E2 E3))) as [a [b [c d]]]. rewrite d. auto. }
 intros t Ht i Hi. rewrite ch_eq by auto. rewrite (p_dq P) by auto. apply (p_der P); auto. intros j Hj. now apply (sv_1 f A B S). Qed.
Lemma Dn_p h sg Tm Bm dl f A B T S : Dn m1 m2 m3 h sg Tm Bm dl f A B T S -> Dn n1 n2 n3 h sg Tm Bm dl (fun t => si (f t)) A B T S.
Proof. intros [Hm [AB [HT [En [DS [Mn [Nt [NT NB]]]]]]]]. assert (Kv: forall t, Kq n1 n2 n3 (vt (si (f t))) = Kq m1 m2 m3 (vt (f t))) by (intro t; rewrite (Kq_ext n1 n2 n3 _ _ (p_v P (f t))); apply (p_K' P)). split. now apply mv_p. split; auto. split; auto. split; [|split; [|split; [|split; [|split]]]].
 - intros t Ht. rewrite Kv,(p_W' P). now apply En.
 - intros t Ht. rewrite Kv. now apply DS.
 - destruct Mn as [Mn Rl]. split. intros a b c Ha Hb Hc. apply (Mn a b); auto. apply aS_p in Hc. exact (aS_ext m1 m2 m3 dl h _ _ _ _ c (conj (p_inv P (f a)) (p_iw P (f a))) (conj (p_inv P (f b)) (p_iw P (f b))) Hc).
   intros t Ht. destruct (Rl t Ht) as [[Ra Sa] Cw]. split; [split|]. now apply (p_rel' P). now apply (p_sp P). now apply (p_cw P f).
 - intros t Ht. destruct (Nt t Ht) as [e [He Hs]]. exists (pe e). destruct (p_n P e (f t) He) as [a [b _]]. split; auto. destruct (p_n P (pe e) (f t) a) as [_ [_ [-> _]]]. now rewrite b.
 - intros e He. destruct (p_n P e (f T) He) as [a [_ [-> _]]]. now apply NT.
 - intros t Ht e He. destruct (p_n P e (f t) He) as [a [_ [-> _]]]. now apply NB. Qed.
Lemma nw_p x v A B : nw n1 n2 n3 x v A B -> nw m1 m2 m3 (fun t => ta (x t)) (fun t => ta (v t)) A B.
Proof. intros H t Ht. destruct (H t Ht) as [Dx [Dv Ps]]. split; [|split]. now apply (p_der4 P). intros i Hi. rewrite (p_acc P) by auto. now apply (p_der4 P x) || now apply (p_der4 P v). intros e He. destruct (p_n P e (x t) He) as [a [_ [_ ->]]]. now apply Ps. Qed.
Lemma vol_p x v x' v' : vol n1 n2 n3 x v x' v' -> vol m1 m2 m3 (ta x) (ta v) (ta x') (ta v').
Proof. intros [X [V [A [B [tau [H [A0 [Ht [H0 H1]]]]]]]]]. exists (fun t => ta (X t)),(fun t => ta (V t)),A,B,tau. split. now apply nw_p. split; auto. split; auto. assert (Q: forall a b, (forall i, (i<4)%nat -> a i = b i) -> forall i, (i<4)%nat -> ta a i = ta b i) by (intros a b E; exact (proj1 (p_e4 P a b E))).
 split; intros i Hi; split; apply Q; auto; intros j Hj; first [apply (H0 j Hj)|apply (H1 j Hj)]. Qed.
End T.
