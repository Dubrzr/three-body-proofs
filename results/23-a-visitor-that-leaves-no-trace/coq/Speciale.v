(* Deux approches issues du meme plan restent proches ; instant ou une approche atteint une hauteur donnee. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux. Open Scope R_scope.
Lemma expl x y : x<=y -> exp x<=exp y. Proof. intros [H| ->]. now apply Rlt_le,exp_increasing. apply Rle_refl. Qed.
Definition DD (x y:vec) := (x 1%nat-y 1%nat)^2+(x 4%nat-y 4%nat)^2+(x 2%nat-y 2%nat)^2.
Section E.
Variable e : R. Hypothesis He : 0<e<1/2.
Notation Inv := (Inv e). Notation Inc := (Inc e).
Definition sg := sqrt e.
Lemma sg0 : 0<sg<1. Proof. unfold sg. split. apply sqrt_lt_R0; lra. rewrite <- sqrt_1. apply sqrt_lt_1; lra. Qed.
Lemma sg2 : sg*sg = e. Proof. apply sqrt_sqrt. lra. Qed.
Lemma wsg w : 0<w -> 4*e<=w^2 -> 2*sg<=w.
Proof. intros H K. rewrite <- sg2 in K. pose proof sg0. apply Rnot_lt_le. intro N. assert (w*w<2*sg*(2*sg)) by (apply Rmult_le_0_lt_compat; lra). lra. Qed.
Lemma app_x x : Inc x -> x 2%nat<=-2 -> app (x 6%nat) e sg (x 0%nat) (x 1%nat) (x 2%nat) (x 3%nat) (x 4%nat) (x 5%nat) (Fh x).
Proof. intros Ix Hz. pose proof (Inc_b e x Ix) as [V [P [B [R1 F1]]]]. pose proof (Inc_w e He x Ix Hz) as [W1 [W2 _]]. destruct Ix as [J [Z [H [L W]]]]. pose proof (kz e He x J) as K. rewrite Rabs_left in K by lra. destruct J as [Ur [r0 [k0 [Kr [M _]]]]].
 constructor; auto; try lra. split; auto. nra. now apply wsg. Qed.
Lemma dDD (p1 u1 z1 p2 u2 z2:R->R) t dp1 du1 dz1 dp2 du2 dz2 : is_derive p1 t dp1 -> is_derive u1 t du1 -> is_derive z1 t dz1 -> is_derive p2 t dp2 -> is_derive u2 t du2 -> is_derive z2 t dz2 ->
 is_derive (fun t => (p1 t-p2 t)^2+(u1 t-u2 t)^2+(z1 t-z2 t)^2) t (2*(p1 t-p2 t)*(dp1-dp2)+2*(u1 t-u2 t)*(du1-du2)+2*(z1 t-z2 t)*(dz1-dz2)).
Proof. intros. dv. ring. Qed.
Lemma dEx (D z1 z2:R->R) K t d w1 w2 : z1 t<>0 -> z2 t<>0 -> is_derive D t d -> is_derive z1 t w1 -> is_derive z2 t w2 -> is_derive (fun t => -(D t*exp (K*(/z1 t+/z2 t)))) t ((K*(w1/z1 t^2+w2/z2 t^2)*D t-d)*exp (K*(/z1 t+/z2 t))).
Proof. intros. dv. field. auto. Qed.
Lemma ik x : Inv x -> x 2%nat<=-2 -> x 5%nat^2<=/x 2%nat^2.
Proof. intros J Hz. destruct J as [_ [_ [k0 [K _]]]]. pose proof (pow2_ge_0 (x 0%nat)). pose proof (pow2_ge_0 (x 5%nat)). assert (0<x 2%nat^2) by nra. apply Rmult_le_reg_r with (x 2%nat^2); auto. rewrite Rinv_l by lra. rewrite <- K. apply Rmult_le_compat_l; lra. Qed.
Theorem proche x y s : Inc x -> Inc y -> x 6%nat = y 6%nat -> 0<=s -> (forall t, 0<=t<=s -> mv x t 2%nat<=-2) -> (forall t, 0<=t<=s -> mv y t 2%nat<=-2) -> DD (mv x s) (mv y s)<=exp (100/e)*DD x y.
Proof. intros Ix Iy Em s0 Zx Zy. pose proof sg0 as S0. pose proof sg2 as S2. set (K := 100/e). assert (K0: 0<K) by (unfold K; apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]).
 pose proof (proj1 Ix) as Jx. pose proof (proj1 Iy) as Jy.
 assert (Gx: forall t, 0<=t<=s -> Inc (mv x t)). { intros t Ht. apply (Inc_mv e He x t Ix (proj1 Ht)). intros a Ha. specialize (Zx a ltac:(lra)). lra. }
 assert (Gy: forall t, 0<=t<=s -> Inc (mv y t)). { intros t Ht. apply (Inc_mv e He y t Iy (proj1 Ht)). intros a Ha. specialize (Zy a ltac:(lra)). lra. }
 assert (Mm: forall t, 0<=t<=s -> mv x t 6%nat = mv y t 6%nat). { intros t Ht. assert (Q: forall v, Inv v -> mv v t 6%nat = v 6%nat). { intros v J. rewrite <- (mv_0 e He v J 6%nat ltac:(lia)). apply (cst0 (fun t => mv v t 6%nat) (-1) (s+1)); try lra. intros a _. exact (mv_d e He v a 6 J ltac:(lia)). } now rewrite !Q. }
 pose proof (croit (fun t => -(DD (mv x t) (mv y t)*exp (K*(/mv x t 2%nat+/mv y t 2%nat)))) (fun t => ((K*(mv x t 3%nat/mv x t 2%nat^2+mv y t 3%nat/mv y t 2%nat^2)*DD (mv x t) (mv y t)
   -(2*(mv x t 1%nat-mv y t 1%nat)*((mv x t 4%nat^3-mv x t 4%nat^2-4*mv x t 6%nat*mv x t 0%nat*mv x t 5%nat^3)-(mv y t 4%nat^3-mv y t 4%nat^2-4*mv y t 6%nat*mv y t 0%nat*mv y t 5%nat^3))+2*(mv x t 4%nat-mv y t 4%nat)*((-mv x t 1%nat*mv x t 4%nat^2)-(-mv y t 1%nat*mv y t 4%nat^2))+2*(mv x t 2%nat-mv y t 2%nat)*(mv x t 3%nat-mv y t 3%nat)))
   *exp (K*(/mv x t 2%nat+/mv y t 2%nat)))) 0 s s0) as C.
 assert (C': -(DD (mv x 0) (mv y 0)*exp (K*(/mv x 0 2%nat+/mv y 0 2%nat)))<=-(DD (mv x s) (mv y s)*exp (K*(/mv x s 2%nat+/mv y s 2%nat)))).
 { apply C; clear C.
  - intros t Ht. pose proof (Zx t Ht). pose proof (Zy t Ht). apply (dEx (fun t => DD (mv x t) (mv y t)) (fun t => mv x t 2%nat) (fun t => mv y t 2%nat)); try lra.
    + unfold DD. apply (dDD (fun t => mv x t 1%nat) (fun t => mv x t 4%nat) (fun t => mv x t 2%nat) (fun t => mv y t 1%nat) (fun t => mv y t 4%nat) (fun t => mv y t 2%nat)); [exact (mv_d e He x t 1 Jx ltac:(lia))|exact (mv_d e He x t 4 Jx ltac:(lia))|exact (mv_d e He x t 2 Jx ltac:(lia))|exact (mv_d e He y t 1 Jy ltac:(lia))|exact (mv_d e He y t 4 Jy ltac:(lia))|exact (mv_d e He y t 2 Jy ltac:(lia))].
    + exact (mv_d e He x t 2 Jx ltac:(lia)). + exact (mv_d e He y t 2 Jy ltac:(lia)).
  - intros t Ht. cbv beta. apply Rmult_le_pos; [|apply Rlt_le,exp_pos]. specialize (Gx t ltac:(lra)). specialize (Gy t ltac:(lra)). specialize (Zx t ltac:(lra)). specialize (Zy t ltac:(lra)). specialize (Mm t ltac:(lra)).
    pose proof (app_x _ Gx Zx) as Ax. pose proof (app_x _ Gy Zy) as Ay. rewrite <- Mm in Ay |- *. pose proof (croissance _ e sg (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 Gx)))))) S0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ax Ay) as Cr.
    pose proof (ik _ (proj1 Gx) Zx) as Kx. pose proof (ik _ (proj1 Gy) Zy) as Ky. pose proof (a9 _ _ _ _ _ _ _ _ _ _ Ax) as Wx. pose proof (a9 _ _ _ _ _ _ _ _ _ _ Ay) as Wy.
    set (a := mv x t) in *. set (b := mv y t) in *. fold (DD a b) in Cr. assert (D0: 0<=DD a b) by (unfold DD; pose proof (pow2_ge_0 (a 1%nat-b 1%nat)); pose proof (pow2_ge_0 (a 4%nat-b 4%nat)); pose proof (pow2_ge_0 (a 2%nat-b 2%nat)); lra).
    apply Rabs_le_between in Cr. match goal with |- 0 <= ?X1 - ?X2 => assert (Q: X2 <= X1); [|lra] end. eapply Rle_trans; [apply Cr|]. apply Rmult_le_compat_r; auto.
    assert (Zx2: 0</a 2%nat^2) by (apply Rinv_0_lt_compat; nra). assert (Zy2: 0</b 2%nat^2) by (apply Rinv_0_lt_compat; nra).
    replace (200/sg) with (K*(2*sg)) by (unfold K; rewrite <- S2; field; lra). rewrite Rmult_assoc. apply Rmult_le_compat_l. lra. unfold Rdiv. pose proof (pow2_ge_0 (a 5%nat)). pose proof (pow2_ge_0 (b 5%nat)). rewrite Rmult_plus_distr_l. apply Rplus_le_compat; apply Rmult_le_compat; lra. }
 clear C. assert (E0: DD (mv x 0) (mv y 0) = DD x y) by (unfold DD; rewrite !(mv_0 e He x Jx),!(mv_0 e He y Jy) by lia; reflexivity). rewrite E0 in C'.
 assert (D0: forall a b, 0<=DD a b) by (intros a b; unfold DD; pose proof (pow2_ge_0 (a 1%nat-b 1%nat)); pose proof (pow2_ge_0 (a 4%nat-b 4%nat)); pose proof (pow2_ge_0 (a 2%nat-b 2%nat)); lra).
 assert (Iz: forall v, v<=-2 -> -1/2<=/v<0). { intros v Hv. replace (/v) with (-/(-v)) by (field; lra). assert (0</(-v)) by (apply Rinv_0_lt_compat; lra). assert (/(-v)<=/2) by (apply Rinv_le_contravar; lra). lra. }
 pose proof (Iz _ (Zx 0 ltac:(lra))) as X0. pose proof (Iz _ (Zy 0 ltac:(lra))) as Y0. pose proof (Iz _ (Zx s ltac:(lra))) as X1. pose proof (Iz _ (Zy s ltac:(lra))) as Y1.
 assert (E1: exp (K*(/mv x 0 2%nat+/mv y 0 2%nat))<=1). { rewrite <- exp_0. apply expl. nra. } assert (E2: exp (-K)<=exp (K*(/mv x s 2%nat+/mv y s 2%nat))) by (apply expl; nra).
 pose proof (D0 x y) as D1. pose proof (D0 (mv x s) (mv y s)) as D2. pose proof (exp_pos K) as EK. pose proof (exp_pos (-K)) as EK'. assert (EE: exp K*exp (-K) = 1) by (rewrite <- exp_plus,Rplus_opp_r; apply exp_0).
 assert (Q: DD (mv x s) (mv y s)*exp (-K)<=DD x y). { apply Rle_trans with (DD (mv x s) (mv y s)*exp (K*(/mv x s 2%nat+/mv y s 2%nat))). apply Rmult_le_compat_l; auto. apply Rle_trans with (DD x y*exp (K*(/mv x 0 2%nat+/mv y 0 2%nat))). lra. rewrite <- (Rmult_1_r (DD x y)) at 2. apply Rmult_le_compat_l; auto. }
 apply Rmult_le_compat_l with (r := exp K) in Q; [|lra]. replace (exp K*(DD (mv x s) (mv y s)*exp (-K))) with (DD (mv x s) (mv y s)*(exp K*exp (-K))) in Q by ring. rewrite EE in Q. lra. Qed.
(* arrivee a la hauteur c *)
Lemma dlin (g:R->R) c t l : is_derive g t l -> is_derive (fun t => g t-c*t) t (l-c). Proof. intro H. dv. ring. Qed.
Lemma monte v a b : Inc v -> 0<=a<=b -> (forall t, 0<=t<=b -> mv v t 2%nat<=-2) -> 2*sg*(b-a)<=mv v b 2%nat-mv v a 2%nat.
Proof. intros Ix ab Hz. pose proof (proj1 Ix) as J. assert (Q: mv v a 2%nat-2*sg*a<=mv v b 2%nat-2*sg*b); [|lra]. apply (croit (fun t => mv v t 2%nat-2*sg*t) (fun t => mv v t 3%nat-2*sg)); [lra| |].
 - intros t _. pose proof (mv_d e He v t 2 J ltac:(lia)) as D. cbn [df] in D. exact (dlin (fun t => mv v t 2%nat) (2*sg) t _ D).
 - intros t Ht. assert (It: Inc (mv v t)). { apply (Inc_mv e He v t Ix ltac:(lra)). intros s Hs. specialize (Hz s ltac:(lra)). lra. } pose proof (a9 _ _ _ _ _ _ _ _ _ _ (app_x _ It (Hz t ltac:(lra)))). lra. Qed.
Theorem atteint x c : Inc x -> x 2%nat<=c -> c<=-2 -> exists T, 0<=T /\ mv x T 2%nat = c /\ (forall t, 0<=t<=T -> mv x t 2%nat<=c) /\ Inc (mv x T).
Proof. intros Ix Hx Hc. pose proof (proj1 Ix) as J. pose proof sg0 as S0. pose proof (mv_0 e He x J 2%nat ltac:(lia)) as Z0. assert (Fin: forall T, 0<=T -> mv x T 2%nat = c -> (forall t, 0<=t<=T -> mv x t 2%nat<=c) -> exists T, 0<=T /\ mv x T 2%nat = c /\ (forall t, 0<=t<=T -> mv x t 2%nat<=c) /\ Inc (mv x T)).
 { intros T T0 E H. exists T. split; auto. split; auto. split; auto. apply (Inc_mv e He x T Ix T0). intros s Hs. specialize (H s Hs). lra. }
 destruct (Req_dec (x 2%nat) c) as [E|N]. { apply (Fin 0). lra. lra. intros t Ht. replace t with 0 by lra. lra. }
 set (b := (c-x 2%nat)/(2*sg)). assert (b0: 0<b) by (unfold b; apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat; lra]). assert (Eb: 2*sg*b = c-x 2%nat) by (unfold b; field; lra).
 set (g := fun t => -1*mv x t 2%nat+c). assert (Cg: ctn g 0 b) by (apply ctn_af; intros t _; apply (mv_c e He); [exact J|lia]). assert (g0: 0<g 0) by (unfold g; lra).
 destruct (classic (exists t, 0<=t<=b /\ g t<=0)) as [[t [Ht Gt]]|N1].
 - destruct (premier g 0 t (proj1 Ht) (ctn_inc g 0 b 0 t (Rle_refl 0) (proj2 Ht) Cg) g0 Gt) as [T [HT [ET PT]]]. unfold g in ET,PT. apply (Fin T). lra. lra. intros a Ha. destruct (Req_dec a T) as [->|]. lra. specialize (PT a ltac:(lra)). lra.
 - exfalso. assert (A: forall t, 0<=t<=b -> mv x t 2%nat<c). { intros t Ht. apply Rnot_le_lt. intro G. apply N1. exists t. split; auto. unfold g. lra. }
   assert (M: 2*sg*(b-0)<=mv x b 2%nat-mv x 0 2%nat). { apply (monte x 0 b Ix). lra. intros a Ha. specialize (A a Ha). lra. } specialize (A b ltac:(lra)). lra. Qed.
End E.
