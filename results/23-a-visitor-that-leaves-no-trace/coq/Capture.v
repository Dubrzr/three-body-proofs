(* Un visiteur deux fois plus lourd que chaque etoile de la paire est toujours arrete : la preuve, a partir du calcul. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Flot Outils Topo1 Vis Appr Deux Speciale Limite23 Famille Contin Depuis Faible Seuil ProgC ModRing Pol3 Pol3P Pol3Q Pas3 Pas3P. Import ListNotations. Open Scope R_scope.
Notation u1 := (Num.un P).
Lemma puC : forallb puro p_cap = true. Proof. vm_compute. reflexivity. Qed.
Definition G_ (x:nat->R) (i:nat) : R := match i with
 | 0%nat => facR 1 (x 1%nat) | 1%nat => x 4%nat*(x 4%nat*x 4%nat)-x 4%nat*x 4%nat-facR 8 (x 0%nat*(x 5%nat*(x 5%nat*x 5%nat))) | 2%nat => facR 1 (x 3%nat) | 3%nat => facR (-16) (x 2%nat*(x 5%nat*(x 5%nat*x 5%nat)))
 | 4%nat => facR (-1) (x 1%nat*(x 4%nat*x 4%nat)) | 5%nat => facR (-1) (x 1%nat*(x 0%nat*(x 5%nat*(x 5%nat*x 5%nat)))+x 3%nat*(x 2%nat*(x 5%nat*(x 5%nat*x 5%nat)))) | _ => 0 end.
Lemma ch_G x i : (i<6)%nat -> ch p_cap (fun i => nth i o_cap 0%nat) x i = G_ x i. Proof. revert i. apply c6; reflexivity. Qed.
Section E.
Variable e : R. Hypothesis He : 0<e<1/2.
Notation Inv := (Inv e). Notation Y := (Y e). Notation sg := (sg e).
Lemma mv_cap x A B : Inv x -> x 6%nat = 2 -> solK (mv x) A B.
Proof. intros J M. unfold solK. apply (sv_sol 6 p_cap (fun i => nth i o_cap 0%nat) puC (mv x) A B). intros t Ht i Hi. rewrite ch_G by auto. pose proof (mu e He x t J) as M6. rewrite M in M6. revert i Hi. apply c6; (evar_last; [apply (mv_d e He x t); [exact J|lia]|]); cbn [df G_]; unfold facR; rewrite ?M6; ring. Qed.
Lemma relk_ x : Inv x -> relk x.
Proof. intros [Ur [r0 [k0 [Kr _]]]]. split; auto. assert (u0: 0<x 4%nat) by nra. split. rewrite sqrt_square by lra. apply Rmult_eq_reg_l with (x 0%nat); [|lra]. rewrite Ur. field. lra.
 assert (S0: 0<x 0%nat*x 0%nat+x 2%nat*x 2%nat) by nra. pose proof (sqrt_lt_R0 _ S0) as Q0. pose proof (sqrt_sqrt _ (Rlt_le _ _ S0)) as Q1. set (s := sqrt (x 0%nat*x 0%nat+x 2%nat*x 2%nat)) in *. apply Rmult_eq_reg_r with s; [|lra]. rewrite Rinv_l by lra.
 assert ((x 5%nat*s-1)*(x 5%nat*s+1) = 0). { replace ((x 5%nat*s-1)*(x 5%nat*s+1)) with (x 5%nat^2*(s*s)-1) by ring. rewrite Q1. replace (x 0%nat*x 0%nat+x 2%nat*x 2%nat) with (x 0%nat^2+x 2%nat^2) by ring. lra. } assert (0<x 5%nat*s) by now apply Rmult_lt_0_compat. nra. Qed.
(* le passe du mouvement special couvre toutes les hauteurs sous -8 *)
Lemma descend m z1 : 0<m<=2 -> z1<=-8 -> exists t, t<=0 /\ mv (Y m) t 2%nat = z1.
Proof. intros M H. pose proof (Speciale.sg0 e He) as S0. pose proof (Y_inv e He m M) as J. set (b := (-8-z1)/(2*sg)). assert (b0: 0<=b) by (unfold b; apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]). assert (Eb: 2*sg*b = -8-z1) by (unfold b; field; lra).
 assert (Q: mv (Y m) (-b) 2%nat-2*sg*-b<=mv (Y m) 0 2%nat-2*sg*0). { apply (croit (fun t => mv (Y m) t 2%nat-2*sg*t) (fun t => mv (Y m) t 3%nat-2*sg) (-b) 0 ltac:(lra)). intros t _. exact (dlin (fun t => mv (Y m) t 2%nat) (2*sg) t _ (dz e He _ t J)). intros t Ht. destruct (passe e He m t M ltac:(lra)) as [_ [W _]]. lra. }
 rewrite (Z0 e He m M) in Q. destruct (ivt (fun t => mv (Y m) t 2%nat) (-b) 0 z1 ltac:(lra) (cz e He _ _ _ 2 J ltac:(lia))) as [t [Ht Et]]. left. rewrite (Z0 e He m M). split; [lra|auto]. exists t. split; auto. lra. Qed.
Definition bon (q:morceau) := (BigZ.ltb 0 (md q) && BigZ.ltb 0 (mZd q) && BigZ.ltb 0 (med q) && BigZ.leb (BigZ.shiftl 8 P) (mZ0 q-mZd q) && BigZ.leb (BigZ.shiftl 8 (P+P+P+P)) (md q*((mZ0 q-mZd q)*((mZ0 q-mZd q)*(mZ0 q-mZd q)))) && forallb (BigZ.ltb 0) (ml q))%bigZ.
Lemma sh8 n : (0<=zz n)%Z -> iz (BigZ.shiftl 8 n) = 8*IZR (2^zz n). Proof. intro H. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2,mult_IZR by auto. reflexivity. Qed.
Theorem un_morceau L N K q : bon q = true -> controle L N K q = true -> Rabs (e-iz (me0 q)/u1)<=iz (med q)/u1 -> capt e 2.
Proof. intros B C Hq. pose proof (u10 P P0) as U. unfold bon in B. apply andb_true_iff in B as [B B6]. apply andb_true_iff in B as [B B5]. apply andb_true_iff in B as [B B4]. apply andb_true_iff in B as [B B3]. apply andb_true_iff in B as [B1 B2].
 rewrite BigZ.spec_ltb in B1,B2,B3. apply Z.ltb_lt,IZR_lt in B1,B2,B3. change (IZR (zz 0%bigZ)) with 0 in B1,B2,B3. rewrite BigZ.spec_leb in B4,B5. apply Z.leb_le,IZR_le in B4,B5. rewrite sh8 in B4 by exact P0. rewrite sh8 in B5 by (vm_compute; discriminate). change (IZR (2^zz P)) with u1 in B4.
 replace (IZR (2^zz (P+P+P+P)%bigZ)) with (u1*(u1*(u1*u1))) in B5. 2: { unfold Num.un. rewrite <- !mult_IZR. f_equal. } rewrite !izm in B5. set (Z0 := iz (mZ0 q)/u1). set (Zd := iz (mZd q)/u1). set (dl := iz (md q)/u1). set (e0 := iz (me0 q)/u1) in *. set (ed := iz (med q)/u1) in *.
 assert (Ez: iz (mZ0 q-mZd q)%bigZ = (Z0-Zd)*u1) by (rewrite BigZ.spec_sub,minus_IZR; unfold Z0,Zd; field; lra). rewrite Ez in B4,B5. assert (Dp: forall v, 0<v -> 0<v/u1) by (intros v Hv; apply Rmult_lt_0_compat; [auto|now apply Rinv_0_lt_compat]). pose proof (Dp _ B1) as d0. pose proof (Dp _ B2) as z0. pose proof (Dp _ B3) as ed0. fold dl in d0. fold Zd in z0. fold ed in ed0.
 assert (Z8: 8<=Z0-Zd) by (apply Rmult_le_reg_r with u1; [exact U|lra]). assert (D8: 8<=dl*(Z0-Zd)^3). { assert (U4: 0<u1*(u1*(u1*u1))) by (apply Rmult_lt_0_compat; [exact U|apply Rmult_lt_0_compat; [exact U|apply Rmult_lt_0_compat; exact U]]). apply Rmult_le_reg_r with (u1*(u1*(u1*u1))). exact U4. clear U4. replace (iz (md q)) with (dl*u1) in B5 by (unfold dl; field; lra). eapply Rle_trans; [exact B5|]. right. ring. }
 set (c := (e-e0)/ed). assert (Hc: Rabs c<=1). { unfold c,Rdiv. rewrite Rabs_mult,(Rabs_right (/ed)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rmult_le_reg_r with ed; auto. rewrite Rmult_assoc,Rinv_l by lra. lra. } assert (Ee: e = e0+c*ed) by (unfold c; field; lra).
 set (z1 := -Z0-c*Zd). assert (Zc: z1<=-(Z0-Zd)). { apply Rabs_le_between in Hc. unfold z1. assert (-Zd<=c*Zd) by nra. lra. }
 destruct (descend 2 z1 ltac:(lra) ltac:(lra)) as [t1 [Ht1 E1]]. pose proof (Y_inv e He 2 ltac:(lra)) as J. pose proof (mv_I e He _ t1 J) as Jx. pose proof (passe e He 2 t1 ltac:(lra) Ht1) as [_ [Ax1 [Ax2 [Ax3 Ax4]]]]. pose proof (Speciale.sg0 e He) as S0. assert (M6: mv (Y 2) t1 6%nat = 2) by (rewrite (mu e He _ t1 J); reflexivity).
 set (x := mv (Y 2) t1) in *. rewrite M6,E1 in *. assert (C3: (Z0-Zd)^3<=(-z1)^3) by (apply pow_incr; lra). assert (C0: 0<(Z0-Zd)^3) by (apply pow_lt; lra).
 assert (Bp: Rabs (x 1%nat)<=dl). { pose proof (Rabs_pos (x 1%nat)) as p0. apply Rmult_le_reg_r with ((Z0-Zd)^3); auto. apply Rle_trans with (Rabs (x 1%nat)*(-z1)^3). apply Rmult_le_compat_l; auto. lra. }
 assert (Bv: x 4%nat-1<=2*dl). { apply Rmult_le_reg_r with ((Z0-Zd)^3); auto. apply Rle_trans with ((x 4%nat-1)*(-z1)^3). apply Rmult_le_compat_l; lra. lra. }
 set (a := x 1%nat/dl). set (b := (x 4%nat-1)/dl-1). assert (Ha: Rabs a<=1). { unfold a,Rdiv. rewrite Rabs_mult,(Rabs_right (/dl)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rmult_le_reg_r with dl; auto. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 assert (Hb: Rabs b<=1). { apply Rabs_le. unfold b. assert (0<=(x 4%nat-1)/dl) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; auto]). assert ((x 4%nat-1)/dl<=2) by (apply Rmult_le_reg_r with dl; auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l by lra; lra). lra. }
 unfold controle in C. destruct (depart L (md q) (mZ0 q) (mZd q) (me0 q) (med q)) as [X0|] eqn:E0; [|discriminate]. destruct (chaine L N K (ml q) X0) as [Y0|] eqn:E2; [|discriminate].
 pose proof (nrjw e x Jx) as Nw. rewrite M6 in Nw. assert (Px: forall t, mv x 0 t = x t \/ (8<=t)%nat). { intro i. destruct (Nat.lt_ge_cases i 8). left. now apply (mv_0 e He). now right. }
 assert (H1: x 3%nat^2 = 4*e+32*x 5%nat-2*((x 4%nat-1)^2+x 1%nat^2)) by (rewrite Nw; unfold Bb; field). assert (H2: x 1%nat = a*dl) by (unfold a; field; lra). assert (H3: x 4%nat-1 = dl+b*dl) by (unfold b; field; lra). assert (H4: x 2%nat = -Z0-c*Zd) by (rewrite E1; reflexivity).
 destruct Jx as [Ur [r0 [k0 [Kr Jx']]]]. assert (w0: 0<x 3%nat) by lra. pose proof (depart_ok a b c Ha Hb Hc L _ _ _ _ _ X0 x e E0 Ur r0 k0 Kr w0 H1 H2 H3 H4 Ee) as D. assert (Jx: Inv x) by (repeat (split; auto)).
 assert (D': dansX a b c (mv x 0) X0). { destruct D as [D1 D2]. split; auto. intros i Hi. rewrite (mv_0 e He x Jx) by lia. now apply D2. }
 assert (Pl: forall h, In h (ml q) -> 0<TT h). { rewrite forallb_forall in B6. intros h Hh. specialize (B6 h Hh). rewrite BigZ.spec_ltb in B6. apply Z.ltb_lt in B6. now apply TT0. }
 assert (T0': 0<=duree (ml q)). { clear -Pl. induction (ml q) as [|r m Im]; cbn [duree]. lra. pose proof (Pl r (or_introl eq_refl)). specialize (Im (fun q Hq => Pl q (or_intror Hq))). lra. }
 pose proof (chaine_ok a b c Ha Hb Hc L N K (ml q) X0 Y0 (mv x) (-1) (duree (ml q)+1) 0 (mv_cap x _ _ Jx M6) (fun t _ => relk_ _ (mv_I e He x t Jx)) ltac:(lra) E2 ltac:(lra) Pl D') as F. pose proof (fin_ok a b c Ha Hb Hc _ _ F C) as W. rewrite Rplus_0_l in W.
 unfold x in W. rewrite (mv_mv e He _ t1 _ 3 J) in W by lia. exists (t1+duree (ml q)). split; [|lra]. apply Rnot_lt_le. intro G. destruct (passe e He 2 (t1+duree (ml q)) ltac:(lra) ltac:(lra)) as [_ [W1 _]]. lra. Qed.
End E.
