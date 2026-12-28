(* Des coordonnees relatives aux trois corps : loi de Newton et equation linearisee. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog2 Boule2 Champ2 Flot2 Flot3 Flot4 Geo2 Stab2 Statement15. Import ListNotations. Open Scope R_scope.
Definition lc (a b:R)(i j:nat)(Q:R->vec)(t:R) := a*Q t i+b*Q t j.
Definition mv (Q:R->vec) : motion := Mv (lc (3/7) (-12/35) 0 2 Q) (lc (3/7) (-12/35) 1 3 Q) (lc (3/7) (23/35) 0 2 Q) (lc (3/7) (23/35) 1 3 Q) (lc (-4/7) (-12/35) 0 2 Q) (lc (-4/7) (-12/35) 1 3 Q)
 (lc (3/7) (-12/35) 4 6 Q) (lc (3/7) (-12/35) 5 7 Q) (lc (3/7) (23/35) 4 6 Q) (lc (3/7) (23/35) 5 7 Q) (lc (-4/7) (-12/35) 4 6 Q) (lc (-4/7) (-12/35) 5 7 Q).
Section I.
Variables (Q:R->vec). Hypotheses (SQ:forall A B, solB Q A B)(B0:bonG (Q 0)).
Lemma Bt t : bonG (Q t). Proof. pose proof (Rabs_pos t). pose proof (Rle_abs t). pose proof (Rle_abs (-t)) as K. rewrite Rabs_Ropp in K. apply (bon_flot Q (-Rabs t-1) (Rabs t+1) 0 (SQ _ _)); auto; lra. Qed.
Lemma dsq (g X Y:R) : bonp g (X*X+Y*Y) -> 0<sqrt (X^2+Y^2) /\ sqrt (X^2+Y^2) = /g.
Proof. intro B. destruct (bonp_u _ _ B) as [R0_ E]. replace (X^2+Y^2) with (X*X+Y*Y) by ring. split. now apply sqrt_lt_R0. rewrite E,Rinv_inv. reflexivity. Qed.
Lemma dists t : (0<D12 (mv Q) t /\ D12 (mv Q) t = /Q t 9%nat) /\ (0<D13 (mv Q) t /\ D13 (mv Q) t = /Q t 8%nat) /\ (0<D23 (mv Q) t /\ D23 (mv Q) t = /Q t 10%nat).
Proof. destruct (Bt t) as [b3 [b2 b1]]. unfold r3,r2,r1,X1,Y1 in *. unfold D12,D13,D23,dist. cbn [x1 y1 x2 y2 x3 y3 mv]. unfold lc. split; [|split].
 - replace (3/7*Q t 0%nat+-12/35*Q t 2%nat-(3/7*Q t 0%nat+23/35*Q t 2%nat)) with (-Q t 2%nat) by field. replace (3/7*Q t 1%nat+-12/35*Q t 3%nat-(3/7*Q t 1%nat+23/35*Q t 3%nat)) with (-Q t 3%nat) by field. apply dsq. replace (-Q t 2%nat*-Q t 2%nat+-Q t 3%nat*-Q t 3%nat) with (Q t 2%nat*Q t 2%nat+Q t 3%nat*Q t 3%nat) by ring. exact b2.
 - replace (3/7*Q t 0%nat+-12/35*Q t 2%nat-(-4/7*Q t 0%nat+-12/35*Q t 2%nat)) with (Q t 0%nat) by field. replace (3/7*Q t 1%nat+-12/35*Q t 3%nat-(-4/7*Q t 1%nat+-12/35*Q t 3%nat)) with (Q t 1%nat) by field. apply dsq. exact b3.
 - replace (3/7*Q t 0%nat+23/35*Q t 2%nat-(-4/7*Q t 0%nat+-12/35*Q t 2%nat)) with (Q t 0%nat+Q t 2%nat) by field. replace (3/7*Q t 1%nat+23/35*Q t 3%nat-(-4/7*Q t 1%nat+-12/35*Q t 3%nat)) with (Q t 1%nat+Q t 3%nat) by field. apply dsq. exact b1. Qed.
Lemma gn t : Q t 8%nat<>0 /\ Q t 9%nat<>0 /\ Q t 10%nat<>0. Proof. destruct (Bt t) as [[a _] [[b _] [c _]]]. repeat split; lra. Qed.
Lemma acc_i m m' x x' x'' g h : g<>0 -> h<>0 -> acc m m' x x' x'' (/g) (/h) = -m*(x-x')*(g*(g*g))-m'*(x-x'')*(h*(h*h)). Proof. intros. unfold acc. field. auto. Qed.
Lemma dlc a b i j t c d : is_derive (fun t => Q t i) t c -> is_derive (fun t => Q t j) t d -> is_derive (lc a b i j Q) t (a*c+b*d).
Proof. intros H K. unfold lc. apply (dadd (fun t => a*Q t i) (fun t => b*Q t j)); now apply dsca. Qed.
Lemma dq t i : (i<11)%nat -> is_derive (fun t => Q t i) t (F (Q t) i). Proof. intro Hi. apply (SQ (t-1) (t+1) t); auto. lra. Qed.
Theorem newton_mv t : newton 8 12 15 (mv Q) t.
Proof. destruct (dists t) as [[p12 e12] [[p13 e13] [p23 e23]]]. destruct (gn t) as [g3 [g2 g1]]. constructor; auto; cbn [x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3 mv]; (eapply dval; [apply dlc; apply dq; lia|]); rewrite ?e12,?e13,?e23,?acc_i by auto; cbn [F]; unfold Fa_,Fb_,facR,G3,G2,G1,Champ2.q3,Champ2.q2,Champ2.q1,X1,Y1,lc; field. Qed.
(* ---- equation linearisee ---- *)
Definition dr (u:motion) (t:R) : vec := fun i => match i with
 | 0%nat => x1 u t-x3 u t | 1%nat => y1 u t-y3 u t | 2%nat => x2 u t-x1 u t | 3%nat => y2 u t-y1 u t | 4%nat => vx1 u t-vx3 u t | 5%nat => vy1 u t-vy3 u t | 6%nat => vx2 u t-vx1 u t | 7%nat => vy2 u t-vy1 u t
 | 8%nat => -(Q t 8%nat*(Q t 8%nat*Q t 8%nat))*(Q t 0%nat*(x1 u t-x3 u t)+Q t 1%nat*(y1 u t-y3 u t)) | 9%nat => -(Q t 9%nat*(Q t 9%nat*Q t 9%nat))*(Q t 2%nat*(x2 u t-x1 u t)+Q t 3%nat*(y2 u t-y1 u t))
 | 10%nat => -(Q t 10%nat*(Q t 10%nat*Q t 10%nat))*((Q t 0%nat+Q t 2%nat)*((x1 u t-x3 u t)+(x2 u t-x1 u t))+(Q t 1%nat+Q t 3%nat)*((y1 u t-y3 u t)+(y2 u t-y1 u t))) | _ => R0 end.
Lemma dtir_i X Y dX dY g : g<>0 -> dtir X Y dX dY (/g) = dX*g^3-3*X*(X*dX+Y*dY)*g^5. Proof. intro. unfold dtir. field. auto. Qed.
Variable u:motion. Hypothesis Hu : forall t, variation 8 12 15 (mv Q) u t.
Lemma dr8 t i : (i<8)%nat -> is_derive (fun t => dr u t i) t (L (Q t) (Q t) (dr u t) i).
Proof. intro Hi. destruct (Hu t) as [a1 b1 a2 b2 a3 b3 c1 d1 c2 d2 c3 d3]. destruct (dists t) as [[_ e12] [[_ e13] [_ e23]]]. destruct (gn t) as [g3 [g2 g1]]. rewrite e12,e13 in c1,d1. rewrite e12,e23 in c2,d2. rewrite e13,e23 in c3,d3.
 cas i 8%nat; try lia; cbn [dr L].
 - exact (dsub _ _ _ _ _ a1 a3). - exact (dsub _ _ _ _ _ b1 b3). - exact (dsub _ _ _ _ _ a2 a1). - exact (dsub _ _ _ _ _ b2 b1).
 - eapply dval; [exact (dsub _ _ _ _ _ c1 c3)|]. unfold dacc; rewrite !dtir_i by auto; cbn [x1 y1 x2 y2 x3 y3 mv]; unfold lc,Fa_,Fb_,facR,pr,dG3,dG2,dG1,dq3,dq2,dq1,G3,G2,G1,Champ2.q3,Champ2.q2,Champ2.q1,X1,Y1; cbn [dr]; field. - eapply dval; [exact (dsub _ _ _ _ _ d1 d3)|]. unfold dacc; rewrite !dtir_i by auto; cbn [x1 y1 x2 y2 x3 y3 mv]; unfold lc,Fa_,Fb_,facR,pr,dG3,dG2,dG1,dq3,dq2,dq1,G3,G2,G1,Champ2.q3,Champ2.q2,Champ2.q1,X1,Y1; cbn [dr]; field. - eapply dval; [exact (dsub _ _ _ _ _ c2 c1)|]. unfold dacc; rewrite !dtir_i by auto; cbn [x1 y1 x2 y2 x3 y3 mv]; unfold lc,Fa_,Fb_,facR,pr,dG3,dG2,dG1,dq3,dq2,dq1,G3,G2,G1,Champ2.q3,Champ2.q2,Champ2.q1,X1,Y1; cbn [dr]; field. - eapply dval; [exact (dsub _ _ _ _ _ d2 d1)|]. unfold dacc; rewrite !dtir_i by auto; cbn [x1 y1 x2 y2 x3 y3 mv]; unfold lc,Fa_,Fb_,facR,pr,dG3,dG2,dG1,dq3,dq2,dq1,G3,G2,G1,Champ2.q3,Champ2.q2,Champ2.q1,X1,Y1; cbn [dr]; field. Qed.
Lemma dr_t t i : (i<11)%nat -> is_derive (fun t => dr u t i) t (L (Q t) (Q t) (dr u t) i).
Proof. intro Hi. destruct (Nat.lt_ge_cases i 8) as [h|h]; [now apply dr8|]. pose proof (fun k (Hk:(k<8)%nat) => dr8 t k Hk) as K. pose proof (fun k (Hk:(k<11)%nat) => dq t k Hk) as H.
 pose proof (K 0%nat ltac:(lia)) as k0. pose proof (K 1%nat ltac:(lia)) as k1. pose proof (K 2%nat ltac:(lia)) as k2. pose proof (K 3%nat ltac:(lia)) as k3. cbn [L] in k0,k1,k2,k3.
 assert (E: forall (g gt x xt y yt a at_ b bt:R->R) l, is_derive g t (gt t) -> is_derive x t (xt t) -> is_derive y t (yt t) -> is_derive a t (at_ t) -> is_derive b t (bt t) -> l = -((gt t*(g t*g t)+g t*(gt t*g t+g t*gt t))*(x t*a t+y t*b t)+(g t*(g t*g t))*((xt t*a t+x t*at_ t)+(yt t*b t+y t*bt t))) -> is_derive (fun t => -(g t*(g t*g t))*(x t*a t+y t*b t)) t l).
 { intros g gt x xt y yt a at_ b bt l h1 h2 h3 h4 h5 ->. apply (is_derive_ext (fun t => -((g t*(g t*g t))*(x t*a t+y t*b t)))). intro; match goal with |- @eq _ ?a ?b => change (@eq R a b) end; ring. apply dopp. exact (dmul (fun t => g t*(g t*g t)) (fun t => x t*a t+y t*b t) t _ _ (dmul g (fun t => g t*g t) t _ _ h1 (dmul g g t _ _ h1 h1)) (dadd (fun t => x t*a t) (fun t => y t*b t) t _ _ (dmul x a t _ _ h2 h4) (dmul y b t _ _ h3 h5))). }
 cas i 11%nat; try lia.
 - apply (E (fun t => Q t 8%nat) (fun t => F (Q t) 8%nat) (fun t => Q t 0%nat) (fun t => F (Q t) 0%nat) (fun t => Q t 1%nat) (fun t => F (Q t) 1%nat) (fun t => dr u t 0%nat) (fun t => dr u t 4%nat) (fun t => dr u t 1%nat) (fun t => dr u t 5%nat)); auto; try (apply H; lia). cbn [L F dr]; unfold facR,pr,dG3,dG2,dG1,dq3,dq2,dq1,G3,G2,G1,Champ2.s3,Champ2.s2,Champ2.s1,Champ2.q3,Champ2.q2,Champ2.q1,X1,Y1,U1,V1; cbn [dr]; ring.
 - apply (E (fun t => Q t 9%nat) (fun t => F (Q t) 9%nat) (fun t => Q t 2%nat) (fun t => F (Q t) 2%nat) (fun t => Q t 3%nat) (fun t => F (Q t) 3%nat) (fun t => dr u t 2%nat) (fun t => dr u t 6%nat) (fun t => dr u t 3%nat) (fun t => dr u t 7%nat)); auto; try (apply H; lia). cbn [L F dr]; unfold facR,pr,dG3,dG2,dG1,dq3,dq2,dq1,G3,G2,G1,Champ2.s3,Champ2.s2,Champ2.s1,Champ2.q3,Champ2.q2,Champ2.q1,X1,Y1,U1,V1; cbn [dr]; ring.
 - apply (E (fun t => Q t 10%nat) (fun t => F (Q t) 10%nat) (fun t => Q t 0%nat+Q t 2%nat) (fun t => F (Q t) 0%nat+F (Q t) 2%nat) (fun t => Q t 1%nat+Q t 3%nat) (fun t => F (Q t) 1%nat+F (Q t) 3%nat) (fun t => dr u t 0%nat+dr u t 2%nat) (fun t => dr u t 4%nat+dr u t 6%nat) (fun t => dr u t 1%nat+dr u t 3%nat) (fun t => dr u t 5%nat+dr u t 7%nat)).
   exact (H 10%nat ltac:(lia)). exact (dadd (fun t => Q t 0%nat) (fun t => Q t 2%nat) t _ _ (H 0%nat ltac:(lia)) (H 2%nat ltac:(lia))). exact (dadd (fun t => Q t 1%nat) (fun t => Q t 3%nat) t _ _ (H 1%nat ltac:(lia)) (H 3%nat ltac:(lia))).
   exact (dadd (fun t => dr u t 0%nat) (fun t => dr u t 2%nat) t _ _ k0 k2). exact (dadd (fun t => dr u t 1%nat) (fun t => dr u t 3%nat) t _ _ k1 k3). cbn [L F dr]; unfold facR,pr,dG3,dG2,dG1,dq3,dq2,dq1,G3,G2,G1,Champ2.s3,Champ2.s2,Champ2.s1,Champ2.q3,Champ2.q2,Champ2.q1,X1,Y1,U1,V1; cbn [dr]; ring. Qed.
Lemma sol_dr p : net p -> (forall i, (i<11)%nat -> Q 0 i = full p i) -> sol_ Q p (dr u).
Proof. intros Np Q0. split. intros A B t _ i Hi. now apply dr_t. intros i Hi. destruct (Nat.lt_ge_cases i 8) as [h|h]. now rewrite ext_lt. destruct (full_bon p Np) as [[g3 _] [[g2 _] [g1 _]]].
 assert (P3: forall g X, 0<g -> -(g*g*(g*g)/(g+g))*(X+X) = -(g*(g*g))*X) by (intros; field; lra).
 cas i 11%nat; try lia; cbn [ext]; unfold pen,X1,Y1; rewrite !P3 by assumption; cbn [dr]; rewrite !Q0 by lia; cbn [full]; ring. Qed.
End I.
