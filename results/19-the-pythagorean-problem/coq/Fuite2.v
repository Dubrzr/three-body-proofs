(* L'evasion, suite : ce qui reste vrai tant que le mouvement dure. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Local Outils Fuite. Import ListNotations. Open Scope R_scope.
Definition crit (x:vec) := bonG x /\ En x = E0 /\ 7+5/6<=Sx x /\ 0<Wx x /\ 4+24*/(Sx x-5/6)<=Wx x^2 /\ 2/3<x 10%nat /\ Lb x+81/16*/((Sx x-5/6)^2)<=-(1/4).
Lemma cs2 x1 y1 x2 y2 a b : 0<=a -> 0<=b -> x1*x1+y1*y1 = a*a -> x2*x2+y2*y2 = b*b -> x1*x2+y1*y2<=a*b.
Proof. intros a0 b0 E F. apply Rsqr_incr_0_var; [|now apply Rmult_le_pos]. unfold Rsqr. assert (Q: a*b*(a*b) = (x1*x2+y1*y2)*(x1*x2+y1*y2)+(x1*y2-x2*y1)^2) by (replace (a*b*(a*b)) with ((a*a)*(b*b)) by ring; rewrite <- E,<- F; ring). pose proof (pow2_ge_0 (x1*y2-x2*y1)). lra. Qed.
Ltac enR := match goal with |- @eq _ ?a ?b => change (@eq R a b) end.
(* le couple de marees est petit *)
Lemma maree x s : bonG x -> 2/3<=x 10%nat -> s = Sx x-5/6 -> 0<s -> Rabs (tq x)<=81/4*/(s*s*s).
Proof. intros B H Es S0. destruct (loin3 x s B H Es S0) as [_ [_ [G3_ [G2_ _]]]]. destruct (ecart1 x B H) as [Hr _]. destruct B as [B3 [B2 B1]]. destruct (rr _ _ B3) as [i3 q3_]. destruct (rr _ _ B2) as [i2 q2_]. destruct (rr _ _ B1) as [i1 q1_]. destruct B3 as [g3 _]. destruct B2 as [g2 _]. destruct B1 as [g1 _].
 unfold r3 in q3_. unfold r2 in q2_. unfold r1 in q1_.
 assert (a1: Rabs (ar x)<=/x 10%nat*/x 8%nat). { unfold ar.
   pose proof (cs2 (X1 x) (Y1 x) (x 1%nat) (-x 0%nat) _ _ (Rlt_le _ _ i1) (Rlt_le _ _ i3) q1_ ltac:(rewrite <- q3_; ring)) as u1. pose proof (cs2 (X1 x) (Y1 x) (-x 1%nat) (x 0%nat) _ _ (Rlt_le _ _ i1) (Rlt_le _ _ i3) q1_ ltac:(rewrite <- q3_; ring)) as u2. unfold X1,Y1 in u1,u2. apply Rabs_le. lra. }
 assert (d1: Rabs (/x 9%nat-/x 8%nat)<=/x 10%nat). { pose proof (cs2 (x 0%nat) (x 1%nat) (-x 2%nat) (-x 3%nat) _ _ (Rlt_le _ _ i3) (Rlt_le _ _ i2) q3_ ltac:(rewrite <- q2_; ring)) as u.
   assert (E: /x 10%nat*/x 10%nat = /x 8%nat*/x 8%nat+/x 9%nat*/x 9%nat+2*(x 0%nat*x 2%nat+x 1%nat*x 3%nat)) by (rewrite <- q1_,<- q2_,<- q3_; unfold X1,Y1; ring). assert ((/x 9%nat-/x 8%nat)*(/x 9%nat-/x 8%nat)<=/x 10%nat*/x 10%nat) by lra. apply Rabs_le. split; nra. }
 set (h := x 8%nat) in *. set (k := x 9%nat) in *. set (r := /x 10%nat) in *. set (a := ar x) in *. set (S := /s) in *.
 assert (d2: Rabs (h-k)<=h*k*r). { replace (h-k) with ((h*k)*(/k-/h)) by (field; lra). rewrite Rabs_mult,(Rabs_right (h*k)) by (apply Rle_ge,Rmult_le_pos; lra). apply Rmult_le_compat_l; auto. apply Rmult_le_pos; lra. }
 unfold tq. fold a. unfold G3,G2,q3,q2. fold h k. rewrite Rabs_Ropp. replace (3*a*(h*(h*h)-k*(k*k))) with (3*((a*(h-k))*(h*h+h*k+k*k))) by ring. rewrite Rabs_mult,(Rabs_right 3) by lra. rewrite Rabs_mult,(Rabs_right (h*h+h*k+k*k)) by nra. rewrite Rabs_mult.
 assert (P: Rabs a*Rabs (h-k)<=r*/h*(h*k*r)) by (apply Rmult_le_compat; auto using Rabs_pos). replace (r*/h*(h*k*r)) with (r*r*k) in P by (field; lra).
 assert (S1: 0<S) by (unfold S; now apply Rinv_0_lt_compat). assert (r_: r*r<=9/4) by nra. assert (P2: Rabs a*Rabs (h-k)<=9/4*S). { eapply Rle_trans; [exact P|]. apply Rmult_le_compat; try lra. nra. }
 replace (/(s*s*s)) with (S*(S*S)) by (unfold S; field; lra). assert (h*h<=S*S) by (apply Rmult_le_compat; lra). assert (h*k<=S*S) by (apply Rmult_le_compat; lra). assert (k*k<=S*S) by (apply Rmult_le_compat; lra).
 assert (P3: Rabs a*Rabs (h-k)*(h*h+h*k+k*k)<=9/4*S*(3*(S*S))). { apply Rmult_le_compat; try lra. apply Rmult_le_pos; apply Rabs_pos. nra. } lra. Qed.
Lemma bornes x : bonG x -> En x = E0 -> 2/3<=x 10%nat -> 7+5/6<=Sx x -> Lb x<=-(1/4) -> (0<x 8%nat<=1 /\ 0<x 9%nat<=1 /\ 0<x 10%nat<=288) /\ forall i, (4<=i<8)%nat -> Rabs (x i)<=200.
Proof. intros B E H S C. destruct (loin3 x (Sx x-5/6) B H eq_refl ltac:(lra)) as [_ [_ [a [b _]]]]. assert (I7: /(Sx x-5/6)<=/7) by (apply Rinv_le_contravar; lra). destruct B as [[g3 _] [[g2 _] B1]]. destruct (rr _ _ B1) as [i1 q1_]. destruct B1 as [g1 _]. unfold r1 in q1_.
 set (g := x 10%nat) in *. set (vx := (5*x 4%nat-4*x 6%nat)/9). set (vy := (5*x 5%nat-4*x 7%nat)/9). set (N := U1 x*U1 x+V1 x*V1 x).
 assert (N0: 0<=N) by (unfold N; nra). assert (V0: 0<=vx*vx+vy*vy) by nra.
 assert (E1: 9/8*(vx*vx+vy*vy)+10/9*N<=20*g). { unfold En,E0 in E. fold vx vy g in E. unfold N. lra. }
 assert (N1: N<=18*g) by lra.
 assert (C1: 1/16<=/g*/g*N). { rewrite <- q1_. unfold N. pose proof (pow2_ge_0 (X1 x*U1 x+Y1 x*V1 x)) as K. assert (Q: (X1 x*X1 x+Y1 x*Y1 x)*(U1 x*U1 x+V1 x*V1 x) = Lb x*Lb x+(X1 x*U1 x+Y1 x*V1 x)^2) by (unfold Lb; ring). rewrite Q. nra. }
 assert (C2: /g*/g*N<=/g*18). { replace (/g*18) with (/g*/g*(18*g)) by (field; lra). apply Rmult_le_compat_l; auto. nra. }
 assert (g288: g<=288). { apply Rmult_le_reg_l with (/g); auto. rewrite Rinv_l by lra. lra. }
 split. { repeat split; try lra. }
 assert (Q: forall y, y*y<=5184 -> -72<=y<=72) by (intros; split; nra).
 assert (U: -72<=U1 x<=72) by (apply Q; unfold N in N1; nra). assert (V: -72<=V1 x<=72) by (apply Q; unfold N in N1; nra). assert (VX: -72<=vx<=72) by (apply Q; nra). assert (VY: -72<=vy<=72) by (apply Q; nra).
 assert (e4: x 4%nat = vx+4/9*U1 x) by (unfold vx,U1; field). assert (e5: x 5%nat = vy+4/9*V1 x) by (unfold vy,V1; field). assert (e6: x 6%nat = 5/9*U1 x-vx) by (unfold vx,U1; field). assert (e7: x 7%nat = 5/9*V1 x-vy) by (unfold vy,V1; field).
 intros i Hi. apply Rabs_le. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; try lia; lra. Qed.
(* ---- le long d'une solution ---- *)
Section Ap.
Variables (f:R->vec)(d T:R). Hypotheses (d0:0<d)(T0:0<T)(Sf:solB f (-d) T)(Cr:crit (f 0)).
Lemma Bf t : 0<=t<T -> bonG (f t). Proof. intro H. apply (bon_flot f (-d) T 0 Sf); [lra|apply Cr|lra]. Qed.
Lemma dS t : 0<=t<T -> is_derive (fun t => Sx (f t)) t (Wx (f t)). Proof. intro. apply (d_Sx f (-d) T Sf). lra. Qed.
Lemma dW t : 0<=t<T -> is_derive (fun t => Wx (f t)) t (-Fr (f t)). Proof. intro. apply (d_Wx f (-d) T Sf). lra. Qed.
Lemma dL t : 0<=t<T -> is_derive (fun t => Lb (f t)) t (tq (f t)). Proof. intro. apply (d_Lb f (-d) T Sf). lra. Qed.
Lemma cS t : 0<=t<T -> continuous (fun t => Sx (f t)) t. Proof. intro H. eapply cont_der. now apply dS. Qed.
Lemma cW t : 0<=t<T -> continuous (fun t => Wx (f t)) t. Proof. intro H. eapply cont_der. now apply dW. Qed.
Lemma cG t : 0<=t<T -> continuous (fun t => f t 10%nat) t. Proof. intro H. apply (solB_cont f (-d) T); auto. lra. Qed.
Lemma Ef t : 0<=t<T -> En (f t) = E0.
Proof. intro H. replace E0 with (En (f 0)) by apply Cr. assert (D: forall u, 0<=u<=t -> is_derive (fun t => En (f t)) u 0) by (intros; apply (d_En f (-d) T Sf); lra). apply Rle_antisym.
 - assert (Q: -En (f 0)<=-En (f t)). { apply (croit (fun t => -En (f t)) (fun _ => -0) 0 t); try lra. intros u Hu. apply dopp. now apply D. intros; lra. } lra.
 - apply (croit (fun t => En (f t)) (fun _ => 0) 0 t); try lra. exact D. intros; lra. Qed.
Definition HH (x:vec) := Wx x^2-24*/(Sx x-5/6).
Lemma d_HH t : 0<=t<T -> Sx (f t)-5/6<>0 -> is_derive (fun t => HH (f t)) t (2*Wx (f t)*(12*/((Sx (f t)-5/6)*(Sx (f t)-5/6))-Fr (f t))).
Proof. intros H N. unfold HH. evar_last. apply (is_derive_minus (fun t => Wx (f t)^2) (fun t => 24*/(Sx (f t)-5/6))). apply (is_derive_pow (fun t => Wx (f t)) 2 t _ (dW t H)). apply (is_derive_scal (fun t => /(Sx (f t)-5/6)) t 24). apply (is_derive_inv (fun t => Sx (f t)-5/6) t (Wx (f t)-0)). exact (dsub (fun t => Sx (f t)) (fun _ => 5/6) t _ _ (dS t H) (dcst (5/6) t)). exact N.
 unfold Hierarchy.minus,Hierarchy.plus,Hierarchy.opp; simpl. enR. field. intro Z. apply N. lra. Qed.
(* tant que le couple reste serre et que le corps 3 s'eloigne, celui-ci garde sa vitesse *)
Lemma mieux t : 0<=t<T -> (forall s, 0<=s<t -> 2/3<f s 10%nat /\ 0<Wx (f s)) -> 2/3<=f t 10%nat /\ 2<=Wx (f t) /\ Sx (f 0)+2*t<=Sx (f t).
Proof. intros Ht H. destruct Cr as [B0 [E0_ [S6 [v0 [K0 [g0 _]]]]]]. destruct (Req_dec t 0) as [->|n0]. split. lra. split; [|lra]. assert (0</(Sx (f 0)-5/6)) by (apply Rinv_0_lt_compat; lra). nra.
 assert (Sx_: forall s, 0<=s<=t -> 7+5/6<=Sx (f s)). { intros s Hs. eapply Rle_trans; [exact S6|]. apply (croit (fun s => Sx (f s)) (fun s => Wx (f s)) 0 s); try lra. intros u Hu. apply dS. lra. intros u Hu. apply Rlt_le,H. lra. }
 assert (Vx: forall s, 0<=s<t -> 2<=Wx (f s)). { intros s Hs. assert (Q: HH (f 0)<=HH (f s)). { apply (croit (fun s => HH (f s)) (fun t => 2*Wx (f t)*(12*/((Sx (f t)-5/6)*(Sx (f t)-5/6))-Fr (f t))) 0 s); try lra. intros u Hu. apply d_HH. lra. pose proof (Sx_ u ltac:(lra)). lra.
     intros u Hu. destruct (H u ltac:(lra)) as [a b]. pose proof (Sx_ u ltac:(lra)). destruct (loin3 (f u) (Sx (f u)-5/6) (Bf u ltac:(lra)) (Rlt_le _ _ a) eq_refl ltac:(lra)) as [_ [_ [_ [_ c]]]]. apply Rmult_le_pos; lra. }
   unfold HH in Q. pose proof (Sx_ s ltac:(lra)). assert (0</(Sx (f s)-5/6)) by (apply Rinv_0_lt_compat; lra). destruct (H s Hs) as [_ b]. nra. }
 split; [|split].
 - apply (cont_ferme (fun s => f s 10%nat) t (2/3)); try lra. now apply cG. intros s Hs. apply Rlt_le,H. lra.
 - apply (cont_ferme (fun s => Wx (f s)) t 2); try lra. now apply cW. exact Vx.
 - assert (Q: Sx (f 0)-2*0<=Sx (f t)-2*t). { apply (croit (fun s => Sx (f s)-2*s) (fun s => Wx (f s)-2) 0 t); try lra. intros s Hs. apply (is_derive_minus (fun s => Sx (f s)) (fun s => 2*s)). apply dS. lra. evar_last. apply (is_derive_scal (fun s:R => s) s 2). apply is_derive_id. unfold one; simpl. ring. intros s Hs. pose proof (Vx s ltac:(lra)). lra. } lra. Qed.
Theorem tient t : 0<=t<T -> 2/3<f t 10%nat /\ 0<Wx (f t).
Proof. revert t. apply (ind_reelle (fun t => 2/3<f t 10%nat /\ 0<Wx (f t)) T).
 - intro t. destruct (Rlt_dec (2/3) (f t 10%nat)); [|right; tauto]. destruct (Rlt_dec 0 (Wx (f t))); [left; auto|right; tauto].
 - destruct Cr as [_ [_ [_ [a [_ [b _]]]]]]. auto.
 - intros t Ht [a b]. destruct (cont_ouv (fun s => f s 10%nat) t (2/3) (cG t Ht) a) as [d1 [d1p H1]]. destruct (cont_ouv (fun s => Wx (f s)) t 0 (cW t Ht) b) as [d2 [d2p H2]]. exists (Rmin d1 d2). split. now apply Rmin_pos. intros s Hs. pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2). split; [apply H1|apply H2]; rewrite Rabs_right; lra.
 - intros t Ht H. destruct (mieux t ltac:(lra) H) as [a [b c]]. destruct Cr as [_ [_ [S6 _]]]. split; [|lra]. apply serre_; auto. apply Bf; lra. apply Ef; lra. lra. Qed.
Theorem loin_vite t : 0<=t<T -> 2/3<f t 10%nat /\ 2<=Wx (f t) /\ Sx (f 0)+2*t<=Sx (f t) /\ 7+5/6<=Sx (f t).
Proof. intro Ht. destruct (mieux t Ht) as [_ [b c]]. intros s Hs. apply tient. lra. destruct Cr as [_ [_ [S6 _]]]. split. now apply tient. split; auto. split; auto. lra. Qed.
(* la rotation du couple ne s'annule pas : les deux corps ne se touchent jamais *)
Theorem tourne t : 0<=t<T -> Lb (f t)<=-(1/4).
Proof. intro Ht. destruct Cr as [_ [_ [S6 [_ [_ [_ c0]]]]]]. assert (L: -(Lb (f 0)+81/16*/((Sx (f 0)-5/6)^2))<=-(Lb (f t)+81/16*/((Sx (f t)-5/6)^2))).
 { apply (croit (fun t => -(Lb (f t)+81/16*/((Sx (f t)-5/6)^2))) (fun t => -(tq (f t)-81/8*Wx (f t)*/((Sx (f t)-5/6)*(Sx (f t)-5/6)*(Sx (f t)-5/6)))) 0 t); try lra.
   - intros s Hs. destruct (loin_vite s ltac:(lra)) as [_ [_ [_ Ss]]]. apply dopp. evar_last. apply (is_derive_plus (fun t => Lb (f t)) (fun t => 81/16*/((Sx (f t)-5/6)^2))). apply dL. lra. apply (is_derive_scal (fun t => /((Sx (f t)-5/6)^2)) s (81/16)). apply (is_derive_inv (fun t => (Sx (f t)-5/6)^2) s). apply (is_derive_pow (fun t => Sx (f t)-5/6) 2 s (Wx (f s)-0)). exact (dsub (fun t => Sx (f t)) (fun _ => 5/6) s _ _ (dS s ltac:(lra)) (dcst (5/6) s)). apply pow_nonzero. lra.
     unfold Hierarchy.plus; simpl. enR. field. lra.
   - intros s Hs. destruct (loin_vite s ltac:(lra)) as [a [b [_ c]]]. pose proof (maree (f s) (Sx (f s)-5/6) (Bf s ltac:(lra)) (Rlt_le _ _ a) eq_refl ltac:(lra)) as M. apply Rabs_le_between in M. set (y := Sx (f s)-5/6) in *. assert (y0: 7<=y) by (unfold y; lra). assert (P: 0</(y*y*y)) by (apply Rinv_0_lt_compat; assert (0<y*y) by nra; nra). set (p := /(y*y*y)) in *. assert (81/4*p<=81/8*Wx (f s)*p) by (apply Rmult_le_compat_r; lra). lra. }
 assert (A: 0</((Sx (f t)-5/6)^2)). { destruct (loin_vite t Ht) as [_ [_ [_ c]]]. apply Rinv_0_lt_compat,pow_lt. lra. } lra. Qed.
End Ap.
