(* Resultat XLI, reciproque : des masses egales aux sommets d'un polygone regulier forment bien une configuration centrale. Les hypotheses du theoreme de Chenciner41.v ne sont donc pas vides. *)
From Coq Require Import Reals Lra Lia Psatz Arith. Require Import Ecarts41 Fractions41 Tri41 Chenciner41. Open Scope R_scope.
Section P.
Variables (n:nat)(m0 r a cx cy:R). Hypothesis n2 : (2<=n)%nat. Hypothesis m0p : 0<m0. Hypothesis rp : 0<r.
Definition tt (k:nat) := a+2*PI*INR k/INR n.
Definition px k := cx+r*cos (a+2*PI*INR k/INR n). Definition py k := cy+r*sin (a+2*PI*INR k/INR n).
Definition fi (e:nat) := PI*INR e/INR n.
Lemma np : 0<INR n. Proof. apply lt_0_INR. lia. Qed.
Lemma fi_b e : (0<e<n)%nat -> 0<fi e<PI.
Proof. intros [h1 h2]. pose proof np as N. pose proof PI_RGT_0 as Pp. assert (e0: 0<INR e) by (apply lt_0_INR; lia). assert (e1: INR e<INR n) by (apply lt_INR; lia). unfold fi. split. apply Rmult_lt_0_compat. now apply Rmult_lt_0_compat. now apply Rinv_0_lt_compat.
 apply Rmult_lt_reg_r with (INR n); auto. replace (PI*INR e/INR n*INR n) with (PI*INR e) by (field; lra). now apply Rmult_lt_compat_l. Qed.
Lemma sf e : (0<e<n)%nat -> 0<sin (fi e). Proof. intro H. destruct (fi_b e H). now apply sin_gt_0. Qed.
Definition TX i e := -sin (tt i+fi e)/(4*r^2*sin (fi e)^2). Definition TY i e := cos (tt i+fi e)/(4*r^2*sin (fi e)^2).
Lemma terme i k e : (0<e<n)%nat -> cos (tt k) = cos (tt i+2*fi e) -> sin (tt k) = sin (tt i+2*fi e) ->
 (px k-px i)/distance px py i k^3 = TX i e /\ (py k-py i)/distance px py i k^3 = TY i e.
Proof. intros He E1 E2. pose proof (sf e He) as s0. set (f := fi e) in *. set (u := tt i) in *.
 assert (X: px k-px i = -(2*r*sin f*sin (u+f))). { unfold px. fold (tt k) (tt i). fold u. rewrite E1. replace (cos u) with (cos (u+f-f)) by (f_equal; ring). replace (u+2*f) with (u+f+f) by ring. rewrite cos_plus,cos_minus. ring. }
 assert (Y: py k-py i = 2*r*sin f*cos (u+f)). { unfold py. fold (tt k) (tt i). fold u. rewrite E2. replace (sin u) with (sin (u+f-f)) by (f_equal; ring). replace (u+2*f) with (u+f+f) by ring. rewrite sin_plus,sin_minus. ring. }
 assert (D: distance px py i k = 2*r*sin f). { unfold distance. rewrite X,Y. pose proof (sin2_cos2 (u+f)) as q. unfold Rsqr in q. replace ((-(2*r*sin f*sin (u+f)))^2+(2*r*sin f*cos (u+f))^2) with ((2*r*sin f)^2*(sin (u+f)*sin (u+f)+cos (u+f)*cos (u+f))) by ring. rewrite q,Rmult_1_r. apply sqrt_pow2. apply Rmult_le_pos; lra. }
 rewrite D,X,Y. unfold TX,TY. fold f u. split; field; split; lra. Qed.
Lemma haut i j : (i+1+j<n)%nat -> tt (i+1+j) = tt i+2*fi (1+j). Proof. intros _. pose proof np. unfold tt,fi. rewrite !plus_INR. field. lra. Qed.
Lemma bas i k : (k<i)%nat -> (i<n)%nat -> tt k = tt i+2*fi (1+(n-1-i+k))-2*PI.
Proof. intros H1 H2. pose proof np. unfold tt,fi. replace (INR (1+(n-1-i+k))) with (INR n-INR i+INR k). field. lra. rewrite <-minus_INR,<-plus_INR by lia. f_equal. lia. Qed.
Lemma tour (F G:nat->R) i : (i<n)%nat -> (forall j, (i+1+j<n)%nat -> F (i+1+j)%nat = G (1+j)%nat) -> (forall k, (k<i)%nat -> F k = G (1+(n-1-i+k))%nat) ->
 som (fun k=>if Nat.eq_dec k i then 0 else m0*F k) n = m0*som (fun j=>G (1+j)%nat) (n-1).
Proof. intros Hi H1 H2. transitivity (som (fun k=>if Nat.eq_dec k i then 0 else m0*F k) (i+(1+(n-1-i)))). f_equal; lia. rewrite !som_plage. cbn [som]. rewrite Nat.add_0_r. destruct (Nat.eq_dec i i) as [_|E]; [|contradiction].
 replace (n-1)%nat with ((n-1-i)+i)%nat at 2 by lia. rewrite som_plage,Rmult_plus_distr_l,<-!som_scal.
 rewrite (som_ext (fun k=>if Nat.eq_dec k i then 0 else m0*F k) (fun k=>m0*G (1+(n-1-i+k))%nat) i) by (intros k Hk; destruct (Nat.eq_dec k i); [lia|now rewrite H2]).
 rewrite (som_ext (fun k=>if Nat.eq_dec (i+(1+k)) i then 0 else m0*F (i+(1+k))%nat) (fun j=>m0*G (1+j)%nat) (n-1-i)) by (intros k Hk; destruct (Nat.eq_dec (i+(1+k)) i); [lia|]; replace (i+(1+k))%nat with (i+1+k)%nat by lia; rewrite H1 by lia; reflexivity). ring. Qed.
Definition Ce e := cos (fi e)/(4*r^2*sin (fi e)^2). Definition Se e := sin (fi e)/(4*r^2*sin (fi e)^2).
Lemma pair e : (0<e<n)%nat -> Ce (n-e) = -Ce e.
Proof. intro H. pose proof np. unfold Ce. replace (fi (n-e)) with (PI-fi e). 2:{ unfold fi. rewrite minus_INR by lia. field. lra. } rewrite Rtrigo_facts.cos_pi_minus,Rtrigo_facts.sin_pi_minus. pose proof (sf e H). field. lra. Qed.
Lemma nulle : som (fun j=>Ce (1+j)) (n-1) = 0.
Proof. assert (E: som (fun j=>Ce (1+j)) (n-1) = -som (fun j=>Ce (1+j)) (n-1)); [|lra]. rewrite <-(som_perm (fun j=>Ce (1+j)) (fun j=>(n-2-j)%nat) (n-1)) at 1 by (intros; lia). replace (-som (fun j=>Ce (1+j)) (n-1)) with (-1*som (fun j=>Ce (1+j)) (n-1)) by ring. rewrite <-som_scal. apply som_ext. intros j Hj. replace (1+(n-2-j))%nat with (n-(1+j))%nat by lia. rewrite pair by lia. ring. Qed.
Definition Lam := som (fun j=>Se (1+j)) (n-1).
Lemma som_pos (f:nat->R) k : (forall j, (j<k)%nat -> 0<f j) -> (0<k)%nat -> 0<som f k. Proof. induction k as [|k IH]; intros H K. lia. cbn [som]. pose proof (H k ltac:(lia)). destruct k. cbn. lra. pose proof (IH ltac:(intros; apply H; lia) ltac:(lia)). lra. Qed.
Lemma Lam0 : 0<Lam. Proof. apply som_pos; [|lia]. intros j Hj. pose proof (sf (1+j) ltac:(lia)) as s. unfold Se. apply Rmult_lt_0_compat; auto. apply Rinv_0_lt_compat. apply Rmult_lt_0_compat. apply Rmult_lt_0_compat. lra. now apply pow_lt. now apply pow_lt. Qed.
Lemma centrale i : (i<n)%nat -> attraction_x n (fun _=>m0) px py i = -(m0*Lam/r)*(px i-cx) /\ attraction_y n (fun _=>m0) px py i = -(m0*Lam/r)*(py i-cy).
Proof. intro Hi. assert (P1: forall j, (i+1+j<n)%nat -> (px (i+1+j)%nat-px i)/distance px py i (i+1+j)%nat^3 = TX i (1+j) /\ (py (i+1+j)%nat-py i)/distance px py i (i+1+j)%nat^3 = TY i (1+j)).
 { intros j Hj. apply terme. lia. now rewrite haut. now rewrite haut. }
 assert (P2: forall k, (k<i)%nat -> (px k-px i)/distance px py i k^3 = TX i (1+(n-1-i+k)) /\ (py k-py i)/distance px py i k^3 = TY i (1+(n-1-i+k))).
 { intros k Hk. apply terme. lia. rewrite (bas i k Hk Hi). set (z := tt i+2*fi (1+(n-1-i+k))). rewrite <-(cos_2PI z) at 1 || idtac. replace (cos z) with (cos (z-2*PI+2*PI)) by (f_equal; ring). now rewrite cos_plus,cos_2PI,sin_2PI,Rmult_1_r,Rmult_0_r,Rminus_0_r.
   rewrite (bas i k Hk Hi). set (z := tt i+2*fi (1+(n-1-i+k))). replace (sin z) with (sin (z-2*PI+2*PI)) by (f_equal; ring). now rewrite sin_plus,cos_2PI,sin_2PI,Rmult_1_r,Rmult_0_r,Rplus_0_r. }
 unfold attraction_x,attraction_y. rewrite (tour (fun k=>(px k-px i)/distance px py i k^3) (TX i) i Hi (fun j h=>proj1 (P1 j h)) (fun k h=>proj1 (P2 k h))),(tour (fun k=>(py k-py i)/distance px py i k^3) (TY i) i Hi (fun j h=>proj2 (P1 j h)) (fun k h=>proj2 (P2 k h))).
 assert (A: som (fun j=>TX i (1+j)) (n-1) = -cos (tt i)*Lam). { rewrite (som_ext _ (fun j=>-sin (tt i)*Ce (1+j)+-cos (tt i)*Se (1+j))) by (intros j Hj; pose proof (sf (1+j) ltac:(lia)); unfold TX,Ce,Se; rewrite sin_plus; field; split; lra). rewrite som_plus,!som_scal,nulle. unfold Lam. ring. }
 assert (B: som (fun j=>TY i (1+j)) (n-1) = -sin (tt i)*Lam). { rewrite (som_ext _ (fun j=>cos (tt i)*Ce (1+j)+-sin (tt i)*Se (1+j))) by (intros j Hj; pose proof (sf (1+j) ltac:(lia)); unfold TY,Ce,Se; rewrite cos_plus; field; split; lra). rewrite som_plus,!som_scal,nulle. unfold Lam. ring. }
 rewrite A,B. unfold px,py. fold (tt i). split; field; lra. Qed.
(* le centre du cercle est le centre de masse *)
Lemma telescope (g:nat->R) k : som (fun j=>g (S j)-g j) k = g k-g 0%nat. Proof. induction k as [|k IH]; cbn [som]. ring. rewrite IH. ring. Qed.
Lemma sommes : som (fun k=>cos (tt k)) n = 0 /\ som (fun k=>sin (tt k)) n = 0.
Proof. pose proof np as N. pose proof (sf 1 ltac:(lia)) as s1. assert (F1: forall k, tt k+fi 1 = tt (S k)-fi 1) by (intro k; unfold tt,fi; rewrite (S_INR k); change (INR 1) with 1; field; lra).
 assert (T: tt n-fi 1 = tt 0-fi 1+2*PI) by (unfold tt; change (INR 0) with 0; field; lra). split; apply Rmult_eq_reg_l with (2*sin (fi 1)); try lra; rewrite Rmult_0_r,<-som_scal.
 - rewrite (som_ext _ (fun k=>sin (tt (S k)-fi 1)-sin (tt k-fi 1))) by (intros k _; rewrite <-F1,sin_plus,sin_minus; ring). rewrite (telescope (fun k=>sin (tt k-fi 1))),T,sin_plus,cos_2PI,sin_2PI. ring.
 - rewrite (som_ext _ (fun k=>-1*cos (tt (S k)-fi 1)-(-1*cos (tt k-fi 1)))) by (intros k _; rewrite <-F1,cos_plus,cos_minus; ring). rewrite (telescope (fun k=>-1*cos (tt k-fi 1))),T,cos_plus,cos_2PI,sin_2PI. ring. Qed.
Lemma som_cst c k : som (fun _=>c) k = c*INR k. Proof. induction k as [|k IH]; cbn [som]. cbn. ring. rewrite IH,S_INR. ring. Qed.
Lemma masse : som (fun k=>m0*px k) n/som (fun _=>m0) n = cx /\ som (fun k=>m0*py k) n/som (fun _=>m0) n = cy.
Proof. pose proof np as N. destruct sommes as [s1 s2]. rewrite som_cst. split.
 - rewrite (som_ext _ (fun k=>m0*cx+(m0*r)*cos (tt k))) by (intros k _; unfold px,tt; ring). rewrite som_plus,som_cst,som_scal,s1. field. lra.
 - rewrite (som_ext _ (fun k=>m0*cy+(m0*r)*sin (tt k))) by (intros k _; unfold py,tt; ring). rewrite som_plus,som_cst,som_scal,s2. field. lra. Qed.
Lemma sur_cercle i : (px i-cx)^2+(py i-cy)^2 = r^2. Proof. unfold px,py. pose proof (sin2_cos2 (a+2*PI*INR i/INR n)) as q. unfold Rsqr in q. match type of q with ?u = 1 => transitivity (r^2*u) end. ring. rewrite q. ring. Qed.
Lemma distincts_lt i k : (i<k)%nat -> (k<n)%nat -> (px i,py i)<>(px k,py k).
Proof. intros H1 H2 E. injection E as E1 E2. pose proof (terme i k (1+(k-i-1)) ltac:(lia)) as T. assert (Q: tt k = tt i+2*fi (1+(k-i-1))) by (rewrite <-haut by lia; f_equal; lia). destruct (T ltac:(now rewrite Q) ltac:(now rewrite Q)) as [t1 t2]. pose proof (sf (1+(k-i-1)) ltac:(lia)) as s.
 rewrite E1,Rminus_diag_eq in t1 by reflexivity. rewrite E2,Rminus_diag_eq in t2 by reflexivity. unfold Rdiv in t1 at 1. unfold Rdiv in t2 at 1. rewrite Rmult_0_l in t1,t2. set (f := fi (1+(k-i-1))) in *. assert (D: 0</(4*r^2*sin f^2)) by (apply Rinv_0_lt_compat; repeat apply Rmult_lt_0_compat; try lra).
 unfold TX,TY,Rdiv in t1,t2. fold f in t1,t2. pose proof (sin2_cos2 (tt i+f)) as q. unfold Rsqr in q. assert (z1: sin (tt i+f) = 0) by nra. assert (z2: cos (tt i+f) = 0) by nra. rewrite z1,z2 in q. lra. Qed.
End P.
(* Pour tout n >= 2, le polygone regulier a masses egales verifie toutes les hypotheses du theoreme : ces configurations existent. *)
Theorem reciproque (n:nat)(m0 r a cx cy:R) : (2<=n)%nat -> 0<m0 -> 0<r ->
 let m := fun _:nat=>m0 in let x := fun k=>cx+r*cos (a+2*PI*INR k/INR n) in let y := fun k=>cy+r*sin (a+2*PI*INR k/INR n) in
 (forall i k, (i<n)%nat -> (k<n)%nat -> i<>k -> (x i,y i)<>(x k,y k)) /\
 som (fun k=>m k*x k) n/som m n = cx /\ som (fun k=>m k*y k) n/som m n = cy /\
 (forall i, (i<n)%nat -> (x i-cx)^2+(y i-cy)^2 = r^2) /\
 exists la, 0<la /\ forall i, (i<n)%nat -> attraction_x n m x y i = -la*(x i-cx) /\ attraction_y n m x y i = -la*(y i-cy).
Proof. intros n2 m0p rp m x y. split; [|split; [|split; [|split]]].
 - intros i k Hi Hk E. destruct (Nat.lt_total i k) as [L|[L|L]]; [|contradiction|]. exact (distincts_lt n r a cx cy n2 rp i k L Hk). intro Q. symmetry in Q. exact (distincts_lt n r a cx cy n2 rp k i L Hi Q).
 - apply (masse n m0 r a cx cy n2 m0p). - apply (masse n m0 r a cx cy n2 m0p). - intros i _. apply (sur_cercle n r a cx cy).
 - exists (m0*Lam n r/r). split. apply Rdiv_lt_0_compat; auto. apply Rmult_lt_0_compat; auto. now apply Lam0. intros i Hi. now apply (centrale n m0 r a cx cy n2 rp i). Qed.
Print Assumptions reciproque.
