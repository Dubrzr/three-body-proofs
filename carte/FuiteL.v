(* L'evasion, avec les seules lois de Newton : si l'etoile c s'eloigne assez vite d'un couple (a,b) assez serre, elle s'eloigne pour toujours. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Open Scope R_scope.
(* ---- outils (d'apres Evade14.v, resultat XIII) ---- *)
Lemma ind_reelle (P:R->Prop) T : (forall t, {P t}+{~P t}) -> P 0 -> (forall t, 0<=t<T -> P t -> exists d, 0<d /\ forall s, t<s<t+d -> P s) ->
 (forall t, 0<t<T -> (forall s, 0<=s<t -> P s) -> P t) -> forall t, 0<=t<T -> P t.
Proof. intros De P0 Ou Fe t1 Ht1. destruct (De t1) as [|N]; auto. exfalso. set (E := fun t => 0<=t<=t1 /\ forall s, 0<=s<=t -> P s).
 assert (B: bound E) by (exists t1; intros x [Hx _]; lra). assert (NE: exists x, E x). { exists 0. split. lra. intros s Hs. now replace s with 0 by lra. }
 destruct (completeness E B NE) as [m [U L]]. assert (m0: 0<=m). { apply U. split. lra. intros s Hs. now replace s with 0 by lra. } assert (m1: m<=t1) by (apply L; intros x [Hx _]; lra).
 assert (Q: forall s, 0<=s<m -> P s). { intros s Hs. destruct (De s) as [|n]; auto. exfalso. assert (m<=s); [|lra]. apply L. intros x [Hx Px]. destruct (Rle_dec x s); auto. exfalso. apply n,Px. lra. }
 assert (Pm: P m). { destruct (Req_dec m 0) as [->|n]; auto. apply Fe; auto. lra. } destruct (Req_dec m t1) as [e|n]. apply N. now rewrite <- e.
 destruct (Ou m ltac:(lra) Pm) as [d [d0 Hd]]. set (e := Rmin (d/2) (t1-m)). assert (e0: 0<e /\ e<=d/2 /\ e<=t1-m) by (unfold e; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]).
 assert (m+e<=m); [|lra]. apply U. split. lra. intros s Hs. destruct (Rlt_dec s m) as [a|a]. apply Q. lra. destruct (Req_dec s m) as [->|b]; auto. apply Hd. lra. Qed.
Lemma cont_ouv (h:R->R) t c : continuous h t -> c<h t -> exists d, 0<d /\ forall s, Rabs (s-t)<d -> c<h s.
Proof. intros C H. destruct (proj1 (filterlim_locally h (h t)) C (mkposreal (h t-c) ltac:(lra))) as [d Hd]. exists d. split. apply cond_pos. intros s Hs. specialize (Hd s Hs). change (Rabs (h s-h t)<h t-c) in Hd. apply Rabs_lt_between in Hd. lra. Qed.
Lemma cont_ferme (h:R->R) t c : 0<t -> continuous h t -> (forall s, 0<=s<t -> c<=h s) -> c<=h t.
Proof. intros t0 C H. destruct (Rle_dec c (h t)) as [|n]; auto. exfalso. destruct (cont_ouv (fun s => -h s) t (-c)) as [d [d0 Hd]]. apply (continuous_opp h). exact C. lra.
 set (s := Rmax 0 (t-d/2)). assert (Hs: 0<=s<t /\ t-d/2<=s) by (unfold s; split; [split; [apply Rmax_l|apply Rmax_lub_lt; lra]|apply Rmax_r]). pose proof (H s ltac:(lra)). specialize (Hd s). rewrite Rabs_left in Hd by lra. specialize (Hd ltac:(lra)). lra. Qed.
Lemma croit (h dh:R->R) a b : a<=b -> (forall t, a<=t<=b -> is_derive h t (dh t)) -> (forall t, a<t<b -> 0<=dh t) -> h a<=h b.
Proof. intros ab D N. destruct (Req_dec a b) as [->|n]. lra. destruct (MVT_cor2 h dh a b ltac:(lra)) as [c [E Hc]]. { intros c Hc. apply is_derive_Reals. now apply D. } specialize (N c Hc). assert (0<=dh c*(b-a)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma UD (f:R->R) t l : is_derive f t l -> Derive (fun x => f x) t = l. Proof. intro H. exact (is_derive_unique f t l H). Qed.
Lemma cder (f:R->R) t l : is_derive f t l -> continuous f t. Proof. intro H. apply (ex_derive_continuous f t). now exists l. Qed.
(* ---- deux inegalites ---- *)
Lemma csb a b c d : (a*c+b*d)*(a*c+b*d)<=(a*a+b*b)*(c*c+d*d). Proof. assert (0<=(a*d-b*c)*(a*d-b*c)) by apply Rle_0_sqr. nra. Qed.
Lemma cs_sq a b c d R D : 0<=R -> 0<=D -> R*R = a*a+b*b -> D*D = c*c+d*d -> a*c+b*d<=R*D.
Proof. intros HR HD E1 E2. destruct (Rle_dec (a*c+b*d) 0). assert (0<=R*D) by now apply Rmult_le_pos. lra. apply Rnot_lt_le. intro L. pose proof (csb a b c d) as K. rewrite <- E1,<- E2 in K. assert (0<=R*D) by now apply Rmult_le_pos. nra. Qed.
Section Ineg.
Variables px py rx ry R c d1 d2 : R.
Hypotheses (R0:0<R)(c0:0<c)(HR:R*R = px*px+py*py)(HS:rx*rx+ry*ry<=c*c)(Hc:c*c<R*R)(p1:0<d1)(p2:0<d2)(D1:d1*d1 = (px+rx)*(px+rx)+(py+ry)*(py+ry))(D2:d2*d2 = (px-rx)*(px-rx)+(py-ry)*(py-ry)).
Let S := rx*rx+ry*ry. Let X := R*R.
Lemma S0 : 0<=S. Proof. unfold S. pose proof (Rle_0_sqr rx). pose proof (Rle_0_sqr ry). unfold Rsqr in *. lra. Qed.
Lemma AB : (X-S)*(X-S)<=(d1*d1)*(d2*d2) /\ d1*d1+d2*d2 = 2*(X+S).
Proof. set (q := px*rx+py*ry). assert (E1: d1*d1 = X+S+2*q) by (rewrite D1; unfold X,S,q; rewrite HR; ring). assert (E2: d2*d2 = X+S-2*q) by (rewrite D2; unfold X,S,q; rewrite HR; ring). split; [|lra]. rewrite E1,E2. pose proof (csb px py rx ry) as K. fold q in K. rewrite <- HR in K. fold X S in K. nra. Qed.
Lemma inv_som : /(d1*d1)+/(d2*d2)<=2*(X+c*c)/((X-c*c)*(X-c*c)).
Proof. destruct AB as [P E]. pose proof S0 as s0. fold S in HS. fold X in Hc. assert (q1: 0<d1*d1) by nra. assert (q2: 0<d2*d2) by nra. replace (/(d1*d1)+/(d2*d2)) with (2*(X+S)*/((d1*d1)*(d2*d2))) by (rewrite <- E; field; split; nra).
 assert (a: 0<(X-c*c)*(X-c*c)) by nra. assert (b: (X-c*c)*(X-c*c)<=(X-S)*(X-S)) by nra. unfold Rdiv. apply Rmult_le_compat. nra. apply Rlt_le,Rinv_0_lt_compat. nra. nra. apply Rinv_le_contravar; nra. Qed.
Lemma pot2 : /d1+/d2<=2*R/(X-c*c).
Proof. destruct AB as [P E]. pose proof S0 as s0. fold S in HS. fold X in Hc. assert (q: 0<d1*d2) by now apply Rmult_lt_0_compat. assert (P2: X-S<=d1*d2). { apply Rnot_lt_le. intro L. assert (0<X-S) by nra. assert ((d1*d2)*(d1*d2)<(X-S)*(X-S)) by nra. nra. }
 assert (K: (d1+d2)*(X-S)<=2*R*(d1*d2)). { assert (Q: (d1+d2)*(d1+d2) = 2*(X+S)+2*(d1*d2)) by lra. set (u := d1*d2) in *. set (v := d1+d2) in *. assert (v0: 0<v) by (unfold v; lra). assert (xs: 0<=X-S) by lra. apply Rnot_lt_le. intro L. assert (L2: (2*R*u)*(2*R*u)<(v*(X-S))*(v*(X-S))) by (assert (0<=2*R*u) by nra; nra).
   replace ((v*(X-S))*(v*(X-S))) with ((v*v)*((X-S)*(X-S))) in L2 by ring. rewrite Q in L2. replace ((2*R*u)*(2*R*u)) with (4*X*(u*u)) in L2 by (unfold X; ring). assert (4*X*(u*u)-(2*(X+S)+2*u)*((X-S)*(X-S)) = 2*(u-(X-S))*((X+X)*u+(X-S)*(X+S))) by ring. assert (0<=(u-(X-S))*((X+X)*u+(X-S)*(X+S))) by (apply Rmult_le_pos; [lra|]; assert (0<=X*u) by nra; assert (0<=(X-S)*(X+S)) by nra; lra). lra. }
 replace (/d1+/d2) with ((d1+d2)*/(d1*d2)) by (field; lra). assert (a: 0<X-c*c) by lra. assert (b: 0<X-S) by lra. apply Rle_trans with (2*R*/(X-S)). apply Rmult_le_reg_r with ((d1*d2)*(X-S)). now apply Rmult_lt_0_compat. replace ((d1+d2)*/(d1*d2)*(d1*d2*(X-S))) with ((d1+d2)*(X-S)) by (field; lra). replace (2*R*/(X-S)*(d1*d2*(X-S))) with (2*R*(d1*d2)) by (field; lra). exact K.
 unfold Rdiv. apply Rmult_le_compat_l. lra. apply Rinv_le_contravar; lra. Qed.
Lemma attr2 : (px*(px+rx)+py*(py+ry))/d1^3+(px*(px-rx)+py*(py-ry))/d2^3<=R*(2*(X+c*c)/((X-c*c)*(X-c*c))).
Proof. pose proof inv_som as I. pose proof (cs_sq px py (px+rx) (py+ry) R d1 ltac:(lra) ltac:(lra) HR D1) as C1. pose proof (cs_sq px py (px-rx) (py-ry) R d2 ltac:(lra) ltac:(lra) HR D2) as C2.
 assert (G: forall x d, 0<d -> x<=R*d -> x/d^3<=R*/(d*d)). { intros x d Hd Hx. replace (R*/(d*d)) with ((R*d)/d^3) by (field; lra). unfold Rdiv. apply Rmult_le_compat_r; auto. apply Rlt_le,Rinv_0_lt_compat. now apply pow_lt. }
 pose proof (G _ _ p1 C1). pose proof (G _ _ p2 C2). apply Rle_trans with (R*(/(d1*d1)+/(d2*d2))). lra. apply Rmult_le_compat_l; lra. Qed.
End Ineg.
