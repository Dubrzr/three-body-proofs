(* La descente : de tout triangle de motif (-,+,-) a un triangle equilateral vingt fois plus serre (en racine), pour le prix du choc moins le prix qui reste. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Topo31 Lisse31 Relie31 Coupe31 RotS31 Seg31 Tour31 Cert31 Iso31 Hopf31 Equi31 Signe31 Chem31 Forme31 Lagc31. Open Scope R_scope.
Section P.
(* les quatre nombres de la forme : A = |u|^2, U0 = |u|, C et S2 *)
Variables A U0 C S2 : R. Hypotheses (HA : 1/2<=A<=1) (U00 : 0<U0) (UU : U0*U0 = A) (HC : 0.9238<=C<=1) (CC : C*C = (1+U0)/2) (HS : S2 = (1-U0)/2).
Definition Xt (t:R) := (1-t)*C+t/20. Definition Pt (t:R) := (Xt t*Xt t-(1-t)*(1-t)*S2)/U0. Definition Qt (t:R) := (1-t)*Xt t/C.
Definition Pd (t:R) := (2*Xt t*(1/20-C)+2*(1-t)*S2)/U0. Definition Qd (t:R) := (-Xt t+(1-t)*(1/20-C))/C.
Definition mt (t:R) := Xt t*Xt t+(1-t)*(1-t)*S2. Definition Lc := 1-C/10+1/400.
Lemma U1 : 0.7071<=U0<=1.
Proof. split; apply Rnot_lt_le; intro N. assert (U0*U0<0.7071*0.7071) by (apply Rmult_le_0_lt_compat; lra). lra. assert (1*1<U0*U0) by (apply Rmult_le_0_lt_compat; lra). lra. Qed.
Lemma S20 : 0<=S2<=1/2. Proof. pose proof U1. lra. Qed.
Lemma CS : C*C-S2 = U0 /\ C*C+S2 = 1 /\ 4*(C*C)*S2 = 1-A. Proof. rewrite CC,HS,<- UU. repeat split; field. Qed.
Lemma X1 t : 0<=t<=1 -> 1/20<=Xt t<=1 /\ (1-t)*C<=Xt t. Proof. intro Ht. unfold Xt. assert (0<=(1-t)*(C-1/20)) by (apply Rmult_le_pos; lra). assert ((1-t)*C<=(1-t)*1) by (apply Rmult_le_compat_l; lra). lra. Qed.
Lemma m1 t : 0<=t<=1 -> 1/400<=mt t<=1.
Proof. intro Ht. destruct (X1 t Ht) as [[a b] c]. pose proof S20 as s. destruct CS as [_ [e _]]. unfold mt. split. assert (1/20*(1/20)<=Xt t*Xt t) by (apply Rmult_le_compat; lra). assert (0<=(1-t)*(1-t)*S2) by (apply Rmult_le_pos; [apply Rmult_le_pos; lra|lra]). lra.
 assert (Xc: Xt t<=C). { unfold Xt. assert (0<=t*(C-1/20)) by (apply Rmult_le_pos; lra). lra. } assert (Xt t*Xt t<=C*C) by (apply Rmult_le_compat; lra). assert ((1-t)*(1-t)<=1*1) by (apply Rmult_le_compat; lra). assert ((1-t)*(1-t)*S2<=1*S2) by (apply Rmult_le_compat_r; lra). lra. Qed.
Lemma f1 t : Pt t^2*A+Qt t^2*(1-A) = mt t^2.
Proof. destruct CS as [_ [_ e]]. rewrite <- e,<- UU. unfold Pt,Qt,mt. field. lra. Qed.
Lemma f2 t : Pd t^2*A+Qd t^2*(1-A) = 4*mt t*Lc.
Proof. destruct CS as [_ [e1 e2]]. rewrite <- e2,<- UU. unfold Pd,Qd,mt,Lc. replace (1-C/10+1/400) with ((1/20-C)*(1/20-C)+S2) by lra. field. lra. Qed.
Lemma PQ t : 0<=t<=1 -> 0<=Qt t /\ Qt t<=Pt t /\ (0<t -> Qt t<Pt t).
Proof. intro Ht. destruct (X1 t Ht) as [[a b] c]. pose proof S20 as s. destruct CS as [e _]. assert (i: 0</(U0*C)) by (apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; lra).
 assert (D: Pt t-Qt t = t/20*(C*Xt t+(1-t)*S2)*/(U0*C)). { unfold Pt,Qt. replace (t/20) with (Xt t-(1-t)*C) by (unfold Xt; ring). rewrite <- e. field. split; lra. }
 assert (q: 0<C*Xt t+(1-t)*S2). { assert (0<C*Xt t) by (apply Rmult_lt_0_compat; lra). assert (0<=(1-t)*S2) by (apply Rmult_le_pos; lra). lra. } split; [|split].
 - unfold Qt. apply Rmult_le_pos. apply Rmult_le_pos; lra. left. apply Rinv_0_lt_compat. lra.
 - assert (0<=t/20*(C*Xt t+(1-t)*S2)*/(U0*C)) by (repeat apply Rmult_le_pos; lra). lra.
 - intro t0. assert (0<t/20*(C*Xt t+(1-t)*S2)*/(U0*C)) by (repeat apply Rmult_lt_0_compat; lra). lra. Qed.
Definition ka t := Pt t*Qt t/mt t^2.
Lemma ka1 t : 0<=t<=1 -> 0<=ka t<=1.
Proof. intro Ht. destruct (PQ t Ht) as [a [b _]]. pose proof (m1 t Ht) as M. pose proof (f1 t) as F. assert (0<mt t^2) by (apply pow_lt; lra). unfold ka. split. apply Rmult_le_pos. apply Rmult_le_pos; lra. left. now apply Rinv_0_lt_compat.
 apply (Rmult_le_reg_r (mt t^2)); auto. replace (Pt t*Qt t/mt t^2*mt t^2) with (Pt t*Qt t) by (field; lra). rewrite <- F. assert (0<=(Pt t-Qt t)*(A*Pt t-(1-A)*Qt t)). { apply Rmult_le_pos. lra. assert ((1-A)*Qt t<=A*Pt t) by (apply Rmult_le_compat; lra). lra. } lra. Qed.
Lemma ka2 t : 0.97<=t<=1 -> ka t<=0.61.
Proof. intro Ht. assert (Ht': 0<=t<=1) by lra. destruct (X1 t Ht') as [[a b] c]. pose proof (m1 t Ht') as M. pose proof U1 as u. pose proof S20 as s. assert (M2: 0<mt t^2) by (apply pow_lt; lra). set (X := Xt t) in *. set (j := 1-t).
 assert (J: j<=0.61*(U0*C)*X). { assert (uc: 0.6532<=U0*C). { replace 0.6532 with (0.6532/0.9238*0.9238) by lra. apply Rmult_le_compat; lra. } apply Rle_trans with (0.61*0.6532*X). 2:{ apply Rmult_le_compat_r; lra. } unfold X,Xt. fold j. assert (0.9238*j<=j*C) by (rewrite Rmult_comm; apply Rmult_le_compat_l; unfold j; lra). unfold j in *. lra. }
 unfold ka. apply (Rmult_le_reg_r (mt t^2)); auto. replace (Pt t*Qt t/mt t^2*mt t^2) with ((X*X-j*j*S2)*(j*X)*/(U0*C)). 2:{ unfold Pt,Qt. fold X j. field. repeat split; lra. }
 assert (i: 0<U0*C) by (apply Rmult_lt_0_compat; lra). apply (Rmult_le_reg_r (U0*C)); auto. rewrite Rmult_assoc,Rinv_l by lra. rewrite Rmult_1_r. assert (jS: 0<=j*j*S2) by (apply Rmult_le_pos; [apply Rmult_le_pos; unfold j; lra|lra]).
 apply Rle_trans with (X*X*(X*X)*(0.61*(U0*C))). 2:{ replace (0.61*mt t^2*(U0*C)) with (mt t*mt t*(0.61*(U0*C))) by ring. apply Rmult_le_compat_r. lra. assert (X*X<=mt t) by (unfold mt; fold X j; lra). apply Rmult_le_compat; auto; apply Rmult_le_pos; lra. }
 apply Rle_trans with (X*X*(j*X)). apply Rmult_le_compat_r. apply Rmult_le_pos; unfold j; lra. lra. replace (X*X*(X*X)*(0.61*(U0*C))) with (X*X*X*(0.61*(U0*C)*X)) by ring. replace (X*X*(j*X)) with (X*X*X*j) by ring. apply Rmult_le_compat_l. repeat apply Rmult_le_pos; lra. exact J. Qed.
Lemma Dp t : is_derive Pt t (Pd t) /\ is_derive Qt t (Qd t).
Proof. unfold Pt,Qt,Pd,Qd,Xt. split; auto_derive; auto; field; lra. Qed.
End P.
(* le potentiel d'une forme intermediaire *)
Lemma mel1 k s n : 0<=k<=1 -> 0<s -> 0<n -> n^2 = 1-k+k*s^2 -> /n<=1-k+k*/s.
Proof. intros Hk s0 n0 E. assert (N: 1-k+k*s<=n). { apply Rnot_lt_le. intro L. assert (n*n<(1-k+k*s)*(1-k+k*s)) by (apply Rmult_le_0_lt_compat; lra). assert (0<=k*(1-k)*(1-s)^2) by (apply Rmult_le_pos; [apply Rmult_le_pos; lra|apply pow2_ge_0]). lra. }
 assert (i0: 0</s) by now apply Rinv_0_lt_compat. assert (B0: 0<=1-k+k*/s) by (assert (0<=k*/s) by (apply Rmult_le_pos; lra); lra). apply (Rmult_le_reg_r n); auto. rewrite Rinv_l by lra. apply Rle_trans with ((1-k+k*/s)*(1-k+k*s)). 2:{ apply Rmult_le_compat_l; auto. }
 replace ((1-k+k*/s)*(1-k+k*s)) with (1+k*(1-k)*((1-s)^2*/s)) by (field; lra). assert (0<=k*(1-k)*((1-s)^2*/s)). { apply Rmult_le_pos. apply Rmult_le_pos; lra. apply Rmult_le_pos. apply pow2_ge_0. lra. } lra. Qed.
Lemma mel2 k s n : 0<=k<=1 -> 0<s -> 0<n -> n^2 = 1-k+k*s^2 -> /n^2<=1+/s^2.
Proof. intros Hk s0 n0 E. assert (n2: 0<n^2) by now apply pow_lt. assert (s2: 0<s^2) by now apply pow_lt. apply (Rmult_le_reg_r (n^2)); auto. rewrite Rinv_l by lra. rewrite E. replace ((1+/s^2)*(1-k+k*s^2)) with (1+(1-k)*/s^2+k*s^2) by (field; lra). assert (0<=(1-k)*/s^2) by (apply Rmult_le_pos; [lra|left; now apply Rinv_0_lt_compat]). assert (0<=k*s^2) by (apply Rmult_le_pos; lra). lra. Qed.
