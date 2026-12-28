(* Resultat XXXIV. Trois corps qui suivent la meme route avec le meme horaire, a des decalages 0, a et b : si les masses ne sont pas egales, la vitesse aireolaire de chacun est constante. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Renverse. Open Scope R_scope.
Inductive axis := Ax | Ay | Az.
Definition sm (f:axis->R) := f Ax+f Ay+f Az.
Lemma der_shift (f:R->R) (s t l:R) : is_derive f (t+s) l -> is_derive (fun t => f (t+s)) t l.
Proof. intro H. evar_last. apply (is_derive_comp (K:=R_AbsRing) (V:=R_NormedModule) f (fun t => t+s)). exact H. auto_derive; auto. change (1*l = l). ring. Qed.
Lemma der_u (f:R->R) (t l1 l2:R) : is_derive f t l1 -> is_derive f t l2 -> l1 = l2.
Proof. intros A B. apply is_derive_unique in A. apply is_derive_unique in B. congruence. Qed.
Lemma der_lin3 (a b c:R) (f g h:R->R) (t df dg dh:R) : is_derive f t df -> is_derive g t dg -> is_derive h t dh -> is_derive (fun t => a*f t+b*g t+c*h t) t (a*df+b*dg+c*dh).
Proof. intros F G H. apply (is_derive_plus (V:=R_NormedModule) (fun t => a*f t+b*g t) (fun t => c*h t)). apply (is_derive_plus (V:=R_NormedModule) (fun t => a*f t) (fun t => b*g t)). all: now apply is_derive_scal. Qed.
Lemma der_wed (f g u v:R->R) (t f' g' u' v':R) : is_derive f t f' -> is_derive g t g' -> is_derive u t u' -> is_derive v t v' -> is_derive (fun t => f t*v t-g t*u t) t (f'*v t+f t*v'-(g'*u t+g t*u')).
Proof. intros F G U V. apply (is_derive_minus (V:=R_NormedModule) (fun t => f t*v t) (fun t => g t*u t)); apply (is_derive_mult (K:=R_AbsRing)); auto; intros; apply Rmult_comm. Qed.
(* le calcul : une quantite quadratique ne peut verifier la recurrence de coefficient k que si k = 2, k = -1 ou si elle ne bouge pas *)
Lemma quadratique k c x0 x1 y0 y1 u0 u1 v0 v1 : let xm := k*x0-x1 in let ym := k*y0-y1 in let um := k*u0-u1 in let vm := k*v0-v1 in let xn := k*xm-x0 in let yn := k*ym-y0 in let un := k*um-u0 in let vn := k*vm-v0 in
 (x1*v1-y1*u1)+(xm*vm-ym*um)-k*(x0*v0-y0*u0) = (2-k)*c -> (x0*v0-y0*u0)+(xn*vn-yn*un)-k*(xm*vm-ym*um) = (2-k)*c -> (k-2)*(k+1)*((xm*vm-ym*um)-(x0*v0-y0*u0)) = 0.
Proof. cbv zeta. intros H1 H2.
 assert (I: k^2*((x0*v0-y0*u0)+((k*x0-x1)*(k*v0-v1)-(k*y0-y1)*(k*u0-u1)))-((k*x0-x1)*(k*v0-v1)-(k*y0-y1)*(k*u0-u1))+(x1*v1-y1*u1)-((k*(k*x0-x1)-x0)*(k*(k*v0-v1)-v0)-(k*(k*y0-y1)-y0)*(k*(k*u0-u1)-u0))+(x0*v0-y0*u0) = 2*k^2*(x0*v0-y0*u0)) by ring.
 set (Wm := (k*x0-x1)*(k*v0-v1)-(k*y0-y1)*(k*u0-u1)) in *. set (Wn := (k*(k*x0-x1)-x0)*(k*(k*v0-v1)-v0)-(k*(k*y0-y1)-y0)*(k*(k*u0-u1)-u0)) in *. set (W1 := x1*v1-y1*u1) in *. set (W0 := x0*v0-y0*u0) in *.
 assert (E1: W1 = (2-k)*c+k*W0-Wm) by lra. assert (E2: Wn = (2-k)*c+k*Wm-W0) by lra. rewrite E1,E2 in I. lra. Qed.
Section S.
Variable phi:R->R. Hypothesis phi_pos : forall r, 0<r -> 0<phi r. Hypothesis phi_inj : forall r s, 0<r -> 0<s -> phi r = phi s -> r = s.
Variables (m1 m2 m3:R) (T a b:R) (q p:axis->R->R).
Hypotheses (h1:0<m1)(h2:0<m2)(h3:0<m3)(HT:0<T).
Hypothesis Pq : forall c, per T (q c).
Definition D s t := sqrt (sm (fun c => (q c s-q c t)^2)).
Hypotheses (C12:forall t, 0<D t (t+a))(C13:forall t, 0<D t (t+b))(C23:forall t, 0<D (t+a) (t+b)).
Definition s12 t := phi (D t (t+a)). Definition s13 t := phi (D t (t+b)). Definition s23 t := phi (D (t+a) (t+b)).
Definition G1 c t := m2*s12 t*(q c (t+a)-q c t)+m3*s13 t*(q c (t+b)-q c t).
Definition G2 c t := m1*s12 t*(q c t-q c (t+a))+m3*s23 t*(q c (t+b)-q c (t+a)).
Definition G3 c t := m1*s13 t*(q c t-q c (t+b))+m2*s23 t*(q c (t+a)-q c (t+b)).
Hypotheses (Dq:forall c t, is_derive (q c) t (p c t))(Dp1:forall c t, is_derive (p c) t (G1 c t))(Dp2:forall c t, is_derive (p c) (t+a) (G2 c t))(Dp3:forall c t, is_derive (p c) (t+b) (G3 c t)).
Hypothesis P0 : forall c t, m1*q c t+m2*q c (t+a)+m3*q c (t+b) = 0.
Let M := m1+m2+m3.
Lemma Mpos : 0<M. Proof. unfold M. lra. Qed.
Lemma cq c : cont (q c). Proof. apply (cont_der _ (p c)). apply Dq. Qed.
Lemma cp c : cont (p c). Proof. apply (cont_der _ (G1 c)). apply Dp1. Qed.
Lemma Pp c : per T (p c).
Proof. intro t. apply (der_u (fun t => q c (t+T)) t). apply der_shift,Dq. apply (is_derive_ext (q c)). intro s. symmetry. apply Pq. apply Dq. Qed.
Lemma P1 c t : m1*p c t+m2*p c (t+a)+m3*p c (t+b) = 0.
Proof. apply (der_u (fun t => m1*q c t+m2*q c (t+a)+m3*q c (t+b)) t). apply der_lin3. apply Dq. apply der_shift,Dq. apply der_shift,Dq.
 apply (is_derive_ext (fun _ => 0)). intro s. symmetry. apply P0. apply (is_derive_const (V:=R_NormedModule)). Qed.
Definition ka := (m3^2-m1^2-m2^2)/(m1*m2). Definition kb := (m2^2-m1^2-m3^2)/(m1*m3).
Section Rec.
Variable f:R->R. Hypotheses (Cf:cont f)(Pf:per T f)(R0:forall t, m1*f t+m2*f (t+a)+m3*f (t+b) = 0).
Lemma ra t : f (t+a)+f (t-a) = ka*f t.
Proof. pose proof (rec_a T HT m1 m2 m3 a b f Cf Pf R0 t) as H. unfold ka. apply (Rmult_eq_reg_l (m1*m2)). rewrite H. field. split; lra. apply Rgt_not_eq. now apply Rmult_lt_0_compat. Qed.
Lemma rb t : f (t+b)+f (t-b) = kb*f t.
Proof. assert (R1: forall t, m1*f t+m3*f (t+b)+m2*f (t+a) = 0) by (intro s; rewrite <- (R0 s); ring).
 pose proof (rec_a T HT m1 m3 m2 b a f Cf Pf R1 t) as H. unfold kb. apply (Rmult_eq_reg_l (m1*m3)). rewrite H. field. split; lra. apply Rgt_not_eq. now apply Rmult_lt_0_compat. Qed.
End Rec.
Lemma sm_0 f : (forall c, f c = 0) -> sm f = 0. Proof. intro H. unfold sm. rewrite !H. ring. Qed.
Lemma ka2 : ka<>2.
Proof. intro K. assert (E: forall c t, q c (t+a) = q c t). { intro c. apply (rec_2 T HT). apply cq. apply Pq. intro t. rewrite (ra (q c) (cq c) (Pq c) (P0 c) t),K. ring. }
 pose proof (C12 0) as H. unfold D in H. rewrite sm_0,sqrt_0 in H. lra. intro c. rewrite E. ring. Qed.
Lemma kb2 : kb<>2.
Proof. intro K. assert (E: forall c t, q c (t+b) = q c t). { intro c. apply (rec_2 T HT). apply cq. apply Pq. intro t. rewrite (rb (q c) (cq c) (Pq c) (P0 c) t),K. ring. }
 pose proof (C13 0) as H. unfold D in H. rewrite sm_0,sqrt_0 in H. lra. intro c. rewrite E. ring. Qed.
(* vitesse aireolaire *)
Definition w c d t := q c t*p d t-q d t*p c t.
Lemma Dw c d t : is_derive (w c d) t (q c t*G1 d t-q d t*G1 c t).
Proof. evar_last. apply der_wed; [apply Dq|apply Dq|apply Dp1|apply Dp1]. ring. Qed.
Lemma Dw2 c d t : is_derive (w c d) (t+a) (q c (t+a)*G2 d t-q d (t+a)*G2 c t).
Proof. evar_last. apply der_wed; [apply Dq|apply Dq|apply Dp2|apply Dp2]. ring. Qed.
Lemma Dw3 c d t : is_derive (w c d) (t+b) (q c (t+b)*G3 d t-q d (t+b)*G3 c t).
Proof. evar_last. apply der_wed; [apply Dq|apply Dq|apply Dp3|apply Dp3]. ring. Qed.
Definition Lz c d := (m1*w c d 0+m2*w c d (0+a)+m3*w c d (0+b))/M.
Lemma Lz_ok c d t : m1*w c d t+m2*w c d (t+a)+m3*w c d (t+b) = M*Lz c d.
Proof. unfold Lz. transitivity (m1*w c d 0+m2*w c d (0+a)+m3*w c d (0+b)); [|field; apply Rgt_not_eq,Mpos].
 apply (cst_der (fun t => m1*w c d t+m2*w c d (t+a)+m3*w c d (t+b))). intro s. evar_last. apply der_lin3. apply Dw. apply der_shift,Dw2. apply der_shift,Dw3. unfold G1,G2,G3. ring. Qed.
Definition w0 c d t := w c d t-Lz c d.
Lemma cw c d : cont (w0 c d). Proof. apply cont_minus. apply (cont_der _ _ (Dw c d)). apply cont_cst. Qed.
Lemma Pw c d : per T (w0 c d). Proof. intro t. unfold w0,w. now rewrite !Pq,!Pp. Qed.
Lemma R0w c d t : m1*w0 c d t+m2*w0 c d (t+a)+m3*w0 c d (t+b) = 0.
Proof. unfold w0. pose proof (Lz_ok c d t). unfold M in H. lra. Qed.
Lemma dicho_a c d t : (ka-2)*(ka+1)*(w0 c d (t-a)-w0 c d t) = 0.
Proof. pose proof (fun c s => ra (q c) (cq c) (Pq c) (P0 c) s) as Q. pose proof (fun c s => ra (p c) (cp c) (Pp c) (P1 c) s) as P. pose proof (ra (w0 c d) (cw c d) (Pw c d) (R0w c d)) as W.
 assert (Q1: forall e, q e (t-a) = ka*q e t-q e (t+a)) by (intro e; rewrite <- Q; ring). assert (P1': forall e, p e (t-a) = ka*p e t-p e (t+a)) by (intro e; rewrite <- P; ring).
 assert (Q2: forall e, q e (t-a-a) = ka*q e (t-a)-q e t) by (intro e; rewrite <- Q; replace (t-a+a) with t by ring; ring). assert (P2': forall e, p e (t-a-a) = ka*p e (t-a)-p e t) by (intro e; rewrite <- P; replace (t-a+a) with t by ring; ring).
 pose proof (W t) as W1. pose proof (W (t-a)) as W2. replace (t-a+a) with t in W2 by ring. unfold w0,w in W1,W2 |- *. rewrite Q2,Q2,P2',P2' in W2. rewrite Q1,Q1,P1',P1' in W1. rewrite !Q1,!P1' in W2. rewrite !Q1,!P1'.
 replace ((ka*q c t-q c (t+a))*(ka*p d t-p d (t+a))-(ka*q d t-q d (t+a))*(ka*p c t-p c (t+a))-Lz c d-(q c t*p d t-q d t*p c t-Lz c d)) with ((ka*q c t-q c (t+a))*(ka*p d t-p d (t+a))-(ka*q d t-q d (t+a))*(ka*p c t-p c (t+a))-(q c t*p d t-q d t*p c t)) by ring.
 apply (quadratique ka (Lz c d)); lra. Qed.
Lemma dicho_b c d t : (kb-2)*(kb+1)*(w0 c d (t-b)-w0 c d t) = 0.
Proof. pose proof (fun c s => rb (q c) (cq c) (Pq c) (P0 c) s) as Q. pose proof (fun c s => rb (p c) (cp c) (Pp c) (P1 c) s) as P. pose proof (rb (w0 c d) (cw c d) (Pw c d) (R0w c d)) as W.
 assert (Q1: forall e, q e (t-b) = kb*q e t-q e (t+b)) by (intro e; rewrite <- Q; ring). assert (P1': forall e, p e (t-b) = kb*p e t-p e (t+b)) by (intro e; rewrite <- P; ring).
 assert (Q2: forall e, q e (t-b-b) = kb*q e (t-b)-q e t) by (intro e; rewrite <- Q; replace (t-b+b) with t by ring; ring). assert (P2': forall e, p e (t-b-b) = kb*p e (t-b)-p e t) by (intro e; rewrite <- P; replace (t-b+b) with t by ring; ring).
 pose proof (W t) as W1. pose proof (W (t-b)) as W2. replace (t-b+b) with t in W2 by ring. unfold w0,w in W1,W2 |- *. rewrite Q2,Q2,P2',P2' in W2. rewrite Q1,Q1,P1',P1' in W1. rewrite !Q1,!P1' in W2. rewrite !Q1,!P1'.
 replace ((kb*q c t-q c (t+b))*(kb*p d t-p d (t+b))-(kb*q d t-q d (t+b))*(kb*p c t-p c (t+b))-Lz c d-(q c t*p d t-q d t*p c t-Lz c d)) with ((kb*q c t-q c (t+b))*(kb*p d t-p d (t+b))-(kb*q d t-q d (t+b))*(kb*p c t-p c (t+b))-(q c t*p d t-q d t*p c t)) by ring.
 apply (quadratique kb (Lz c d)); lra. Qed.
Lemma ka1 : ka = -1 -> m3^2-m1^2-m2^2 = -(m1*m2). Proof. unfold ka. intro H. transitivity ((m3^2-m1^2-m2^2)/(m1*m2)*(m1*m2)). field. split; lra. rewrite H. ring. Qed.
Lemma kb1 : kb = -1 -> m2^2-m1^2-m3^2 = -(m1*m3). Proof. unfold kb. intro H. transitivity ((m2^2-m1^2-m3^2)/(m1*m3)*(m1*m3)). field. split; lra. rewrite H. ring. Qed.
Theorem aires : ~(m1 = m2 /\ m2 = m3) -> forall c d t, w c d t = Lz c d.
Proof. intros N c d. enough (Z: forall t, w0 c d t = 0) by (intro t; specialize (Z t); unfold w0 in Z; lra).
 assert (A: ka<> -1 -> forall t, w0 c d (t+a) = w0 c d t). { intros K t. pose proof (dicho_a c d (t+a)) as H. replace (t+a-a) with t in H by ring. pose proof ka2. apply Rmult_integral in H. destruct H as [H|H]; [|lra]. apply Rmult_integral in H. destruct H; exfalso; [apply H0|apply K]; lra. }
 assert (B: kb<> -1 -> forall t, w0 c d (t+b) = w0 c d t). { intros K t. pose proof (dicho_b c d (t+b)) as H. replace (t+b-b) with t in H by ring. pose proof kb2. apply Rmult_integral in H. destruct H as [H|H]; [|lra]. apply Rmult_integral in H. destruct H; exfalso; [apply H0|apply K]; lra. }
 destruct (Req_EM_T ka (-1)) as [Ka|Ka]; destruct (Req_EM_T kb (-1)) as [Kb|Kb]; intro t.
 - exfalso. apply N. pose proof (ka1 Ka). pose proof (kb1 Kb). assert (E1: m1*(m2+m3-2*m1) = 0) by lra. apply Rmult_integral in E1. destruct E1 as [E1|E1]; [lra|]. assert (E2: (m3-m2)*(2*(m3+m2)-m1) = 0) by lra. apply Rmult_integral in E2. destruct E2; lra.
 - pose proof (R0w c d t) as r1. rewrite (B Kb) in r1. pose proof (R0w c d (t-a)) as r2. rewrite (B Kb) in r2. replace (t-a+a) with t in r2 by ring. pose proof (ra (w0 c d) (cw c d) (Pw c d) (R0w c d) t) as r3. rewrite Ka in r3.
  assert (E: (m2^2+(m1+m3)^2-m2*(m1+m3))*w0 c d t = 0). { assert (e1: m2*w0 c d (t+a) = -((m1+m3)*w0 c d t)) by lra. assert (e2: (m1+m3)*w0 c d (t-a) = -(m2*w0 c d t)) by lra.
   assert (e3: (m1+m3)*(m2*w0 c d (t+a))+m2*((m1+m3)*w0 c d (t-a)) = -(m2*(m1+m3)*w0 c d t)) by (transitivity (m2*(m1+m3)*(w0 c d (t+a)+w0 c d (t-a))); [ring|rewrite r3; ring]). rewrite e1,e2 in e3. lra. }
  apply Rmult_integral in E. destruct E as [E|E]; auto. exfalso. assert (0<m2*(m1+m3)) by (apply Rmult_lt_0_compat; lra). pose proof (Rle_0_sqr (m2-(m1+m3))) as S. unfold Rsqr in S. lra.
 - pose proof (R0w c d t) as r1. rewrite (A Ka) in r1. pose proof (R0w c d (t-b)) as r2. rewrite (A Ka) in r2. replace (t-b+b) with t in r2 by ring. pose proof (rb (w0 c d) (cw c d) (Pw c d) (R0w c d) t) as r3. rewrite Kb in r3.
  assert (E: (m3^2+(m1+m2)^2-m3*(m1+m2))*w0 c d t = 0). { assert (e1: m3*w0 c d (t+b) = -((m1+m2)*w0 c d t)) by lra. assert (e2: (m1+m2)*w0 c d (t-b) = -(m3*w0 c d t)) by lra.
   assert (e3: (m1+m2)*(m3*w0 c d (t+b))+m3*((m1+m2)*w0 c d (t-b)) = -(m3*(m1+m2)*w0 c d t)) by (transitivity (m3*(m1+m2)*(w0 c d (t+b)+w0 c d (t-b))); [ring|rewrite r3; ring]). rewrite e1,e2 in e3. lra. }
  apply Rmult_integral in E. destruct E as [E|E]; auto. exfalso. assert (0<m3*(m1+m2)) by (apply Rmult_lt_0_compat; lra). pose proof (Rle_0_sqr (m3-(m1+m2))) as S. unfold Rsqr in S. lra.
 - pose proof (R0w c d t) as r1. rewrite (A Ka),(B Kb) in r1. assert (E: (m1+m2+m3)*w0 c d t = 0) by lra. apply Rmult_integral in E. destruct E; lra. Qed.

Lemma sm_ext f g : (forall c, f c = g c) -> sm f = sm g. Proof. intro H. unfold sm. now rewrite !H. Qed.
Lemma sm2 f : 0<=sm (fun c => (f c)^2). Proof. unfold sm. pose proof (pow2_ge_0 (f Ax)). pose proof (pow2_ge_0 (f Ay)). pose proof (pow2_ge_0 (f Az)). lra. Qed.
Lemma csm (f:axis->R->R) : (forall c, cont (f c)) -> cont (fun t => sm (fun c => f c t)). Proof. intro H. unfold sm. apply cont_plus. apply cont_plus. all: apply H. Qed.
Lemma cpow2 f : cont f -> cont (fun t => (f t)^2). Proof. intro H. apply (cont_ext (fun t => f t*f t)). intro; ring. now apply cont_mult. Qed.
Lemma signe h : cont h -> (forall t, h t<>0) -> forall s t, 0<h s -> 0<h t.
Proof. intros C Z s t H. destruct (Rlt_dec 0 (h t)) as [K|K]; auto. exfalso. assert (h t<0) by (destruct (Rtotal_order (h t) 0) as [L|[L|L]]; [auto|elim (Z t L)|elim (K L)]).
 destruct (IVT_gen h s t 0) as [x [_ X]]. intro x. apply continuity_pt_filterlim, C. unfold Rmin,Rmax. repeat destruct Rle_dec; lra. exact (Z x X). Qed.
Lemma mono_per f df : per T f -> (forall t, is_derive f t (df t)) -> (forall t, 0<df t) -> False.
Proof. intros P Df H. destruct (MVT_gen f 0 T df) as [x [_ X]]. intros; apply Df. intros x _. apply continuity_pt_filterlim. exact (cont_der f df Df x). pose proof (P 0) as E. rewrite Rplus_0_l in E. rewrite E in X. pose proof (H x). assert (0<df x*(T-0)) by (apply Rmult_lt_0_compat; lra). lra. Qed.
(* les trois distances, au carre *)
Definition r12 t := sm (fun c => (q c t-q c (t+a))^2). Definition r13 t := sm (fun c => (q c t-q c (t+b))^2). Definition r23 t := sm (fun c => (q c (t+a)-q c (t+b))^2).
Lemma sqrt_pos0 x : 0<sqrt x -> 0<x. Proof. intro H. destruct (Rlt_dec 0 x); auto. rewrite sqrt_neg_0 in H; lra. Qed.
Lemma r12p t : 0<r12 t. Proof. apply sqrt_pos0,C12. Qed. Lemma r13p t : 0<r13 t. Proof. apply sqrt_pos0,C13. Qed. Lemma r23p t : 0<r23 t. Proof. apply sqrt_pos0,C23. Qed.
Section Diff.
Hypothesis N : ~(m1 = m2 /\ m2 = m3).
Lemma centrale1 c d t : q c t*G1 d t-q d t*G1 c t = 0.
Proof. apply (der_u (w c d) t). apply Dw. apply (is_derive_ext (fun _ => Lz c d)). intro s. symmetry. now apply aires. apply (is_derive_const (V:=R_NormedModule)). Qed.
Lemma centrale2 c d t : q c (t+a)*G2 d t-q d (t+a)*G2 c t = 0.
Proof. apply (der_u (w c d) (t+a)). apply Dw2. apply (is_derive_ext (fun _ => Lz c d)). intro s. symmetry. now apply aires. apply (is_derive_const (V:=R_NormedModule)). Qed.
Definition z c d t := q c t*q d (t+a)-q d t*q c (t+a).
Lemma z13 c d t : m2*z c d t+m3*(q c t*q d (t+b)-q d t*q c (t+b)) = 0.
Proof. unfold z. transitivity (q c t*(m1*q d t+m2*q d (t+a)+m3*q d (t+b))-q d t*(m1*q c t+m2*q c (t+a)+m3*q c (t+b))); [ring|]. rewrite !P0. ring. Qed.
Lemma z23 c d t : m3*(q c (t+a)*q d (t+b)-q d (t+a)*q c (t+b)) = m1*z c d t.
Proof. unfold z. apply Rminus_diag_uniq. transitivity (q c (t+a)*(m1*q d t+m2*q d (t+a)+m3*q d (t+b))-q d (t+a)*(m1*q c t+m2*q c (t+a)+m3*q c (t+b))); [ring|]. rewrite !P0. ring. Qed.
Lemma choix1 c d t : m2*(s12 t-s13 t)*z c d t = 0.
Proof. pose proof (centrale1 c d t) as H. pose proof (z13 c d t) as K. unfold G1 in H. transitivity (m2*s12 t*z c d t-s13 t*(m2*z c d t+m3*(q c t*q d (t+b)-q d t*q c (t+b)))+m3*s13 t*(q c t*q d (t+b)-q d t*q c (t+b))); [ring|]. rewrite K,Rmult_0_r,Rminus_0_r. rewrite <- H. unfold z. ring. Qed.
Lemma choix2 c d t : m1*(s12 t-s23 t)*z c d t = 0.
Proof. pose proof (centrale2 c d t) as H. pose proof (z23 c d t) as K. unfold G2 in H. transitivity (m1*s12 t*z c d t-s23 t*(m3*(q c (t+a)*q d (t+b)-q d (t+a)*q c (t+b)))); [rewrite K; ring|]. transitivity (-(q c (t+a)*(m1*s12 t*(q d t-q d (t+a))+m3*s23 t*(q d (t+b)-q d (t+a)))-q d (t+a)*(m1*s12 t*(q c t-q c (t+a))+m3*s23 t*(q c (t+b)-q c (t+a))))); [unfold z; ring|]. rewrite H. ring. Qed.
Lemma alternative t : (forall c d, z c d t = 0) \/ (r12 t = r13 t /\ r12 t = r23 t).
Proof. destruct (Req_EM_T (s12 t) (s13 t)) as [E|E]; [destruct (Req_EM_T (s12 t) (s23 t)) as [F|F]|].
 - right. split; apply sqrt_inj; try (apply Rlt_le; first [apply r12p|apply r13p|apply r23p]). apply phi_inj; [apply C12|apply C13|exact E]. apply phi_inj; [apply C12|apply C23|exact F].
 - left. intros c d. pose proof (choix2 c d t) as H. apply Rmult_integral in H. destruct H as [H|H]; auto. apply Rmult_integral in H. destruct H; exfalso; [lra|apply F; lra].
 - left. intros c d. pose proof (choix1 c d t) as H. apply Rmult_integral in H. destruct H as [H|H]; auto. apply Rmult_integral in H. destruct H; exfalso; [lra|apply E; lra]. Qed.
(* triangle equilateral : aire et distances au centre *)
Lemma equi_dot t : r12 t = r13 t -> r12 t = r23 t -> 2*sm (fun c => (q c (t+a)-q c t)*(q c (t+b)-q c t)) = r12 t.
Proof. intros E F. assert (I: r23 t = r12 t+r13 t-2*sm (fun c => (q c (t+a)-q c t)*(q c (t+b)-q c t))) by (unfold r23,r12,r13,sm; ring). lra. Qed.
Lemma Mz c d t : M*z c d t = m3*((q c (t+a)-q c t)*(q d (t+b)-q d t)-(q d (t+a)-q d t)*(q c (t+b)-q c t)).
Proof. pose proof (z13 c d t) as A. pose proof (z23 c d t) as B. unfold M. unfold z in *. lra. Qed.
Definition S2 t := z Ax Ay t^2+z Ay Az t^2+z Az Ax t^2.
Lemma equi_aire t : r12 t = r13 t -> r12 t = r23 t -> M^2*S2 t = 3/4*m3^2*r12 t^2.
Proof. intros E F. pose proof (equi_dot t E F) as Do. unfold S2. transitivity ((M*z Ax Ay t)^2+(M*z Ay Az t)^2+(M*z Az Ax t)^2); [ring|]. rewrite !Mz.
 transitivity (m3^2*(r12 t*r13 t-(sm (fun c => (q c (t+a)-q c t)*(q c (t+b)-q c t)))^2)); [unfold r12,r13,sm; ring|]. rewrite <- E. replace (sm (fun c => (q c (t+a)-q c t)*(q c (t+b)-q c t))) with (r12 t/2) by lra. field. Qed.
Definition hh t := M^2*S2 t-3/8*m3^2*r12 t^2.
Lemma c_hh : cont hh.
Proof. assert (Q: forall c s, cont (fun t => q c (t+s))) by (intros c s; apply cont_shift,cq).
 assert (Z: forall c d, cont (z c d)) by (intros c d; unfold z; apply cont_minus; apply cont_mult; auto; apply cq).
 unfold hh. apply cont_minus; apply cont_scal. unfold S2. apply cont_plus. apply cont_plus. all: try (apply cpow2; apply Z). apply cpow2. unfold r12. apply (csm (fun c t => (q c t-q c (t+a))^2)). intro c. apply cpow2. apply cont_minus; auto. apply cq. Qed.
Lemma hh_col t : (forall c d, z c d t = 0) -> hh t<0.
Proof. intro H. unfold hh,S2. rewrite !H. pose proof (r12p t). assert (0<m3^2*r12 t^2) by (apply Rmult_lt_0_compat; apply pow_lt; lra). lra. Qed.
Lemma hh_equi t : r12 t = r13 t -> r12 t = r23 t -> 0<hh t.
Proof. intros E F. unfold hh. rewrite equi_aire by auto. pose proof (r12p t). assert (0<m3^2*r12 t^2) by (apply Rmult_lt_0_compat; apply pow_lt; lra). lra. Qed.
Lemma toujours : (forall t c d, z c d t = 0) \/ (forall t, r12 t = r13 t /\ r12 t = r23 t).
Proof. assert (Z: forall t, hh t<>0). { intro t. destruct (alternative t) as [H|[E F]]. pose proof (hh_col t H). lra. pose proof (hh_equi t E F). lra. }
 destruct (alternative 0) as [H|[E F]].
 - left. intro t. destruct (alternative t) as [K|[E F]]; auto. exfalso. pose proof (signe hh c_hh Z t 0 (hh_equi t E F)). pose proof (hh_col 0 H). lra.
 - right. intro t. destruct (alternative t) as [K|K]; auto. exfalso. pose proof (signe hh c_hh Z 0 t (hh_equi 0 E F)). pose proof (hh_col t K). lra. Qed.
(* premier cas : toujours equilateral *)
Definition nn t := sm (fun c => q c t^2).
Lemma cnn : cont nn. Proof. unfold nn. apply (csm (fun c t => q c t^2)). intro c. apply cpow2,cq. Qed.
Lemma pnn : per T nn. Proof. intro t. unfold nn. apply sm_ext. intro c. now rewrite Pq. Qed.
Lemma norme1 t : r12 t = r13 t -> r12 t = r23 t -> M^2*nn t = r12 t*(m2^2+m3^2+m2*m3).
Proof. intros E F. pose proof (equi_dot t E F) as Do. unfold nn. transitivity (sm (fun c => (M*q c t)^2)); [unfold sm; ring|].
 rewrite (sm_ext _ (fun c => (m2*(q c (t+a)-q c t)+m3*(q c (t+b)-q c t))^2)) by (intro c; replace (M*q c t) with (-(m2*(q c (t+a)-q c t)+m3*(q c (t+b)-q c t))) by (pose proof (P0 c t); unfold M; lra); ring).
 transitivity (m2^2*r12 t+m3^2*r13 t+m2*m3*(2*sm (fun c => (q c (t+a)-q c t)*(q c (t+b)-q c t)))); [unfold r12,r13,sm; ring|]. rewrite Do,<- E. ring. Qed.
Lemma norme2 t : r12 t = r13 t -> r12 t = r23 t -> M^2*nn (t+a) = r12 t*(m1^2+m3^2+m1*m3).
Proof. intros E F. pose proof (equi_dot t E F) as Do. unfold nn. transitivity (sm (fun c => (M*q c (t+a))^2)); [unfold sm; ring|].
 rewrite (sm_ext _ (fun c => (m1*(q c (t+a)-q c t)+m3*(q c (t+a)-q c (t+b)))^2)) by (intro c; replace (M*q c (t+a)) with (m1*(q c (t+a)-q c t)+m3*(q c (t+a)-q c (t+b))) by (pose proof (P0 c t); unfold M; lra); ring).
 transitivity (m1^2*r12 t+m3^2*r23 t+m1*m3*(2*r12 t-2*sm (fun c => (q c (t+a)-q c t)*(q c (t+b)-q c t)))); [unfold r12,r23,sm; ring|]. rewrite Do,<- F. ring. Qed.
Lemma norme3 t : r12 t = r13 t -> r12 t = r23 t -> M^2*nn (t+b) = r12 t*(m1^2+m2^2+m1*m2).
Proof. intros E F. pose proof (equi_dot t E F) as Do. unfold nn. transitivity (sm (fun c => (M*q c (t+b))^2)); [unfold sm; ring|].
 rewrite (sm_ext _ (fun c => (m1*(q c (t+b)-q c t)+m2*(q c (t+b)-q c (t+a)))^2)) by (intro c; replace (M*q c (t+b)) with (m1*(q c (t+b)-q c t)+m2*(q c (t+b)-q c (t+a))) by (pose proof (P0 c t); unfold M; lra); ring).
 transitivity (m1^2*r13 t+m2^2*r23 t+m1*m2*(2*r13 t-2*sm (fun c => (q c (t+a)-q c t)*(q c (t+b)-q c t)))); [unfold r13,r23,sm; ring|]. rewrite Do,<- F,<- E. ring. Qed.
Lemma M2p : 0<M^2. Proof. apply pow_lt,Mpos. Qed.
Lemma rapport s k1 k2 : 0<k1 -> (forall t, M^2*nn t = r12 t*k1) -> (forall t, M^2*nn (t+s) = r12 t*k2) -> k1 = k2.
Proof. intros K1 H1 H2. assert (Hp: forall t, 0<nn t). { intro t. pose proof M2p. apply (Rmult_lt_reg_l (M^2)); auto. rewrite Rmult_0_r,H1. apply Rmult_lt_0_compat; auto. apply r12p. }
 assert (E: forall t, k1*nn (t+s)+(-k2)*nn t+0*0 = 0). { intro t. pose proof M2p. apply (Rmult_eq_reg_l (M^2)); [|lra]. transitivity (k1*(M^2*nn (t+s))-k2*(M^2*nn t)); [ring|]. rewrite H2,H1. ring. }
 assert (I: k1*mo T nn+(-k2)*mo T nn+0*mo T (fun _ => 0) = 0). { rewrite <- (mo_shift T nn s cnn pnn) at 1. rewrite <- mo_lin3; [|exact (cont_shift _ s cnn)|exact cnn|apply cont_cst]. transitivity (mo T (fun _ => 0)); [apply mo_ext; exact E|apply mo_0]. }
 assert (J: (k1-k2)*mo T nn = 0) by lra. apply Rmult_integral in J. destruct J as [J|J]; [lra|]. exfalso. pose proof (mo_nul T HT nn cnn pnn ltac:(intro t; apply Rlt_le,Hp) J 0). pose proof (Hp 0). lra. Qed.
Lemma equi_faux : ~(forall t, r12 t = r13 t /\ r12 t = r23 t).
Proof. intro H. apply N. assert (K: 0<m2^2+m3^2+m2*m3) by (assert (0<m2*m3) by (apply Rmult_lt_0_compat; lra); pose proof (pow2_ge_0 m2); pose proof (pow2_ge_0 m3); lra).
 pose proof (rapport a _ _ K (fun t => norme1 t (proj1 (H t)) (proj2 (H t))) (fun t => norme2 t (proj1 (H t)) (proj2 (H t)))) as A.
 pose proof (rapport b _ _ K (fun t => norme1 t (proj1 (H t)) (proj2 (H t))) (fun t => norme3 t (proj1 (H t)) (proj2 (H t)))) as B.
 assert (A': (m2-m1)*(m1+m2+m3) = 0) by lra. assert (B': (m3-m1)*(m1+m2+m3) = 0) by lra. apply Rmult_integral in A'. apply Rmult_integral in B'. destruct A',B'; lra. Qed.
(* second cas : toujours alignes *)
Section Col.
Hypothesis Z : forall t c d, z c d t = 0.
Lemma Zb t c d : q c t*q d (t+b)-q d t*q c (t+b) = 0.
Proof. pose proof (z13 c d t) as H. rewrite Z in H. assert (m3*(q c t*q d (t+b)-q d t*q c (t+b)) = 0) as K by lra. apply Rmult_integral in K. destruct K; [lra|auto]. Qed.
Lemma dZ t c d : p c t*q d (t+a)+q c t*p d (t+a)-(p d t*q c (t+a)+q d t*p c (t+a)) = 0.
Proof. apply (der_u (z c d) t). unfold z. apply (der_wed (q c) (q d) (fun t => q c (t+a)) (fun t => q d (t+a))); try apply Dq; apply der_shift,Dq. apply (is_derive_ext (fun _ => 0)). intro s. symmetry. apply Z. apply (is_derive_const (V:=R_NormedModule)). Qed.
Lemma dZb t c d : p c t*q d (t+b)+q c t*p d (t+b)-(p d t*q c (t+b)+q d t*p c (t+b)) = 0.
Proof. apply (der_u (fun t => q c t*q d (t+b)-q d t*q c (t+b)) t). apply (der_wed (q c) (q d) (fun t => q c (t+b)) (fun t => q d (t+b))); try apply Dq; apply der_shift,Dq. apply (is_derive_ext (fun _ => 0)). intro s. symmetry. apply Zb. apply (is_derive_const (V:=R_NormedModule)). Qed.
Lemma propor (x y:axis->R) c : (forall c d, x c*y d-x d*y c = 0) -> x c<>0 -> forall e, y e = y c/x c*x e.
Proof. intros H X e. pose proof (H c e) as K. apply (Rmult_eq_reg_l (x c)); auto. transitivity (x e*y c). lra. field. auto. Qed.
Lemma oppose (x y pp r:axis->R) K c d : (forall c d, x c*y d-x d*y c = 0) -> x c*pp d-x d*pp c = K -> y c*r d-y d*r c = K -> pp c*y d+x c*r d-(pp d*y c+x d*r c) = 0 -> K<>0 -> (forall e, y e = x e) \/ (forall e, y e = -x e).
Proof. intros H1 H2 H3 H4 HK. assert (X: exists l, forall e, y e = l*x e).
 { destruct (Req_EM_T (x c) 0) as [A|A]. destruct (Req_EM_T (x d) 0) as [B|B]. exfalso. apply HK. rewrite <- H2,A,B. ring. exists (y d/x d). now apply propor. exists (y c/x c). now apply propor. }
 destruct X as [l L]. rewrite !L in *. assert (E: l*K = x c*r d-x d*r c) by (rewrite <- H2; lra). assert (F: l*(x c*r d-x d*r c) = K) by (rewrite <- H3; ring). rewrite <- E in F.
 assert (G: (l-1)*(l+1)*K = 0) by lra. apply Rmult_integral in G. destruct G as [G|G]; [|elim (HK G)]. apply Rmult_integral in G. destruct G as [G|G]; [left|right]; intro e; rewrite L; [replace l with 1 by lra|replace l with (-1) by lra]; ring. Qed.
Lemma Lz0 c d : Lz c d = 0.
Proof. destruct (Req_EM_T (Lz c d) 0) as [E|E]; auto. exfalso. pose proof (aires N) as W. unfold w in W.
 destruct (oppose (fun e => q e 0) (fun e => q e (0+a)) (fun e => p e 0) (fun e => p e (0+a)) (Lz c d) c d (Z 0) (W c d 0) (W c d (0+a)) (dZ 0 c d) E) as [A|A].
 - pose proof (r12p 0) as H. unfold r12 in H. rewrite sm_0 in H. lra. intro e. rewrite (A e). ring.
 - destruct (oppose (fun e => q e 0) (fun e => q e (0+b)) (fun e => p e 0) (fun e => p e (0+b)) (Lz c d) c d (Zb 0) (W c d 0) (W c d (0+b)) (dZb 0 c d) E) as [B|B].
  + pose proof (r13p 0) as H. unfold r13 in H. rewrite sm_0 in H. lra. intro e. rewrite (B e). ring.
  + pose proof (r23p 0) as H. unfold r23 in H. rewrite sm_0 in H. lra. intro e. rewrite (A e),(B e). ring. Qed.
Lemma w00 c d t : q c t*p d t-q d t*p c t = 0. Proof. pose proof (aires N c d t) as W. rewrite Lz0 in W. exact W. Qed.
Lemma xr t c d : q c t*p d (t+a)-q d t*p c (t+a) = 0 /\ q c (t+a)*p d t-q d (t+a)*p c t = 0.
Proof. pose proof (dZ t c d) as H. assert (A: q c (t+a)*p d t-q d (t+a)*p c t = 0 -> q c t*p d (t+a)-q d t*p c (t+a) = 0) by (intro; lra). enough (B: q c (t+a)*p d t-q d (t+a)*p c t = 0) by auto. clear A.
 assert (X: (exists l, forall e, q e (t+a) = l*q e t) \/ (q c t = 0 /\ q d t = 0)). { destruct (Req_EM_T (q c t) 0) as [A|A]. destruct (Req_EM_T (q d t) 0) as [B|B]. now right. left. exists (q d (t+a)/q d t). apply (propor (fun e => q e t) (fun e => q e (t+a))); auto. apply Z. left. exists (q c (t+a)/q c t). apply (propor (fun e => q e t) (fun e => q e (t+a))); auto. apply Z. }
 destruct X as [[l L]|[A B]]. rewrite !L. transitivity (l*(q c t*p d t-q d t*p c t)); [ring|]. rewrite w00. ring. rewrite A,B in H. lra. Qed.
Definition V c t := q c (t+a)-q c t. Definition V' c t := p c (t+a)-p c t.
Lemma DV c t : is_derive (V c) t (V' c t). Proof. apply (is_derive_minus (V:=R_NormedModule) (fun t => q c (t+a)) (q c)). apply der_shift,Dq. apply Dq. Qed.
Lemma VV c d t : V c t*V' d t = V d t*V' c t.
Proof. destruct (xr t c d) as [A B]. pose proof (w00 c d t) as W1. pose proof (w00 c d (t+a)) as W2. unfold V,V'. lra. Qed.
Definition n t := sqrt (V Ax t^2+V Ay t^2+V Az t^2).
Lemma rV t : V Ax t^2+V Ay t^2+V Az t^2 = r12 t. Proof. unfold V,r12,sm. ring. Qed.
Lemma np t : 0<n t. Proof. unfold n. rewrite rV. apply sqrt_lt_R0,r12p. Qed.
Lemma n2 t : n t*n t = V Ax t^2+V Ay t^2+V Az t^2. Proof. unfold n. apply sqrt_sqrt. rewrite rV. apply Rlt_le,r12p. Qed.
Definition ee c t := V c t/n t.
Lemma Dee c t : is_derive (ee c) t 0.
Proof. unfold ee,n. pose proof (r12p t) as R. rewrite <- rV in R. pose proof (np t) as Np. pose proof (n2 t) as N2. unfold n in Np,N2.
 auto_derive. repeat split; try (eexists; apply DV); try exact R. apply Rgt_not_eq. replace (V Ax t*(V Ax t*1)+V Ay t*(V Ay t*1)+V Az t*(V Az t*1)) with (V Ax t^2+V Ay t^2+V Az t^2) by ring. exact Np.
 replace (V Ax t*(V Ax t*1)+V Ay t*(V Ay t*1)+V Az t*(V Az t*1)) with (V Ax t^2+V Ay t^2+V Az t^2) by ring. set (s := sqrt (V Ax t^2+V Ay t^2+V Az t^2)) in *.
 rewrite !(fun c => is_derive_unique (fun x => V c x) t _ (DV c t)).
 apply (Rmult_eq_reg_r (s*s*s)); [|apply Rgt_not_eq; repeat apply Rmult_lt_0_compat; auto]. rewrite Rmult_0_l.
 transitivity (V' c t*(s*s)-V c t*(V Ax t*V' Ax t+V Ay t*V' Ay t+V Az t*V' Az t)). field. lra. rewrite N2. pose proof (VV c Ax t). pose proof (VV c Ay t). pose proof (VV c Az t).
 transitivity (V Ax t*(V Ax t*V' c t-V c t*V' Ax t)+V Ay t*(V Ay t*V' c t-V c t*V' Ay t)+V Az t*(V Az t*V' c t-V c t*V' Az t)); [ring|]. rewrite H,H0,H1. ring. Qed.
Lemma ee0 c t : V c t = n t*ee c 0. Proof. rewrite (cst_der (ee c) (Dee c) 0 t). unfold ee. field. apply Rgt_not_eq,np. Qed.
Definition pe t := sm (fun c => p c t*ee c 0).
Lemma ppe : per T pe. Proof. intro t. unfold pe. apply sm_ext. intro c. now rewrite Pp. Qed.
Lemma Dpe1 t : is_derive pe t (sm (fun c => G1 c t*ee c 0)).
Proof. unfold pe,sm. apply (is_derive_ext (fun t => ee Ax 0*p Ax t+ee Ay 0*p Ay t+ee Az 0*p Az t)). intro s. change (ee Ax 0*p Ax s+ee Ay 0*p Ay s+ee Az 0*p Az s = p Ax s*ee Ax 0+p Ay s*ee Ay 0+p Az s*ee Az 0). ring. evar_last. apply der_lin3; apply Dp1. ring. Qed.
Lemma Dpe2 t : is_derive pe (t+a) (sm (fun c => G2 c t*ee c 0)).
Proof. unfold pe,sm. apply (is_derive_ext (fun t => ee Ax 0*p Ax t+ee Ay 0*p Ay t+ee Az 0*p Az t)). intro s. change (ee Ax 0*p Ax s+ee Ay 0*p Ay s+ee Az 0*p Az s = p Ax s*ee Ax 0+p Ay s*ee Ay 0+p Az s*ee Az 0). ring. evar_last. apply der_lin3; apply Dp2. ring. Qed.
Definition ze t := sm (fun c => (q c (t+b)-q c t)*ee c 0).
Lemma Ve t : sm (fun c => (q c (t+a)-q c t)*ee c 0) = n t.
Proof. apply (Rmult_eq_reg_l (n t)); [|apply Rgt_not_eq,np]. rewrite n2. transitivity (sm (fun c => V c t*(n t*ee c 0))); [unfold sm,V; ring|]. rewrite (sm_ext _ (fun c => V c t*V c t)) by (intro c; now rewrite <- ee0). unfold sm. ring. Qed.
Lemma ze_nz t : ze t<>0.
Proof. intro H. assert (A: sm (fun c => (q c (t+b)-q c t)*V c t) = 0). { rewrite (sm_ext _ (fun c => (q c (t+b)-q c t)*(n t*ee c 0))) by (intro c; now rewrite <- ee0). transitivity (n t*ze t); [unfold ze,sm; ring|]. rewrite H. ring. }
 assert (W: forall c d, (q c (t+b)-q c t)*V d t-(q d (t+b)-q d t)*V c t = 0). { intros c d. unfold V. pose proof (Z t c d) as z1. unfold z in z1. pose proof (Zb t c d) as z2. pose proof (z23 c d t) as z3. rewrite Z in z3. assert (z4: q c (t+a)*q d (t+b)-q d (t+a)*q c (t+b) = 0) by (rewrite Rmult_0_r in z3; apply Rmult_integral in z3; destruct z3; [lra|auto]). lra. }
 assert (I: r13 t*r12 t = (sm (fun c => (q c (t+b)-q c t)*V c t))^2+((q Ax (t+b)-q Ax t)*V Ay t-(q Ay (t+b)-q Ay t)*V Ax t)^2+((q Ay (t+b)-q Ay t)*V Az t-(q Az (t+b)-q Az t)*V Ay t)^2+((q Az (t+b)-q Az t)*V Ax t-(q Ax (t+b)-q Ax t)*V Az t)^2) by (unfold r13,r12,V,sm; ring).
 rewrite A,!W in I. pose proof (Rmult_lt_0_compat _ _ (r13p t) (r12p t)). lra. Qed.
Lemma c_ze : cont ze. Proof. unfold ze. apply (csm (fun c t => (q c (t+b)-q c t)*ee c 0)). intro c. apply cont_mult; [|apply cont_cst]. apply cont_minus. apply cont_shift,cq. apply cq. Qed.
Lemma col_faux : False.
Proof. destruct (Rlt_dec 0 (ze 0)) as [H|H].
 - apply (mono_per pe (fun t => sm (fun c => G1 c t*ee c 0)) ppe Dpe1). intro t. pose proof (signe ze c_ze ze_nz 0 t H) as K. replace (sm (fun c => G1 c t*ee c 0)) with (m2*s12 t*sm (fun c => (q c (t+a)-q c t)*ee c 0)+m3*s13 t*ze t) by (unfold G1,ze,sm; ring). rewrite Ve.
  apply Rplus_lt_0_compat; apply Rmult_lt_0_compat; auto; try (apply Rmult_lt_0_compat; auto; apply phi_pos; auto). apply np.
 - assert (K: forall t, ze t<0). { intro t. destruct (Rtotal_order (ze t) 0) as [L|[L|L]]; auto. elim (ze_nz t L). elim H. exact (signe ze c_ze ze_nz t 0 L). }
  apply (mono_per (fun t => -pe (t+a)) (fun t => -sm (fun c => G2 c t*ee c 0))). intro t. f_equal. replace (t+T+a) with (t+a+T) by ring. apply ppe. intro t. apply (is_derive_opp (V:=R_NormedModule) (fun t => pe (t+a))). apply der_shift,Dpe2.
  intro t. replace (-sm (fun c => G2 c t*ee c 0)) with (m1*s12 t*sm (fun c => (q c (t+a)-q c t)*ee c 0)+m3*s23 t*(sm (fun c => (q c (t+a)-q c t)*ee c 0)-ze t)) by (unfold G2,ze,sm; ring). rewrite Ve. pose proof (K t). pose proof (np t).
  apply Rplus_lt_0_compat; apply Rmult_lt_0_compat; try lra; apply Rmult_lt_0_compat; auto; apply phi_pos; auto. Qed.
End Col.
Theorem impossible : False.
Proof. destruct toujours as [Z|E]. exact (col_faux Z). exact (equi_faux E). Qed.
End Diff.
Theorem masses_egales : m1 = m2 /\ m2 = m3.
Proof. destruct (Req_EM_T m1 m2) as [A|A]; [destruct (Req_EM_T m2 m3) as [B|B]|]; auto; exfalso; apply impossible; tauto. Qed.
(* et les passages sont regulierement espaces *)
Theorem un_tiers c t : q c (t+b) = q c (t+2*a) /\ q c (t+3*a) = q c t.
Proof. destruct masses_egales as [A B]. assert (K: ka = -1) by (unfold ka; rewrite A,B; field; lra). pose proof (fun s => ra (q c) (cq c) (Pq c) (P0 c) s) as R. rewrite K in R.
 pose proof (R (t+a)) as R1. replace (t+a+a) with (t+2*a) in R1 by ring. replace (t+a-a) with t in R1 by ring. pose proof (R (t+2*a)) as R2. replace (t+2*a+a) with (t+3*a) in R2 by ring. replace (t+2*a-a) with (t+a) in R2 by ring.
 pose proof (P0 c t) as P. assert (P': q c t+q c (t+a)+q c (t+b) = 0). { rewrite A,B in P. apply (Rmult_eq_reg_l m3); [|lra]. rewrite Rmult_0_r,<- P. ring. } lra. Qed.
End S.
