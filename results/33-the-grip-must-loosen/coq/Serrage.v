(* Les outils du trio : les derivees utiles, et ce que l'on sait au premier passage, quelles que soient les masses.
   r : distance d'une jumelle a l'axe ; z : hauteur du visiteur ; u = 1/r ; k : inverse de la distance du visiteur a une jumelle ; x = z/r ; q = r k ; L = r z' - z r'. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Premier. Open Scope R_scope.
Record sys (m:R)(r p z w u k:R->R) := Sys {
 dr : forall t, is_derive r t (p t); dp : forall t, is_derive p t (u t^3-u t^2-4*m*r t*k t^3);
 dz : forall t, is_derive z t (w t); dw : forall t, is_derive w t (-4*(2+m)*z t*k t^3);
 du : forall t, is_derive u t (-p t*u t^2); dk : forall t, is_derive k t (-k t^3*(r t*p t+z t*w t));
 st : forall t, r t*u t = 1 /\ 0<r t /\ 0<k t /\ k t^2*(r t^2+z t^2) = 1 }.
Lemma pi_ : PI<3.1416.
Proof. pose proof (PI_2_3_7_ineq 4) as H. unfold tg_alt,PI_2_3_7_tg,Ratan_seq in H. cbn [sum_f_R0 Nat.mul Nat.add] in H. simpl pow in H. simpl INR in H. lra. Qed.
Section Der.
Variables (m:R)(r p z w u k:R->R). Hypothesis H : sys m r p z w u k.
Definition X t := z t*u t. Definition q t := r t*k t. Definition L t := La r p z w t.
Lemma ru t : r t*u t = 1. Proof. apply (st _ _ _ _ _ _ _ H t). Qed.
Lemma r0 t : 0<r t. Proof. apply (st _ _ _ _ _ _ _ H t). Qed.
Lemma k0 t : 0<k t. Proof. apply (st _ _ _ _ _ _ _ H t). Qed.
Lemma u0 t : 0<u t. Proof. exact (Premier.u0 r z u k (st _ _ _ _ _ _ _ H) t). Qed.
Lemma q0 t : 0<q t. Proof. apply Rmult_lt_0_compat. apply r0. apply k0. Qed.
Lemma qx t : q t^2*(1+X t^2) = 1.
Proof. pose proof (ru t) as E. destruct (st _ _ _ _ _ _ _ H t) as [_ [_ [_ E2]]]. unfold q,X. replace ((r t*k t)^2*(1+(z t*u t)^2)) with (k t^2*(r t^2+z t^2*((r t*u t)*(r t*u t)))) by ring. rewrite E. replace (z t^2*(1*1)) with (z t^2) by ring. exact E2. Qed.
Lemma q1 t : q t<=1.
Proof. pose proof (qx t) as E. pose proof (q0 t) as Q. pose proof (pow2_ge_0 (X t)). apply Rnot_lt_le. intro N. assert (1*1<q t*q t) by (apply Rmult_le_0_lt_compat; lra). assert (0<=q t^2*X t^2) by (apply Rmult_le_pos; auto; apply pow2_ge_0). replace (q t^2*(1+X t^2)) with (q t*q t+q t^2*X t^2) in E by ring. lra. Qed.
Lemma zX t : z t = X t*r t. Proof. unfold X. replace (z t*u t*r t) with (z t*(r t*u t)) by ring. rewrite ru. ring. Qed.
Lemma kq t : k t = q t*u t. Proof. unfold q. replace (r t*k t*u t) with (k t*(r t*u t)) by ring. rewrite ru. ring. Qed.
Lemma zk3 t : z t*k t^3 = X t*q t^3*u t^2.
Proof. rewrite kq at 1. rewrite (zX t) at 1. replace (X t*r t*(q t*u t)^3) with (X t*q t^3*u t^2*(r t*u t)) by ring. rewrite ru. ring. Qed.
Lemma dX t : is_derive X t (u t^2*L t). Proof. exact (Premier.dx r p z w u k (dz _ _ _ _ _ _ _ H) (du _ _ _ _ _ _ _ H) (st _ _ _ _ _ _ _ H) t). Qed.
Lemma dq t : is_derive q t (-(q t^3*X t*L t*u t^2)).
Proof. destruct (st _ _ _ _ _ _ _ H t) as [_ [_ [_ E]]]. evar_last. exact (derk r p z w k t (dr _ _ _ _ _ _ _ H t) (dz _ _ _ _ _ _ _ H t) (dk _ _ _ _ _ _ _ H t) E). fold (La r p z w t). fold (L t). replace (-k t^3*z t*L t) with (-(z t*k t^3)*L t) by ring. rewrite zk3. ring. Qed.
Lemma dL t : is_derive L t (-(X t*u t*(u t-1+8*q t^3))).
Proof. evar_last. exact (derL r p z w u k (fun _ => m) t (dr _ _ _ _ _ _ _ H t) (dp _ _ _ _ _ _ _ H t) (dz _ _ _ _ _ _ _ H t) (dw _ _ _ _ _ _ _ H t)).
 replace (-z t*(8*r t*k t^3+u t^2*(u t-1))) with (-(8*r t*(z t*k t^3)+z t*u t^2*(u t-1))) by ring. rewrite zk3. replace (8*r t*(X t*q t^3*u t^2)) with (8*X t*q t^3*u t*(r t*u t)) by ring. rewrite ru. unfold X. ring. Qed.
Lemma dw' t : is_derive w t (-((8+4*m)*(X t*q t^3*u t^2))).
Proof. evar_last. apply (dw _ _ _ _ _ _ _ H t). rewrite <- zk3. ring. Qed.
Lemma wL t : u t*L t = w t-X t*p t.
Proof. unfold L,La,X. replace (u t*(r t*w t-z t*p t)) with (w t*(r t*u t)-z t*u t*p t) by ring. rewrite ru. ring. Qed.
(* L^2 + (1-j) x^2 + 16 j (1-q) *)
Definition V j t := L t^2+(1-j)*X t^2+16*j*(1-q t).
Lemma dV j t : is_derive (V j) t (2*X t*L t*u t*((1-j*u t)*(1-8*q t^3))).
Proof. pose proof (dX t) as D1. pose proof (dq t) as D2. pose proof (dL t) as D3. unfold V. dv. ring. Qed.
(* S = 1 + x^2 + L^2 *)
Definition S t := 1+X t^2+L t^2.
Lemma dS t : is_derive S t (2*X t*L t*u t*(1-8*q t^3)).
Proof. pose proof (dX t) as D1. pose proof (dL t) as D3. unfold S. dv. ring. Qed.
Lemma S1 t : 1<=S t. Proof. unfold S. pose proof (pow2_ge_0 (X t)). pose proof (pow2_ge_0 (L t)). lra. Qed.
(* L w - (16+4m) q *)
Definition Q t := L t*w t-(16+4*m)*q t.
Lemma dQ t : is_derive Q t (-(X t*u t*(u t-1)*w t)-8*(q t^3*X t^2*u t*p t)).
Proof. pose proof (dq t) as D1. pose proof (dL t) as D2. pose proof (dw' t) as D3. unfold Q. dv. pose proof (wL t) as E. replace (w t) with (u t*L t+X t*p t) by lra. ring. Qed.
(* la grandeur qui decide : y/(8+4m) - L q/S *)
Definition Psi t := w t/(8+4*m)-L t*q t/S t.
Hypothesis m0 : 0<m.
Lemma dPsi t : is_derive Psi t (X t*u t*q t*(8*q t^3-1)*(S t-2*L t^2)/S t^2).
Proof. pose proof (dq t) as D1. pose proof (dL t) as D2. pose proof (dw' t) as D3. pose proof (dS t) as D4. pose proof (S1 t) as s1. unfold Psi. dv. lra.
 pose proof (qx t) as E. assert (E2: q t^2*S t*S t = S t+q t^2*L t^2*S t). { unfold S at 1. replace (q t^2*(1+X t^2+L t^2)*S t) with ((q t^2*(1+X t^2))*S t+q t^2*L t^2*S t) by ring. rewrite E. ring. }
 set (s := S t) in *. set (x := X t) in *. set (l := L t) in *. set (Q := q t) in *. set (v := u t) in *.
 transitivity ((x*v*Q*(8*Q^3-1)*(s-2*l^2)-x*v^2*Q*(Q^2*s*s-(s+Q^2*l^2*s)))/s^2). field. lra. rewrite E2. field. lra. Qed.
End Der.
