(* RESULT XXXIV, fourth statement: three equal masses follow one another on a circle (Lagrange's equilateral triangle). *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Follow. Open Scope R_scope.
Definition s3 := sqrt 3.
Lemma s3p : 0<s3. Proof. apply sqrt_lt_R0. lra. Qed.
Lemma s32 : s3*s3 = 3. Proof. apply sqrt_sqrt. lra. Qed.
Section C.
Variable mass:R. Hypothesis Hm : 0<mass.
Definition om := sqrt (mass/s3).
Lemma omp : 0<om. Proof. apply sqrt_lt_R0. apply Rdiv_lt_0_compat; auto. apply s3p. Qed.
Lemma om2 : om*om = mass/s3. Proof. apply sqrt_sqrt. apply Rlt_le,Rdiv_lt_0_compat; auto. apply s3p. Qed.
Definition co t := cos (om*t). Definition si t := sin (om*t).
Lemma cs t : co t^2+si t^2 = 1. Proof. pose proof (sin2_cos2 (om*t)) as H. unfold Rsqr in H. unfold co,si. lra. Qed.
Definition px (i:nat) t := match i with 1%nat => co t | 2%nat => -(1/2)*co t-s3/2*si t | _ => -(1/2)*co t+s3/2*si t end.
Definition py (i:nat) t := match i with 1%nat => si t | 2%nat => -(1/2)*si t+s3/2*co t | _ => -(1/2)*si t-s3/2*co t end.
Definition ring_ : motion := {| pos := fun i c t => match c with Ax => px i t | Ay => py i t | Az => 0 end; vel := fun i c t => match c with Ax => -om*py i t | Ay => om*px i t | Az => 0 end |}.
Definition road_ (c:axis) t := match c with Ax => co t | Ay => si t | Az => 0 end.
Definition ahead_ (i:nat) := match i with 1%nat => 0 | 2%nat => 2*(PI/3)/om | _ => -(2*(PI/3))/om end.
Lemma dpx i t : is_derive (px i) t (-om*py i t).
Proof. destruct i as [|[|[|i]]]; unfold px,py,co,si; auto_derive; auto; field. Qed.
Lemma dpy i t : is_derive (py i) t (om*px i t).
Proof. destruct i as [|[|[|i]]]; unfold px,py,co,si; auto_derive; auto; field. Qed.
Lemma ap i t : body i -> apart ring_ i (next i) t = s3 /\ apart ring_ i (next (next i)) t = s3.
Proof. intro B. pose proof (cs t) as C. pose proof s32 as S. unfold apart,distance,place.
 split; (transitivity (sqrt 3); [f_equal|reflexivity]); destruct B as [->|[->| ->]]; simpl; (match goal with |- ?x = 3 => first [replace x with ((9/4+s3*s3/4)*(co t^2+si t^2)) by field | replace x with (s3*s3*(co t^2+si t^2)) by field] end); rewrite C,S; lra. Qed.
Lemma attr : attracted newton (fun _ => mass) ring_.
Proof. intros i c t B. split. destruct c; simpl. apply dpx. apply dpy. apply (is_derive_const (V:=R_NormedModule)).
 pose proof (ap i t B) as [A1 A2]. pose proof s3p as P. assert (N: newton s3 = 1/(3*s3)) by (unfold newton; f_equal; replace (s3^3) with (s3*s3*s3) by ring; now rewrite s32).
 assert (K: forall c, pull newton (fun _ => mass) ring_ i (next i) c t+pull newton (fun _ => mass) ring_ i (next (next i)) c t = -(om*om)*pos ring_ i c t).
 { intro e. unfold pull. rewrite A1,A2,N,om2. transitivity (mass/(3*s3)*(pos ring_ (next i) e t+pos ring_ (next (next i)) e t-2*pos ring_ i e t)). field; lra. replace (pos ring_ (next i) e t+pos ring_ (next (next i)) e t-2*pos ring_ i e t) with (-3*pos ring_ i e t). field; lra. destruct B as [->|[->| ->]]; destruct e; simpl; field. }
 rewrite K. destruct c; simpl.
 - evar_last. apply is_derive_scal. apply dpy. ring.
 - evar_last. apply is_derive_scal. apply dpx. ring.
 - evar_last. apply (is_derive_const (V:=R_NormedModule)). change (0 = -(om*om)*0). ring. Qed.
Theorem circle : exists (q:motion) (road:axis->R->R) (T:R) (ahead:nat->R), attracted newton (fun _ => mass) q /\ no_collision q /\ same_road q road T ahead.
Proof. exists ring_,road_,(2*PI/om),ahead_. pose proof omp as O. split; [exact attr|]. split.
 - intros i t B. rewrite (proj1 (ap i t B)). apply s3p.
 - split; [apply Rdiv_lt_0_compat; [pose proof PI_RGT_0; lra|auto]|]. split.
  + intros c t. destruct c; simpl; auto; unfold co,si; replace (om*(t+2*PI/om)) with (om*t+2*PI) by (field; lra); [rewrite cos_plus|rewrite sin_plus]; rewrite cos_2PI,sin_2PI; ring.
  + assert (E3: sin (2*(PI/3)) = s3/2) by apply sin_2PI3. assert (E4: cos (2*(PI/3)) = -(1/2)) by (rewrite cos_2PI3; field).
   intros i c t B. destruct B as [->|[->| ->]]; destruct c; simpl; auto; unfold co,si.
   * f_equal. ring.
   * f_equal. ring.
   * replace (om*(t+2*(PI/3)/om)) with (om*t+2*(PI/3)) by (field; lra). rewrite cos_plus,E3,E4. ring.
   * replace (om*(t+2*(PI/3)/om)) with (om*t+2*(PI/3)) by (field; lra). rewrite sin_plus,E3,E4. ring.
   * replace (om*(t+-(2*(PI/3))/om)) with (om*t+-(2*(PI/3))) by (field; lra). rewrite cos_plus,cos_neg,sin_neg,E3,E4. ring.
   * replace (om*(t+-(2*(PI/3))/om)) with (om*t+-(2*(PI/3))) by (field; lra). rewrite sin_plus,cos_neg,sin_neg,E3,E4. ring. Qed.
End C.
Theorem equals_do : equals_do_follow. Proof. exact circle. Qed.
