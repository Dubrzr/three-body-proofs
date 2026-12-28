(* RESULT XXXIV, third statement: with springs instead of gravity, three bodies of masses 3, 4 and 5 can follow one another on a circle. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Follow Renverse. Require Suivre. Open Scope R_scope.
Definition om := sqrt 12.
Lemma om2 : om*om = 12. Proof. apply sqrt_sqrt. lra. Qed.
Lemma omp : 0<om. Proof. apply sqrt_lt_R0. lra. Qed.
Definition co t := cos (om*t). Definition si t := sin (om*t).
Lemma cs t : co t^2+si t^2 = 1. Proof. pose proof (sin2_cos2 (om*t)) as H. unfold Rsqr in H. unfold co,si. lra. Qed.
Definition px (i:nat) t := match i with 1%nat => co t | 2%nat => -si t | _ => (-3*co t+4*si t)/5 end.
Definition py (i:nat) t := match i with 1%nat => si t | 2%nat => co t | _ => (-3*si t-4*co t)/5 end.
Definition ring_ : motion := {| pos := fun i c t => match c with Ax => px i t | Ay => py i t | Az => 0 end; vel := fun i c t => match c with Ax => -om*py i t | Ay => om*px i t | Az => 0 end |}.
Definition road_ (c:axis) t := match c with Ax => co t | Ay => si t | Az => 0 end.
Definition th := -acos (-(3/5)).
Definition ahead_ (i:nat) := match i with 1%nat => 0 | 2%nat => PI/2/om | _ => th/om end.
Lemma cth : cos th = -(3/5). Proof. unfold th. rewrite cos_neg. apply cos_acos. lra. Qed.
Lemma sth : sin th = -(4/5). Proof. unfold th. rewrite sin_neg,sin_acos by lra. f_equal. replace (1-(-(3/5))²) with ((4/5)^2) by (unfold Rsqr; field). apply sqrt_pow2. lra. Qed.
Lemma dco t : is_derive co t (-om*si t). Proof. unfold co,si. auto_derive; auto. ring. Qed.
Lemma dsi t : is_derive si t (om*co t). Proof. unfold co,si. auto_derive; auto. ring. Qed.
Lemma d3x t : is_derive (fun t => (-3*co t+4*si t)/5) t (-om*((-3*si t-4*co t)/5)).
Proof. unfold co,si. auto_derive; auto. field. Qed.
Lemma d3y t : is_derive (fun t => (-3*si t-4*co t)/5) t (om*((-3*co t+4*si t)/5)).
Proof. unfold co,si. auto_derive; auto. field. Qed.
Lemma d2x t : is_derive (fun t => -si t) t (-om*co t). Proof. unfold co,si. auto_derive; auto. ring. Qed.
Lemma dpx i t : is_derive (px i) t (-om*py i t).
Proof. destruct i as [|[|[|i]]]; [apply d3x|apply dco|apply d2x|apply d3x]. Qed.
Lemma dpy i t : is_derive (py i) t (om*px i t).
Proof. destruct i as [|[|[|i]]]; [apply d3y|apply dsi| |apply d3y]. evar_last. apply dco. unfold px. ring. Qed.
Lemma attr : attracted (fun _ => 1) (fun i => match i with 1%nat => 3 | 2%nat => 4 | _ => 5 end) ring_.
Proof. intros i c t B. split. destruct c; simpl. apply dpx. apply dpy. apply (is_derive_const (V:=R_NormedModule)).
 destruct c; simpl.
 - evar_last. apply is_derive_scal. apply dpy. pose proof om2 as O. replace (-om*(om*px i t)) with (-(om*om)*px i t) by ring. rewrite O. unfold pull. simpl. destruct B as [->|[->| ->]]; simpl; field.
 - evar_last. apply is_derive_scal. apply dpx. pose proof om2 as O. replace (om*(-om*py i t)) with (-(om*om)*py i t) by ring. rewrite O. unfold pull. simpl. destruct B as [->|[->| ->]]; simpl; field.
 - evar_last. apply (is_derive_const (V:=R_NormedModule)). change (0 = pull (fun _ => 1) (fun i => match i with 1%nat => 3 | 2%nat => 4 | _ => 5 end) ring_ i (next i) Az t+pull (fun _ => 1) (fun i => match i with 1%nat => 3 | 2%nat => 4 | _ => 5 end) ring_ i (next (next i)) Az t). unfold pull. simpl. ring. Qed.
Theorem springs : springs_are_different.
Proof. exists ring_,road_,(2*PI/om),ahead_. cbv zeta. pose proof omp as O. split; [exact attr|]. split.
 - intros i t B. unfold apart,distance,place. apply sqrt_lt_R0. pose proof (cs t) as C. destruct B as [->|[->| ->]]; simpl.
  + match goal with |- 0 < ?x => replace x with (2*(co t^2+si t^2)) by ring end. lra.
  + match goal with |- 0 < ?x => replace x with (18/5*(co t^2+si t^2)) by field end. lra.
  + match goal with |- 0 < ?x => replace x with (16/5*(co t^2+si t^2)) by field end. lra.
 - split; [apply Rdiv_lt_0_compat; [pose proof PI_RGT_0; lra|auto]|]. split.
  + intros c t. destruct c; simpl; auto; unfold co,si; replace (om*(t+2*PI/om)) with (om*t+2*PI) by (field; lra); [rewrite cos_plus|rewrite sin_plus]; rewrite cos_2PI,sin_2PI; ring.
  + intros i c t B. destruct B as [->|[->| ->]]; destruct c; simpl; auto; unfold co,si.
    * f_equal. ring.
    * f_equal. ring.
    * replace (om*(t+PI/2/om)) with (om*t+PI/2) by (field; lra). rewrite cos_plus,cos_PI2,sin_PI2. ring.
    * replace (om*(t+PI/2/om)) with (om*t+PI/2) by (field; lra). rewrite sin_plus,cos_PI2,sin_PI2. ring.
    * replace (om*(t+th/om)) with (om*t+th) by (field; lra). rewrite cos_plus,cth,sth. field.
    * replace (om*(t+th/om)) with (om*t+th) by (field; lra). rewrite sin_plus,cth,sth. field. Qed.
