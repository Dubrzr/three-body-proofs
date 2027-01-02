(* Sitnikov's problem, in the eccentric anomaly u of the two suns. Distance of each sun to the centre: rho(u)/2, with rho(u) = 1-e cos u; dt = rho(u) du.
   The star is at the height z, with the speed w = dz/dt. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Lips Area Room.
Open Scope R_scope.

Lemma dinv (q : R -> R) s q' : is_derive q s q' -> 0 < q s -> is_derive (fun s => / sqrt (q s)) s (-(q'/2)*(/ sqrt (q s))^3).
Proof.
intros D P. assert (S := sqrt_lt_R0 _ P). replace (-(q'/2)*(/ sqrt (q s))^3) with (q'*(-/(2*sqrt (q s))*(/ sqrt (q s))^2)) by (field; lra).
apply (is_derive_comp (fun x => / sqrt x) q s (-/(2*sqrt (q s))*(/ sqrt (q s))^2) q'); [|exact D]. auto_derive; [split; [exact P|split; [lra|exact I]]|field; lra].
Qed.
Lemma cube_le a b : 0 <= a -> a <= b -> a^3 <= b^3. Proof. intros. apply pow_incr. lra. Qed.
Lemma cube_lt a b : 0 <= a -> a < b -> a^3 < b^3.
Proof. intros A B. assert (0 < (b-a)*(b^2+a*b+a^2)). { apply Rmult_lt_0_compat; [lra|]. assert (0 < b*b) by nra. assert (0 <= a*b) by nra. assert (0 <= a*a) by nra. lra. } replace (b^3) with (a^3+(b-a)*(b^2+a*b+a^2)) by ring. lra. Qed.

Section Sit.
Variable e : R.
Hypothesis He : 0 < e < 1.
Definition rho u := 1-e*cos u.
Definition Q u z := z^2+(rho u/2)^2.
Definition K u z := / sqrt (Q u z).
Definition fz u z := rho u*z*K u z^3.
Notation mot := (motion rho fz).

Lemma rho_b u : 1-e <= rho u <= 1+e. Proof. unfold rho. assert (B := COS_bound u). nra. Qed.
Lemma rho_p u : 0 < rho u. Proof. assert (B := rho_b u). lra. Qed.
Lemma Qp u z : 0 < Q u z. Proof. unfold Q. assert (R := rho_p u). assert (0 <= z^2) by apply pow2_ge_0. assert (0 < (rho u/2)^2) by (apply pow_lt; lra). lra. Qed.
Lemma Kp u z : 0 < K u z. Proof. apply Rinv_0_lt_compat, sqrt_lt_R0, Qp. Qed.
Lemma KQ u z : K u z^2*Q u z = 1.
Proof. unfold K. assert (S := sqrt_lt_R0 _ (Qp u z)). assert (T := sqrt_sqrt _ (Rlt_le _ _ (Qp u z))). replace (Q u z) with (sqrt (Q u z)*sqrt (Q u z)) at 2 by exact T. field. lra. Qed.
Lemma K_ge u z k : 0 < k -> k^2*Q u z <= 1 -> k <= K u z.
Proof. intros P H. apply Rnot_lt_le. intro N. assert (A := KQ u z). assert (B := Qp u z). assert (C := Kp u z). assert (K u z^2 < k^2) by nra. nra. Qed.
Lemma K_le u z k : 0 < k -> 1 <= k^2*Q u z -> K u z <= k.
Proof. intros P H. apply Rnot_lt_le. intro N. assert (A := KQ u z). assert (B := Qp u z). assert (k^2 < K u z^2) by nra. nra. Qed.
Lemma Kz u z : Rabs z*K u z <= 1.
Proof. apply Rnot_lt_le. intro N. assert (A := KQ u z). unfold Q in A. rewrite <- (pow2_abs z) in A. assert (B := Kp u z). assert (0 < (rho u/2)^2) by (apply pow_lt; assert (R := rho_p u); lra). set (x := Rabs z) in *. assert (1 < (x*K u z)^2) by nra. assert (0 < K u z^2*(rho u/2)^2) by (apply Rmult_lt_0_compat; [apply pow_lt|]; lra). nra. Qed.
Lemma Kr u z : rho u*K u z <= 2.
Proof. apply Rnot_lt_le. intro N. assert (A := KQ u z). unfold Q in A. assert (B := Kp u z). assert (R := rho_p u). assert (0 <= z^2) by apply pow2_ge_0. assert (4 < (rho u*K u z)^2) by nra. assert (0 <= K u z^2*z^2) by (apply Rmult_le_pos; [apply pow2_ge_0|lra]). nra. Qed.
Definition m := 2/(1-e).
Lemma mp : 2 < m. Proof. unfold m. apply Rlt_div_r; lra. Qed.
Lemma Km u z : K u z <= m.
Proof. apply K_le; [assert (T := mp); lra|]. unfold Q. assert (B := rho_b u). assert (0 <= z^2) by apply pow2_ge_0. assert (m*(1-e) = 2) by (unfold m; field; lra). assert (T := mp). assert (1 <= m*(rho u/2)) by nra. assert (1 <= (m*(rho u/2))^2) by nra. assert (0 <= m^2*z^2) by (apply Rmult_le_pos; [apply pow2_ge_0|lra]). nra. Qed.
Definition MM := 8*m^2.
Lemma MM1 : 32 <= MM. Proof. unfold MM. assert (T := mp). nra. Qed.
Lemma MM1' : 1 <= MM. Proof. assert (T := MM1). lra. Qed.
Lemma rhb u : Rabs (rho u) <= MM. Proof. assert (T := MM1). assert (B := rho_b u). apply Rabs_le. lra. Qed.
Lemma drho u : is_derive rho u (e*sin u). Proof. unfold rho. auto_derive; auto. ring. Qed.
Lemma mvt_abs (g dg : R -> R) a b B : (forall x, is_derive g x (dg x)) -> (forall x, Rabs (dg x) <= B) -> Rabs (g b-g a) <= B*Rabs (b-a).
Proof.
intros D P. destruct (Rle_dec a b) as [L|L]. { rewrite (Rabs_pos_eq (b-a)) by lra. apply (mvt_bound g dg); auto. }
rewrite (Rabs_minus_sym (g b)), (Rabs_minus_sym b), (Rabs_pos_eq (a-b)) by lra. apply (mvt_bound g dg); auto. lra.
Qed.
Lemma rhl u u' : Rabs (rho u-rho u') <= MM*Rabs (u-u').
Proof. apply (mvt_abs rho (fun u => e*sin u)); [apply drho|]. intro x. assert (S := SIN_bound x). assert (T := MM1). apply Rabs_le. nra. Qed.
Lemma fzb u z : Rabs (fz u z) <= MM.
Proof.
unfold fz. replace (rho u*z*K u z^3) with ((rho u*K u z)*(z*K u z)*K u z) by ring. assert (P := Kp u z). rewrite !Rabs_mult, (Rabs_pos_eq (K u z)), (Rabs_pos_eq (rho u)) by (assert (T := rho_p u); lra).
assert (A := Kr u z). assert (B := Kz u z). assert (C := Km u z). assert (T := mp). assert (R := rho_p u). assert (Zp := Rabs_pos z).
assert (A0 : 0 <= rho u*K u z) by nra. assert (B0 : 0 <= Rabs z*K u z) by nra. apply Rle_trans with (2*1*m); [|unfold MM; nra]. apply Rmult_le_compat; [nra|lra| |exact C]. apply Rmult_le_compat; assumption.
Qed.
Lemma dKz u z : is_derive (fun z => K u z) z (-z*K u z^3).
Proof. replace (-z*K u z^3) with (-(2*z/2)*K u z^3) by field. apply (dinv (fun z => Q u z) z (2*z)); [|apply Qp]. unfold Q. auto_derive; auto. ring. Qed.
Lemma dKu u z : is_derive (fun u => K u z) u (-(rho u*(e*sin u)/4)*K u z^3).
Proof. replace (-(rho u*(e*sin u)/4)*K u z^3) with (-(rho u*(e*sin u)/2/2)*K u z^3) by field. apply (dinv (fun u => Q u z) u (rho u*(e*sin u)/2)); [|apply Qp]. unfold Q, rho. auto_derive; auto. field. Qed.
Lemma cub (k : R -> R) s k' : is_derive k s k' -> is_derive (fun s => k s^3) s (3*k s^2*k').
Proof. intro H. replace (3*k s^2*k') with (INR 3*k'*k s^pred 3) by (simpl; ring). now apply (is_derive_pow k 3). Qed.
Lemma fzl u u' z z' : Rabs (fz u z-fz u' z') <= MM*(Rabs (u-u')+Rabs (z-z')).
Proof.
replace (fz u z-fz u' z') with ((fz u z-fz u' z)+(fz u' z-fz u' z')) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rmult_plus_distr_l. apply Rplus_le_compat.
- apply (mvt_abs (fun u => fz u z) (fun u => e*sin u*z*K u z^3+rho u*z*(3*K u z^2*(-(rho u*(e*sin u)/4)*K u z^3)))).
  + intro x. unfold fz. apply (is_derive_mult (fun u => rho u*z) (fun u => K u z^3)); [|apply (cub (fun u => K u z)), dKu|intros; apply Rmult_comm].
    unfold rho. auto_derive; [exact I|ring].
  + intro x. set (k := K x z). set (r := rho x). set (s := e*sin x). assert (P := Kp x z). fold k in P. assert (A := Kr x z). assert (B := Kz x z). assert (C := Km x z). fold k r in A, B, C. assert (R := rho_p x). fold r in R.
    assert (S : Rabs s <= 1). { unfold s. assert (T := SIN_bound x). apply Rabs_le. nra. }
    replace (s*z*k^3+r*z*(3*k^2*(-(r*s/4)*k^3))) with ((s*(z*k)-3/4*((r*k)*(r*k))*(s*(z*k)))*(k*k)) by field. rewrite Rabs_mult, (Rabs_pos_eq (k*k)) by nra.
    assert (Zp := Rabs_pos z). assert (T := mp). assert (E1 : Rabs (s*(z*k)) <= 1). { rewrite Rabs_mult, (Rabs_mult z k), (Rabs_pos_eq k) by lra. replace 1 with (1*1) by ring. apply Rmult_le_compat; try apply Rabs_pos; [apply Rmult_le_pos; lra|exact S|exact B]. }
    set (y := s*(z*k)) in *. set (v := r*k) in *. assert (v0 : 0 <= v) by (unfold v; nra). assert (V : 0 <= v*v <= 4) by nra. assert (E2 : Rabs (y-3/4*(v*v)*y) <= 2). { replace (y-3/4*(v*v)*y) with ((1-3/4*(v*v))*y) by ring. rewrite Rabs_mult. replace 2 with (2*1) by ring. apply Rmult_le_compat; try apply Rabs_pos; [apply Rabs_le; lra|exact E1]. }
    apply Rle_trans with (2*(m*m)); [|unfold MM; nra]. apply Rmult_le_compat; [apply Rabs_pos|nra|exact E2|]. apply Rmult_le_compat; lra.
- apply (mvt_abs (fun z => fz u' z) (fun z => rho u'*K u' z^3+rho u'*z*(3*K u' z^2*(-z*K u' z^3)))).
  + intro x. unfold fz. apply (is_derive_mult (fun z => rho u'*z) (fun z => K u' z^3)); [|apply (cub (fun z => K u' z)), dKz|intros; apply Rmult_comm]. auto_derive; auto. ring.
  + intro x. set (k := K u' x). set (r := rho u'). assert (P := Kp u' x). fold k in P. assert (A := Kr u' x). assert (B := Kz u' x). assert (C := Km u' x). fold k r in A, B, C. assert (R := rho_p u'). fold r in R.
    replace (r*k^3+r*x*(3*k^2*(-x*k^3))) with ((r*k)*(1-3*((x*k)*(x*k)))*(k*k)) by ring. rewrite Rabs_mult, (Rabs_pos_eq (k*k)) by nra.
    assert (Zp := Rabs_pos x). assert (T := mp). assert (V : 0 <= (x*k)*(x*k) <= 1). { assert (Y : (x*k)*(x*k) = (Rabs x*k)*(Rabs x*k)) by (assert (U := pow2_abs x); nra). rewrite Y. assert (0 <= Rabs x*k) by nra. nra. }
    assert (v0 : 0 <= r*k) by nra. apply Rle_trans with (2*4*(m*m)); [|unfold MM; nra]. apply Rmult_le_compat; [apply Rabs_pos|nra| |apply Rmult_le_compat; lra]. rewrite Rabs_mult, (Rabs_pos_eq (r*k)) by lra. apply Rmult_le_compat; [lra|apply Rabs_pos|exact A|apply Rabs_le; lra].
Qed.

(* ---- what we use from the general theory ---- *)
Lemma start u0 z0 w0 : exists z w, mot z w /\ z u0 = z0 /\ w u0 = w0.
Proof. exact (exist rho fz MM MM1' rhb rhl fzb fzl u0 z0 w0). Qed.
Lemma near z w z' w' u0 u d : mot z w -> mot z' w' -> Rabs (z u0-z' u0) <= d -> Rabs (w u0-w' u0) <= d -> Rabs (z u-z' u) <= 2*d*exp (MM*Rabs (u-u0)) /\ Rabs (w u-w' u) <= 2*d*exp (MM*Rabs (u-u0)).
Proof. exact (close rho fz MM MM1' rhb fzl z w z' w' u0 u d). Qed.
Lemma same z w z' w' u0 : mot z w -> mot z' w' -> z u0 = z' u0 -> w u0 = w' u0 -> forall u, z u = z' u /\ w u = w' u.
Proof. exact (unique rho fz MM MM1' rhb fzl z w z' w' u0). Qed.
Lemma area_kept u0 u1 z0 w0 a s : u0 <= u1 -> 0 < a -> s < 4*a*a -> cont (fun z w => exists Z W, mot Z W /\ Z u1 = z /\ W u1 = w /\ Rabs (Z u0-z0) < a /\ Rabs (W u0-w0) < a) s.
Proof. exact (room rho fz MM MM1' rhb rhl fzb fzl u0 u1 z0 w0 a s). Qed.

(* ---- symmetries ---- *)
Lemma K_neg u z : K u (-z) = K u z. Proof. unfold K, Q. do 3 f_equal. ring. Qed.
Lemma fz_neg u z : fz u (-z) = - fz u z. Proof. unfold fz. rewrite K_neg. ring. Qed.
Lemma neg z w : mot z w -> mot (fun u => - z u) (fun u => - w u).
Proof. intros H u. destruct (H u) as [A B]. split. replace (rho u*- w u) with (-(rho u*w u)) by ring. now apply (is_derive_opp z u). rewrite fz_neg. now apply (is_derive_opp w u). Qed.
Lemma rho_even u : rho (-u) = rho u. Proof. unfold rho. now rewrite cos_neg. Qed.
Lemma fz_even u z : fz (-u) z = fz u z. Proof. unfold fz, K, Q. now rewrite rho_even. Qed.
Lemma der_neg (G : R -> R) s l : is_derive G (-s) l -> is_derive (fun s => G (-s)) s (-l).
Proof. intro H. assert (T := der_rev G s l 0). replace (0-s) with (-s) in T by ring. apply (is_derive_ext (fun s => G (0-s))); [intro t; f_equal; ring|]. now apply T. Qed.
Lemma rev z w : mot z w -> mot (fun u => - z (-u)) (fun u => w (-u)).
Proof.
intros H u. destruct (H (-u)) as [A B]. split.
- replace (rho u*w (-u)) with (-(-(rho (-u)*w (-u)))) by (rewrite rho_even; ring). apply (is_derive_opp (fun u => z (-u)) u). now apply der_neg.
- rewrite fz_neg, <- fz_even. now apply der_neg.
Qed.
Lemma cosk u k : cos (u+2*PI*IZR k) = cos u.
Proof.
destruct k as [|p|p]; [f_equal; simpl; ring| |].
- replace (2*PI*IZR (Z.pos p)) with (2*INR (Pos.to_nat p)*PI) by (rewrite <- (positive_nat_Z p), <- INR_IZR_INZ; ring). apply cos_period.
- rewrite <- (cos_period (u+2*PI*IZR (Z.neg p)) (Pos.to_nat p)). f_equal. change (Z.neg p) with (- Z.pos p)%Z. rewrite opp_IZR, <- (positive_nat_Z p), <- INR_IZR_INZ. ring.
Qed.
Lemma rho_per u k : rho (u+2*PI*IZR k) = rho u. Proof. unfold rho. now rewrite cosk. Qed.
Lemma shift z w k : mot z w -> mot (fun u => z (u+2*PI*IZR k)) (fun u => w (u+2*PI*IZR k)).
Proof.
intros H u. set (c := 2*PI*IZR k). assert (T : forall (G : R -> R) l, is_derive G (u+c) l -> is_derive (fun u => G (u+c)) u l).
{ intros G l D. replace l with (1*l) by ring. apply (is_derive_comp G (fun u => u+c) u l 1); [exact D|]. auto_derive; auto. }
destruct (H (u+c)) as [A B]. assert (R : rho (u+c) = rho u) by apply rho_per. split; apply T. now rewrite <- R. replace (fz u (z (u+c))) with (fz (u+c) (z (u+c))) by (unfold fz, K, Q; now rewrite R). exact B.
Qed.
Lemma zero z w a : mot z w -> z a = 0 -> w a = 0 -> forall u, z u = 0 /\ w u = 0.
Proof.
intros H A B. apply (same z w (fun _ => 0) (fun _ => 0) a H); auto. intro u. split.
- rewrite Rmult_0_r. apply @is_derive_const.
- unfold fz. rewrite Rmult_0_r, Rmult_0_l, Ropp_0. apply @is_derive_const.
Qed.
Lemma zc z w u : mot z w -> continuous z u. Proof. intro H. destruct (H u) as [A _]. exact (der_cont _ _ _ A). Qed.
Lemma wc z w u : mot z w -> continuous w u. Proof. intro H. destruct (H u) as [_ B]. exact (der_cont _ _ _ B). Qed.
End Sit.
