(* The two inequalities behind the two barriers, by interval arithmetic. *)
From Coq Require Import Reals ZArith Lra Lia Psatz. From Interval Require Import Tactic. Open Scope R_scope.
Definition PP (s : R) := 702/1000 + 763/1000*s^2 - 374/1000*s^4 - 910/1000*s^6 + 457/1000*s^8.
Definition dPP (s : R) := 763/1000 - 748/1000*s^2 - 2730/1000*s^4 + 1828/1000*s^6.   (* derivative with respect to s^2 *)
Definition chi (s c : R) := c^3*PP s.
Definition AA (s c : R) := 2 - 5*c^3*PP s + 2*c^5*dPP s.
Definition BB (s c : R) := s*((2*c^2 - 3*s^2)*PP s + 2*s^2*c^2*dPP s).
Lemma sc1 s c : 0 <= c -> s^2+c^2 = 1 -> c = sqrt (1-s^2). Proof. intros H E. replace (1-s^2) with (c*c) by lra. symmetry. apply sqrt_square. exact H. Qed.
Ltac uf := unfold AA, BB, chi, PP, dPP.
Lemma I0a e s : 0 <= e <= 1/2 -> 0 <= s <= 4/5 -> 1/100 < sqrt (2-2*e*chi s (sqrt (1-s^2))*s^2)*AA s (sqrt (1-s^2)) + sqrt (2-2*e*(1-chi s (sqrt (1-s^2)))*(sqrt (1-s^2))^2)*BB s (sqrt (1-s^2)).
Proof. intros He Hs. uf. interval with (i_prec 40, i_bisect s, i_bisect e, i_autodiff s, i_depth 20). Qed.
Lemma I0b e c : 0 <= e <= 1/2 -> 0 <= c <= 61/100 -> 1/100 < sqrt (2-2*e*chi (sqrt (1-c^2)) c*(sqrt (1-c^2))^2)*AA (sqrt (1-c^2)) c + sqrt (2-2*e*(1-chi (sqrt (1-c^2)) c)*c^2)*BB (sqrt (1-c^2)) c.
Proof. intros He Hs. uf. interval with (i_prec 40, i_bisect c, i_bisect e, i_autodiff c, i_depth 20). Qed.
Lemma I0 e s c : 0 <= e <= 1/2 -> 0 <= s -> 0 <= c -> s^2+c^2 = 1 -> 1/100 < sqrt (2-2*e*chi s c*s^2)*AA s c + sqrt (2-2*e*(1-chi s c)*c^2)*BB s c.
Proof.
intros He Hs Hc E. destruct (Rle_dec s (4/5)) as [L|L]; [rewrite (sc1 s c Hc E); apply I0a; auto|]. rewrite (sc1 c s Hs) by lra. apply I0b; [exact He|]. split; [exact Hc|nra].
Qed.
Lemma bnda s : 0 <= s <= 4/5 -> -(41/100) < AA s (sqrt (1-s^2)) /\ BB s (sqrt (1-s^2)) < 46/100 /\ 0 <= chi s (sqrt (1-s^2)) <= 71/100.
Proof. intros Hs. uf. repeat split; interval with (i_prec 40, i_bisect s, i_autodiff s, i_depth 20). Qed.
Lemma bndb c : 0 <= c <= 61/100 -> -(41/100) < AA (sqrt (1-c^2)) c /\ BB (sqrt (1-c^2)) c < 46/100 /\ chi (sqrt (1-c^2)) c <= 71/100.
Proof. intros Hs. uf. repeat split; interval with (i_prec 40, i_bisect c, i_autodiff c, i_depth 20). Qed.
Lemma PP_pos c : 0 <= c <= 61/100 -> 0 < PP (sqrt (1-c^2)). Proof. intros H. unfold PP. interval with (i_prec 40, i_bisect c, i_autodiff c, i_depth 20). Qed.
Lemma bnd s c : 0 <= s -> 0 <= c -> s^2+c^2 = 1 -> -(41/100) < AA s c /\ BB s c < 46/100 /\ 0 <= chi s c <= 71/100.
Proof.
intros Hs Hc E. destruct (Rle_dec s (4/5)) as [L|L]; [rewrite (sc1 s c Hc E); apply bnda; auto|]. assert (C : 0 <= c <= 61/100) by (split; [exact Hc|nra]).
rewrite (sc1 c s Hs) by lra. destruct (bndb c C) as (A & B & D). assert (P := PP_pos c C). repeat split; auto. unfold chi. apply Rmult_le_pos; [apply pow_le; exact Hc|lra].
Qed.

(* second barrier : on the surface E1 = -e (chi - 7/10 r c^2) the flow enters *)
Lemma core2 e s c r w1 w : 0 < e <= 1/2 -> 0 <= s -> 0 < c -> s^2+c^2 = 1 -> 0 <= r -> 0 < w1 -> 0 <= w ->
  w1^2 = 2 - 2*e*(chi s c - 7/10*r*c^2)*s^2 -> w^2 = 2 - 2*(e*(1-(chi s c - 7/10*r*c^2))+r)*c^2 -> 0 < w1*AA s c + w*BB s c + 14/10*r*c^2*w1.
Proof.
intros He Hs Hc E Hr W1 W Q1 Q2. destruct (bnd s c Hs ltac:(lra) E) as (HA & HB & HC). assert (I := I0 e s c ltac:(lra) Hs ltac:(lra) E).
set (a := AA s c) in *. set (b := BB s c) in *. set (k := chi s c) in *. set (v1 := sqrt (2-2*e*k*s^2)) in *. set (v := sqrt (2-2*e*(1-k)*c^2)) in *.
assert (S2 : 0 <= s^2 <= 1) by nra. assert (C2 : 0 < c^2 <= 1) by nra. set (S := s^2) in *. set (C := c^2) in *.
assert (ek : 0 <= e*k <= 71/200) by nra. assert (ek' : 0 <= e*(1-k) <= 1/2) by nra.
assert (ekS : 0 <= e*k*S <= 71/200) by nra. assert (ekC : 0 <= e*(1-k)*C <= 1/2) by nra.
assert (V1 : v1*v1 = 2-2*e*k*S) by (unfold v1; apply sqrt_sqrt; lra). assert (V : v*v = 2-2*e*(1-k)*C) by (unfold v; apply sqrt_sqrt; lra).
assert (v1p : 0 <= v1) by apply sqrt_pos. assert (vp : 0 <= v) by apply sqrt_pos.
assert (rC : 0 <= r*C) by (apply Rmult_le_pos; lra). assert (er : 0 <= e*(r*C)) by (apply Rmult_le_pos; lra).
assert (X1 : w1*w1 = v1*v1 + 14/10*(e*(r*C))*S) by (simpl in Q1; rewrite V1; lra). assert (X : w*w = v*v - 2*(r*C)*(1+7/10*e*C)) by (simpl in Q2; rewrite V; lra).
assert (L1 : v1 <= w1). { apply Rsqr_incr_0_var; [unfold Rsqr|lra]. assert (0 <= (e*(r*C))*S) by (apply Rmult_le_pos; lra). lra. }
assert (L : w <= v). { apply Rsqr_incr_0_var; [unfold Rsqr|lra]. assert (0 <= (r*C)*(1+7/10*e*C)) by (apply Rmult_le_pos; [lra|nra]). lra. }
assert (v1b : 1 <= v1) by (apply Rsqr_incr_0_var; [unfold Rsqr|]; lra). assert (vb : 1 <= v) by (apply Rsqr_incr_0_var; [unfold Rsqr|]; lra).
destruct (Rle_dec b 0) as [Hb|Hb].
- (* b <= 0 *) assert (a0 : 0 < a) by nra. assert (v1*a <= w1*a) by (apply Rmult_le_compat_r; lra). assert (v*b <= w*b) by nra. nra.
- destruct (Rle_dec 0 a) as [Ha|Ha].
  + assert (0 <= w1*a) by (apply Rmult_le_pos; lra). assert (0 <= w*b) by (apply Rmult_le_pos; lra). destruct (Req_dec (r*C) 0) as [Z|Z]; [|nra].
    rewrite Z in X1, X. assert (w1 = v1) by nra. assert (w = v) by nra. subst w1 w. nra.
  + (* a < 0 < b *)
    clear Q1 Q2 E. set (x := r*C) in *. assert (v1b' : 11/10 <= v1) by (apply Rsqr_incr_0_var; [unfold Rsqr|]; lra).
    assert (ex0 : 0 <= e*x <= 1/2*x) by (split; [lra|apply Rmult_le_compat_r; lra]). assert (ec0 : 0 <= e*C <= 1/2) by nra.
    assert (D1 : (w1-v1)*(w1+v1) = 14/10*(e*x)*S) by lra. assert (D1a : 14/10*(e*x)*S <= 7/10*x). { apply Rle_trans with (14/10*(e*x)*1); [apply Rmult_le_compat_l; lra|lra]. }
    assert (D1' : w1 - v1 <= 35/100*x). { apply Rmult_le_reg_r with 2; [lra|]. apply Rle_trans with ((w1-v1)*(w1+v1)); [apply Rmult_le_compat_l; lra|lra]. }
    assert (D2 : (v-w)*(v+w) = 2*x*(1+7/10*(e*C))) by lra. assert (D2a : 2*x*(1+7/10*(e*C)) <= 27/10*x). { apply Rle_trans with (2*x*(135/100)); [apply Rmult_le_compat_l; lra|lra]. }
    assert (D2' : v - w <= 27/10*x). { apply Rle_trans with ((v-w)*(v+w)); [|lra]. rewrite <- (Rmult_1_r (v-w)) at 1. apply Rmult_le_compat_l; lra. }
    assert (G1 : -(15/100)*x <= (w1-v1)*a). { assert (T : (w1-v1)*(-a) <= 35/100*x*(41/100)) by (apply Rmult_le_compat; lra). lra. }
    assert (G2 : (v-w)*b <= 27/10*x*(46/100)) by (apply Rmult_le_compat; lra). assert (G3 : 14/10*x*(11/10) <= 14/10*x*w1) by (apply Rmult_le_compat_l; lra).
    assert (G4 : w1*a + w*b = v1*a + v*b + (w1-v1)*a - (v-w)*b) by ring. replace (14/10*r*C*w1) with (14/10*x*w1) by (unfold x; ring). lra.
Qed.

(* first barrier : N1 = E2/e + 33/100 (1+s^2) *)
Lemma J0 e s : 0 <= e <= 1/2 -> 0 <= s <= 7072/10000 -> 1/1000 < sqrt (2-2*e*(1/100+33/100*(1+s^2))*(1-s^2))*(134/100-132/100*s^2) - 132/100*s*sqrt (1-s^2)*sqrt (2-2*e*(1-(1/100+33/100*(1+s^2)))*s^2).
Proof. intros He Hs. interval with (i_prec 40, i_bisect s, i_bisect e, i_autodiff s, i_depth 20). Qed.
Lemma core1 e s c r w1 w2 E1 E2 : 0 < e <= 1/2 -> 0 <= s <= c -> s^2+c^2 = 1 -> 0 <= r -> 0 < w2 -> w1^2 = 2+2*E1*s^2 -> w2^2 = 2+2*E2*c^2 -> E1 + E2 + e = -r ->
  -e/100 <= E2 + e*(33/100*(1+s^2)) -> 0 < w2*(134/100-132/100*s^2) - 132/100*s*c*w1.
Proof.
intros He Hs E Hr W2 Q1 Q2 En HN. assert (S2 : 0 <= s^2 <= 1/2) by nra. assert (s7 : 0 <= s <= 7072/10000) by (split; [lra|]; apply Rsqr_incr_0_var; [unfold Rsqr; simpl in S2; lra|lra]).
assert (J := J0 e s ltac:(lra) s7). rewrite <- (sc1 s c) in J by lra. replace (1-s^2) with (c^2) in J by lra.
set (v2 := sqrt (2-2*e*(1/100+33/100*(1+s^2))*c^2)) in *. set (v1 := sqrt (2-2*e*(1-(1/100+33/100*(1+s^2)))*s^2)) in *. set (S := s^2) in *. set (C := c^2) in *.
assert (C2 : 1/2 <= C <= 1) by lra. set (g := 1/100+33/100*(1+S)) in *. assert (gb : 0 <= g <= 51/100) by (unfold g; lra). assert (HN' : 0 <= E2 + e*g) by (unfold g; lra). assert (eg : 0 <= e*g <= 26/100) by nra. assert (eg' : 0 <= e*(1-g) <= 1/2) by nra.
assert (V2 : v2*v2 = 2-2*e*g*C) by (unfold v2; apply sqrt_sqrt; nra). assert (V1 : v1*v1 = 2-2*e*(1-g)*S) by (unfold v1; apply sqrt_sqrt; nra).
assert (v1p : 0 <= v1) by apply sqrt_pos. assert (v2p : 0 <= v2) by apply sqrt_pos.
assert (L2 : v2 <= w2). { apply Rsqr_incr_0_var; [unfold Rsqr|lra]. simpl in Q2. assert (0 <= (E2+e*g)*C) by (apply Rmult_le_pos; lra). lra. }
assert (L1 : w1 <= v1). { apply Rsqr_incr_0_var; [unfold Rsqr|lra]. simpl in Q1. assert (0 <= (-e*(1-g)-E1)*S) by (apply Rmult_le_pos; lra). lra. }
assert (P1 : 0 <= 134/100-132/100*S) by lra. assert (P2 : 0 <= 132/100*s*c) by nra. assert (T1 := Rmult_le_compat_r _ _ _ P1 L2). assert (T2 := Rmult_le_compat_l _ _ _ P2 L1). lra.
Qed.
