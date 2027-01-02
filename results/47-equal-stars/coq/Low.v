(* A lower bound, computed with interval arithmetic, of the function of a pair of stars on a box. *)
From Coq Require Import PrimFloat Uint63 List Bool Arith ZArith.
From Interval Require Import Interval.Float_full_primfloat Interval.Interval Real.Xreal Float.Basic.
Require Import Lp Heur.
From Coq Require Import Reals Lra Lia.
Require Cell.
Import ListNotations.
Module F := I.F.
Notation float := PrimFloat.float.
Definition pr : F.precision := F.PtoP 53.
Declare Scope iv_scope. Delimit Scope iv_scope with iv.
Notation "a + b" := (I.add pr a b) : iv_scope. Notation "a - b" := (I.sub pr a b) : iv_scope. Notation "a * b" := (I.mul pr a b) : iv_scope. Notation "- a" := (I.neg a) : iv_scope.
Open Scope R_scope.

(* ---------- 1. intervals ---------- *)
Definition has (i : I.type) (x : R) : Prop := contains (I.convert i) (Xreal x).
Lemma has_add i j x y : has i x -> has j y -> has (i + j)%iv (x + y). Proof. intros; exact (I.add_correct pr i j (Xreal x) (Xreal y) H H0). Qed.
Lemma has_sub i j x y : has i x -> has j y -> has (i - j)%iv (x - y). Proof. intros; exact (I.sub_correct pr i j (Xreal x) (Xreal y) H H0). Qed.
Lemma has_mul i j x y : has i x -> has j y -> has (i * j)%iv (x * y). Proof. intros; exact (I.mul_correct pr i j (Xreal x) (Xreal y) H H0). Qed.
Lemma has_neg i x : has i x -> has (- i)%iv (- x). Proof. intros; exact (I.neg_correct i (Xreal x) H). Qed.
Lemma has_abs i x : has i x -> has (I.abs i) (Rabs x). Proof. intros; exact (I.abs_correct i (Xreal x) H). Qed.
Definition sq := I.sqr pr. Definition inv := I.inv pr. Definition sqr_ := I.sqrt pr.
Lemma has_sq i x : has i x -> has (sq i) (x*x). Proof. intros; exact (I.sqr_correct pr i (Xreal x) H). Qed.
Lemma has_sqrt i x : has i x -> has (sqr_ i) (sqrt x). Proof. intros H; exact (I.sqrt_correct pr i (Xreal x) H). Qed.
Lemma has_inv i x : x <> 0 -> has i x -> has (inv i) (/x).
Proof. intros Hx H. generalize (I.inv_correct pr i (Xreal x) H). unfold has, Xinv, Xinv'. simpl. case is_zero_spec; intros; [contradiction|assumption]. Qed.
Lemma has_inv0 i y : has i 0 -> has (inv i) y.
Proof. intros H. generalize (I.inv_correct pr i (Xreal 0) H). unfold has, Xinv, Xinv'. simpl. case is_zero_spec; [|intros K; exfalso; apply K; reflexivity]. intros _. fold inv. destruct (I.convert (inv i)); [intros; exact I|intros []]. Qed.
Lemma has_Z z : has (I.fromZ pr z) (IZR z). Proof. exact (I.fromZ_correct pr z). Qed.
Lemma has_whole x : has I.whole x. Proof. exact (I.whole_correct x). Qed.
(* the interval of one number of the processor *)
Definition one (b : float) : I.type := I.singleton b.
Definition rv (b : float) : R := proj_val (I.convert_bound b).
Lemma has_one b : has (one b) (rv b). Proof. exact (I.singleton_correct b). Qed.
Lemma has_bet i x y z : has i x -> has i y -> x <= z <= y -> has i z. Proof. intros H K L. exact (contains_connected (I.convert i) x y H K z L). Qed.
Lemma has_joinl i j x : has i x -> has (I.join i j) x. Proof. intros H. apply I.join_correct. now left. Qed.
Lemma has_joinr i j x : has j x -> has (I.join i j) x. Proof. intros H. apply I.join_correct. now right. Qed.
Lemma has_meet i j x : has i x -> has j x -> has (I.meet i j) x. Proof. intros H K. now apply I.meet_correct. Qed.
Lemma has_le i x y : has i y -> x <= y -> has (I.lower_extent i) x. Proof. apply I.lower_extent_correct. Qed.
Lemma has_ge i x y : has i y -> y <= x -> has (I.upper_extent i) x. Proof. apply I.upper_extent_correct. Qed.
Definition ipos (i : I.type) : bool := match I.sign_strict i with Xgt => true | _ => false end.
Lemma ipos_ok i x : ipos i = true -> has i x -> 0 < x.
Proof. unfold ipos; intros H Hx. generalize (I.sign_strict_correct i). destruct (I.sign_strict i); try discriminate. intros K. destruct (K _ Hx) as [_ L]. exact L. Qed.
(* a number which is above (below) all the numbers of an interval *)
Definition ub (i : I.type) : I.type := if F.real (I.upper i) then one (I.upper i) else i.
Definition lbi (i : I.type) : I.type := if F.real (I.lower i) then one (I.lower i) else i.
Lemma ne i x : has i x -> not_empty (I.convert i). Proof. intros H. exists x. exact H. Qed.
Lemma ub_ok i x : has i x -> exists u, has (ub i) u /\ x <= u.
Proof.
intros H. unfold ub. destruct (F.real (I.upper i)) eqn:E; [|exists x; split; [exact H|lra]]. exists (rv (I.upper i)). split; [apply has_one|].
assert (K := I.upper_correct i (ne i x H)). rewrite F.real_correct in E. unfold rv, I.convert_bound. destruct (F.toX (I.upper i)) as [|u]; [discriminate|]. simpl.
unfold has in H. destruct (I.convert i) as [|l v]; [discriminate|]. simpl in K. subst v. exact (proj2 H).
Qed.
Lemma lbi_ok i x : has i x -> exists u, has (lbi i) u /\ u <= x.
Proof.
intros H. unfold lbi. destruct (F.real (I.lower i)) eqn:E; [|exists x; split; [exact H|lra]]. exists (rv (I.lower i)). split; [apply has_one|].
assert (K := I.lower_correct i (ne i x H)). rewrite F.real_correct in E. unfold rv, I.convert_bound. destruct (F.toX (I.lower i)) as [|u]; [discriminate|]. simpl.
unfold has in H. destruct (I.convert i) as [|l v]; [discriminate|]. simpl in K. subst l. exact (proj1 H).
Qed.
(* lb i v : some number of i is below v *)
Definition lb (i : I.type) (v : R) : Prop := exists w, has i w /\ w <= v.
Lemma lb_has i v : has i v -> lb i v. Proof. intros H. exists v. split; [exact H|lra]. Qed.
Lemma lb_le i v w : lb i v -> v <= w -> lb i w. Proof. intros (x & H & K) L. exists x. split; [exact H|lra]. Qed.
Lemma lb_add i j v w : lb i v -> lb j w -> lb (i + j)%iv (v + w). Proof. intros (x & H & K) (y & H' & K'). exists (x + y). split; [now apply has_add|lra]. Qed.
Lemma lb_sub i j v w : lb i v -> has j w -> lb (i - j)%iv (v - w). Proof. intros (x & H & K) H'. exists (x - w). split; [now apply has_sub|lra]. Qed.
Lemma lb_joinl i j v : lb i v -> lb (I.join i j) v. Proof. intros (x & H & K). exists x. split; [now apply has_joinl|exact K]. Qed.
Lemma lb_joinr i j v : lb j v -> lb (I.join i j) v. Proof. intros (x & H & K). exists x. split; [now apply has_joinr|exact K]. Qed.
Lemma lb_whole v : lb I.whole v. Proof. apply lb_has, has_whole. Qed.
Lemma lb_if (b : bool) i j v : lb i v -> lb j v -> lb (if b then i else j) v. Proof. now destruct b. Qed.
Lemma lb_pos i v : ipos i = true -> lb i v -> 0 < v. Proof. intros H (x & K & L). assert (P := ipos_ok i x H K). lra. Qed.

Definition z0 := I.zero. Definition u1 := I.fromZ pr 1. Definition u2 := I.fromZ pr 2. Definition half := inv u2. Definition u3 := I.fromZ pr 3. Definition u6 := I.fromZ pr 6.
Lemma h0 : has z0 0. Proof. unfold has, z0. rewrite I.zero_correct. simpl. lra. Qed.
Lemma h1 : has u1 1. Proof. exact (has_Z 1). Qed.
Lemma h2 : has u2 2. Proof. exact (has_Z 2). Qed.
Lemma h3 : has u3 3. Proof. exact (has_Z 3). Qed.
Lemma h6 : has u6 6. Proof. exact (has_Z 6). Qed.
Lemma hh : has half (/2). Proof. apply has_inv; [lra|exact h2]. Qed.
Definition mi (i : I.type) : I.type := one (I.midpoint i).

(* ---------- 2. the function of a pair ---------- *)
Open Scope iv_scope.
Record par := mkR { ax : I.type; ay : I.type; mu : I.type; nu : I.type; bx : I.type; by_ : I.type; an : I.type; nn : I.type; cp : I.type }.
(* lower bound of g x + H x^2/2 *)
Definition qm (g H x : I.type) : I.type :=
  if ipos H then let j := g*x in let k := - (sq g*inv (H + H)) in if (I.lower j <? I.lower k)%float then k else j else g*x + half*(H*sq x).
Definition taylor (q : par) (x y cx cy : I.type) : I.type :=
  let dx := x - cx in let dy := y - cy in let s0 := sq cx + sq cy in let p := inv (sqr_ s0) in let rho := ub (sqr_ (sq dx + sq dy)*p) in
  if ipos s0 && ipos (u1 - rho) then
  let p2 := p*p in let p3 := p2*p in let A := ax q*cx + ay q*cy + mu q in let Q := A*p2 in let Q3 := Q + Q + Q in let r0 := Q3 + nu q in
  let R := p3*r0 + nn q in let T := p3*A + nu q*p - half*(nn q*s0) in
  let gx := ax q*p3 - R*cx - bx q in let gy := ay q*p3 - R*cy - by_ q in
  let X := cx*p in let Y := cy*p in let K := r0 + r0 + r0 + Q3 + Q3 in
  let px := p*ax q in let py := p*ay q in let px3 := px + px + px in let py3 := py + py + py in
  let Hxx := p3*(X*(K*X - (px3 + px3)) - r0) - nn q in let Hyy := p3*(Y*(K*Y - (py3 + py3)) - r0) - nn q in let Hxy := p3*(K*(X*Y) - (px3*Y + py3*X)) in
  let o := inv (u1 - rho) in let o3 := o + u3 in
  let rem := rho*sq rho*(p*o)*(I.abs (nu q) + p*(an q*o3 + I.abs (mu q)*(p*(o*o3 + u6)))) in
  T - (bx q*cx + by_ q*cy) + qm gx Hxx dx + qm gy Hyy dy + Hxy*(dx*dy) - rem
  else I.whole.
Definition plain (q : par) (x y s : I.type) : I.type :=
  let p0 := inv (sqr_ (ub s)) in let p1 := let c := inv (sqr_ (lbi s)) in if (I.upper c <? I.upper (cp q))%float then c else cp q in
  let p := I.join p0 p1 in p*sq p*(ax q*x + ay q*y + mu q) + nu q*p - half*(nn q*s) - (bx q*x + by_ q*y).
Fixpoint low (depth : nat) (q : par) (gam : float) (x y : I.type) : I.type :=
  let s := sq x + sq y in
  if ipos (u1 - ub s*sq (cp q)) then one gam else
  let cx := mi x in let cy := mi y in let w := rad x in let h := rad y in let m := I.midpoint x in let m' := I.midpoint y in
  let rho2 := ((w*w + h*h)/(m*m + m'*m'))%float in
  let j := if (rho2 <? 0.36)%float then taylor q x y cx cy else I.whole in
  let j := if (I.lower j <? gam)%float || PrimFloat.is_nan (I.lower j) then (if (0.04 <? rho2)%float then let k := plain q x y s in if (I.lower j <? I.lower k)%float || PrimFloat.is_nan (I.lower j) then k else j else j) else j in
  if (gam <=? I.lower j)%float then j else
  match depth with O => j | S depth =>
    if (h <=? w)%float then I.join (low depth q gam (I.meet x (I.lower_extent cx)) y) (low depth q gam (I.meet x (I.upper_extent cx)) y)
    else I.join (low depth q gam x (I.meet y (I.lower_extent cy))) (low depth q gam x (I.meet y (I.upper_extent cy))) end.

(* ---------- 3. proofs ---------- *)
Open Scope R_scope.
Record okpar (q : par) (a1 a2 m n b1 b2 e c : R) : Prop := mkok {
  o1 : has (ax q) a1; o2 : has (ay q) a2; o3 : has (mu q) m; o4 : has (nu q) n; o5 : has (bx q) b1; o6 : has (by_ q) b2; o7 : exists k, has (an q) k /\ 0 <= k /\ a1*a1 + a2*a2 <= k*k; o8 : has (nn q) e; o9 : has (cp q) c }.

Lemma qm_ok g H x G K X : has g G -> has H K -> has x X -> lb (qm g H x) (G*X + K*(X*X)/2).
Proof.
intros Hg Hh Hx. unfold qm. destruct (ipos H) eqn:E.
- assert (P := ipos_ok _ _ E Hh). cbv zeta. apply lb_if.
  + exists (- (G*G*/(K + K))). split; [apply has_neg, has_mul; [now apply has_sq|]; apply has_inv; [lra|now apply has_add]|].
    assert (Z : 0 <= (G + K*X)*(G + K*X)*/(K + K)) by (apply Rmult_le_pos; [exact (Rle_0_sqr (G + K*X))|left; apply Rinv_0_lt_compat; lra]).
    replace (G*X + K*(X*X)/2) with ((G + K*X)*(G + K*X)*/(K + K) - G*G*/(K + K)) by (field; lra). lra.
  + exists (G*X). split; [now apply has_mul|]. assert (0 <= K*(X*X)) by (apply Rmult_le_pos; [lra|exact (Rle_0_sqr X)]). lra.
- apply lb_has. replace (G*X + K*(X*X)/2) with (G*X + /2*(K*(X*X))) by field. apply has_add; [now apply has_mul|]. apply has_mul; [exact hh|]. apply has_mul; [exact Hh|now apply has_sq].
Qed.

Ltac hs := repeat first [assumption | exact h1 | exact h2 | exact h3 | exact h6 | exact hh | exact h0 | apply has_sub | apply has_add | apply has_mul | apply has_neg | apply has_abs | apply has_sq].

Lemma taylor_ok q a1 a2 m n b1 b2 e c x y cx cy X Y C1 C2 : okpar q a1 a2 m n b1 b2 e c -> has x X -> has y Y -> has cx C1 -> has cy C2 ->
  lb (taylor q x y cx cy) (Cell.T a1 a2 m n e X Y - (b1*X + b2*Y)).
Proof.
intros [O1 O2 O3 O4 O5 O6 (k & O7 & k0 & Kk) O8 O9] Hx Hy H1 H2. unfold taylor.
set (s0 := (sq cx + sq cy)%iv). set (p := inv (sqr_ s0)). set (rho := ub (sqr_ (sq (x - cx) + sq (y - cy)) * p)%iv). cbv zeta.
destruct (ipos s0 && ipos (u1 - rho)%iv) eqn:E; [|apply lb_whole]. apply andb_prop in E as [E1 E2].
assert (S0 : has s0 (C1*C1 + C2*C2)) by (unfold s0; hs). assert (P0 := ipos_ok _ _ E1 S0). assert (Q0 := sqrt_lt_R0 _ P0).
set (P := /sqrt (C1*C1 + C2*C2)). assert (Hp : has p P) by (apply has_inv; [lra|now apply has_sqrt]).
set (d1 := X - C1). set (d2 := Y - C2). assert (D1 : has (x - cx)%iv d1) by (unfold d1; hs). assert (D2 : has (y - cy)%iv d2) by (unfold d2; hs).
assert (Hr0 : has (sqr_ (sq (x - cx) + sq (y - cy)) * p)%iv (sqrt (d1*d1 + d2*d2)*P)) by (apply has_mul; [apply has_sqrt; hs|exact Hp]).
destruct (ub_ok _ _ Hr0) as (r & Hr & Lr). fold rho in Hr. assert (R1 : 0 < 1 - r) by (apply (ipos_ok _ _ E2); hs).
set (o := /(1 - r)). assert (Ho : has (inv (u1 - rho)%iv) o) by (apply has_inv; [lra|hs]).
assert (T := Cell.taylor_rho a1 a2 m n e C1 C2 d1 d2 k r P0 Lr ltac:(lra) k0 Kk). cbv zeta in T. fold P o in T.
replace (C1 + d1) with X in T by (unfold d1; ring). replace (C2 + d2) with Y in T by (unfold d2; ring).
set (A0 := a1*C1 + a2*C2 + m) in *. set (Q := A0*(P*P)). fold Q in T. set (u := 3*Q + n) in *. set (z := 5*u - 2*n) in *. set (R := P*P*P*u) in *.
set (gx := a1*(P*P*P) - (R + e)*C1 - b1). set (gy := a2*(P*P*P) - (R + e)*C2 - b2).
set (hxx := P*P*P*(C1*P*(z*(C1*P) - 6*(P*a1)) - u) - e) in *. set (hyy := P*P*P*(C2*P*(z*(C2*P) - 6*(P*a2)) - u) - e) in *. set (hxy := P*P*P*(z*(C1*P*(C2*P)) - 3*(P*a1*(C2*P) + P*a2*(C1*P)))) in *.
set (rem := r*r*r*(P*o)*(Rabs n + P*(k*(o + 3) + Rabs m*P*(o*(o + 3) + 6)))) in *.
apply lb_le with (P*P*P*A0 + n*P - /2*(e*(C1*C1 + C2*C2)) - (b1*C1 + b2*C2) + (gx*d1 + hxx*(d1*d1)/2) + (gy*d2 + hyy*(d2*d2)/2) + hxy*(d1*d2) - rem).
2: { replace (b1*X + b2*Y) with (b1*(C1 + d1) + b2*(C2 + d2)) by (unfold d1, d2; ring). unfold gx, gy. lra. }
assert (HA : has (ax q * cx + ay q * cy + mu q)%iv A0) by (unfold A0; hs). set (iA := (ax q * cx + ay q * cy + mu q)%iv) in *.
assert (HQ : has (iA * (p * p))%iv Q) by (unfold Q; hs). set (iQ := (iA * (p * p))%iv) in *.
assert (HQ3 : has (iQ + iQ + iQ)%iv (3*Q)) by (replace (3*Q) with (Q + Q + Q) by ring; hs). set (iQ3 := (iQ + iQ + iQ)%iv) in *.
assert (Hu : has (iQ3 + nu q)%iv u) by (unfold u; hs). set (iu := (iQ3 + nu q)%iv) in *.
assert (Hz : has (iu + iu + iu + iQ3 + iQ3)%iv z) by (replace z with (u + u + u + 3*Q + 3*Q) by (unfold z, u; ring); hs). set (iz := (iu + iu + iu + iQ3 + iQ3)%iv) in *.
assert (H3 : has (p * p * p)%iv (P*P*P)) by hs. set (ip3 := (p * p * p)%iv) in *.
assert (HR : has (ip3 * iu + nn q)%iv (R + e)) by (unfold R; hs). set (iR := (ip3 * iu + nn q)%iv) in *.
assert (Px : has (p * ax q + p * ax q + p * ax q)%iv (3*(P*a1))) by (replace (3*(P*a1)) with (P*a1 + P*a1 + P*a1) by ring; hs). set (ipx := (p * ax q + p * ax q + p * ax q)%iv) in *.
assert (Py : has (p * ay q + p * ay q + p * ay q)%iv (3*(P*a2))) by (replace (3*(P*a2)) with (P*a2 + P*a2 + P*a2) by ring; hs). set (ipy := (p * ay q + p * ay q + p * ay q)%iv) in *.
assert (HX : has (cx * p)%iv (C1*P)) by hs. assert (HY : has (cy * p)%iv (C2*P)) by hs. set (iX := (cx * p)%iv) in *. set (iY := (cy * p)%iv) in *.
apply lb_sub; [apply lb_add; [apply lb_add; [apply lb_add|]|]|].
- apply lb_has. hs.
- apply qm_ok; [unfold gx; hs| |exact D1]. unfold hxx. replace (6*(P*a1)) with (3*(P*a1) + 3*(P*a1)) by ring. hs.
- apply qm_ok; [unfold gy; hs| |exact D2]. unfold hyy. replace (6*(P*a2)) with (3*(P*a2) + 3*(P*a2)) by ring. hs.
- apply lb_has. apply has_mul; [|hs]. unfold hxy. replace (3*(P*a1*(C2*P) + P*a2*(C1*P))) with (3*(P*a1)*(C2*P) + 3*(P*a2)*(C1*P)) by ring. hs.
- unfold rem. rewrite (Rmult_assoc r r r). rewrite (Rmult_assoc (Rabs m) P). hs.
Qed.

Lemma plain_ok q a1 a2 m n b1 b2 e c x y s X Y : okpar q a1 a2 m n b1 b2 e c -> has x X -> has y Y -> has s (X*X + Y*Y) -> 0 < X*X + Y*Y -> /sqrt (X*X + Y*Y) <= c ->
  has (plain q x y s) (Cell.T a1 a2 m n e X Y - (b1*X + b2*Y)).
Proof.
intros [O1 O2 O3 O4 O5 O6 _ O8 O9] Hx Hy Hs S0 Sc. unfold plain. set (S := X*X + Y*Y) in *. assert (Q := sqrt_lt_R0 _ S0).
set (p0 := inv (sqr_ (ub s))). set (p1 := if (I.upper (inv (sqr_ (lbi s))) <? I.upper (cp q))%float then inv (sqr_ (lbi s)) else cp q). cbv zeta. fold p0. fold p1.
assert (Hp : has (I.join p0 p1) (/sqrt S)).
{ destruct (ub_ok _ _ Hs) as (u & Hu & Lu). assert (Q' : sqrt S <= sqrt u) by (apply sqrt_le_1_alt; lra).
  assert (A : has p0 (/sqrt u)) by (apply has_inv; [lra|now apply has_sqrt]). assert (A' : /sqrt u <= /sqrt S) by (apply Rinv_le_contravar; lra).
  assert (B : exists v, has p1 v /\ /sqrt S <= v).
  { unfold p1. destruct (I.upper _ <? _)%float; [|exists c; split; assumption]. destruct (lbi_ok _ _ Hs) as (l & Hl & Ll). destruct (Rle_dec l 0) as [N|N].
    - exists (/sqrt S). split; [|lra]. apply has_inv0. rewrite <- (sqrt_neg_0 l N). now apply has_sqrt.
    - assert (Ql := sqrt_lt_R0 l ltac:(lra)). exists (/sqrt l). split; [apply has_inv; [lra|now apply has_sqrt]|]. apply Rinv_le_contravar; [exact Ql|]. apply sqrt_le_1_alt. lra. }
  destruct B as (v & B & B'). apply (has_bet _ (/sqrt u) v); [now apply has_joinl|now apply has_joinr|lra]. }
set (p := I.join p0 p1) in *. set (P := /sqrt S) in *. unfold Cell.T. fold S. fold P.
replace ((a1*X + a2*Y + m)*(P*P*P) + n*P - e/2*S - (b1*X + b2*Y)) with (P*(P*P)*(a1*X + a2*Y + m) + n*P - /2*(e*S) - (b1*X + b2*Y)) by field. hs.
Qed.

Theorem low_ok depth q a1 a2 m n b1 b2 e c gam : okpar q a1 a2 m n b1 b2 e c -> forall x y X Y, has x X -> has y Y -> 0 < X*X + Y*Y -> /sqrt (X*X + Y*Y) <= c ->
  lb (low depth q gam x y) (Cell.T a1 a2 m n e X Y - (b1*X + b2*Y)).
Proof.
intros O. induction depth as [|depth IH]; intros x y X Y Hx Hy S0 Sc; cbn [low]; set (s := (sq x + sq y)%iv);
  assert (Hs : has s (X*X + Y*Y)) by (unfold s; hs);
  (destruct (ipos (u1 - ub s * sq (cp q))%iv) eqn:E; [exfalso; destruct (ub_ok _ _ Hs) as (u & Hu & Lu); assert (Z : 0 < 1 - u*(c*c)) by (apply (ipos_ok _ _ E); destruct O as [_ _ _ _ _ _ _ _ O9]; hs);
    assert (Q := sqrt_lt_R0 _ S0); assert (Q2 := sqrt_sqrt _ (Rlt_le _ _ S0)); set (P := /sqrt (X*X + Y*Y)) in *; assert (P0 : 0 < P) by (now apply Rinv_0_lt_compat);
    assert (P1 : P*P*(X*X + Y*Y) = 1) by (unfold P; rewrite <- Q2 at 3; field; lra); assert (P*P <= c*c) by (apply Rmult_le_compat; lra); assert (P*P*(X*X + Y*Y) <= c*c*u) by (apply Rmult_le_compat; nra); lra|]); cbv zeta;
  set (j0 := if (_ <? 0.36)%float then taylor q x y (mi x) (mi y) else I.whole); assert (J0 : lb j0 (Cell.T a1 a2 m n e X Y - (b1*X + b2*Y))) by (apply lb_if; [eapply taylor_ok; eauto; apply has_one|apply lb_whole]);
  match goal with |- context [if (gam <=? I.lower ?k)%float then ?k else _] => set (j := k); assert (J : lb j (Cell.T a1 a2 m n e X Y - (b1*X + b2*Y))) by (apply lb_if; [apply lb_if; [apply lb_if; [apply lb_has; eapply plain_ok; eauto|exact J0]|exact J0]|exact J0]) end;
  (destruct (gam <=? I.lower j)%float; [exact J|]); [exact J|].
destruct (rad y <=? rad x)%float.
- destruct (Rle_dec X (rv (I.midpoint x))) as [L|L]; [apply lb_joinl|apply lb_joinr]; apply IH; auto; (apply has_meet; [exact Hx|]); [apply has_le with (rv (I.midpoint x)); [apply has_one|exact L]|apply has_ge with (rv (I.midpoint x)); [apply has_one|lra]].
- destruct (Rle_dec Y (rv (I.midpoint y))) as [L|L]; [apply lb_joinl|apply lb_joinr]; apply IH; auto; (apply has_meet; [exact Hy|]); [apply has_le with (rv (I.midpoint y)); [apply has_one|exact L]|apply has_ge with (rv (I.midpoint y)); [apply has_one|lra]].
Qed.
