(* Lower bounds of r^-3 - K/r + M r^2 by sums of c cos(a x) cos(b y), c >= 0, on the quarter plane. *)
From Coq Require Import Reals ZArith Lra Lia Bool List.
From Interval Require Import Real.Xreal.
Import ListNotations.
Require Import Taylor Tri.
Open Scope R_scope.
#[global] Arguments I.cos : simpl never.
#[global] Arguments I.sin : simpl never.

Lemma has_cos i x : has i x -> has (I.cos pr i) (cos x).
Proof. intros H. exact (I.cos_correct pr i (Xreal x) H). Qed.
Lemma has_sin i x : has i x -> has (I.sin pr i) (sin x).
Proof. intros H. exact (I.sin_correct pr i (Xreal x) H). Qed.

Lemma cos_sin_small d : 0 <= d <= 2 -> (1 - d*d/2 <= cos d <= 1 - d*d/2 + d*d*(d*d)/24) /\ (d - d*(d*d)/6 <= sin d <= d).
Proof.
intros H. split.
- generalize (pre_cos_bound d 0 ltac:(lra) ltac:(lra)). unfold cos_approx, cos_term. simpl. intros [A B]. split; [lra|]. eapply Rle_trans; [exact B|]. right. field.
- split.
  + generalize (pre_sin_bound d 0 ltac:(lra) ltac:(lra)). unfold sin_approx, sin_term. simpl. intros [A B]. eapply Rle_trans; [|exact A]. right. field.
  + destruct (Req_dec d 0) as [->|N]; [rewrite sin_0; lra|]. left. apply sin_lt_x. lra.
Qed.
Lemma cos_taylor x d : -2 <= d <= 2 -> exists e f, -1 <= e <= 1 /\ -1 <= f <= 1 /\ cos (x+d) = cos x - sin x*d - cos x*(1/2)*(d*d) + e*(d*(d*d)*(1/6)) + f*(d*d*(d*d)*(1/24)).
Proof.
intros H. assert (Cx := COS_bound x). assert (Sx := SIN_bound x).
assert (K : exists e f, -1 <= e <= 1 /\ 0 <= f <= 1 /\ sin d = d - e*(d*(d*d)*(1/6)) /\ cos d = 1 - d*d/2 + f*(d*d*(d*d)*(1/24))).
{ assert (P : forall d, 0 < d <= 2 -> exists e f, 0 <= e <= 1 /\ 0 <= f <= 1 /\ sin d = d - e*(d*(d*d)*(1/6)) /\ cos d = 1 - d*d/2 + f*(d*d*(d*d)*(1/24))).
  { clear. intros d H. destruct (cos_sin_small d ltac:(lra)) as [[A B] [C D]]. assert (P3 : 0 < d*(d*d)*(1/6)) by (repeat apply Rmult_lt_0_compat; lra). assert (P4 : 0 < d*d*(d*d)*(1/24)) by (repeat apply Rmult_lt_0_compat; lra).
    exists ((d-sin d)/(d*(d*d)*(1/6))), ((cos d - (1-d*d/2))/(d*d*(d*d)*(1/24))). repeat split.
    - apply Rmult_le_pos; [lra|left; now apply Rinv_0_lt_compat].
    - apply (Rmult_le_reg_r (d*(d*d)*(1/6))); [exact P3|]. unfold Rdiv at 1. rewrite Rmult_assoc, Rinv_l by lra. lra.
    - apply Rmult_le_pos; [lra|left; now apply Rinv_0_lt_compat].
    - apply (Rmult_le_reg_r (d*d*(d*d)*(1/24))); [exact P4|]. unfold Rdiv at 1. rewrite Rmult_assoc, Rinv_l by lra. lra.
    - field. lra.
    - field. lra. }
  destruct (Rtotal_order d 0) as [N|[->|N]].
  - destruct (P (-d) ltac:(lra)) as (e&f&E&F&S'&C'). rewrite sin_neg in S'. rewrite cos_neg in C'. exists e, f. repeat split; try lra.
  - exists 0, 0. rewrite sin_0, cos_0. repeat split; lra.
  - destruct (P d ltac:(lra)) as (e&f&E&F&S'&C'). exists e, f. repeat split; try lra. }
destruct K as (e&f&E&F&S'&C'). exists (sin x*e), (cos x*f). split; [nra|split; [nra|]]. rewrite cos_plus, S', C'. field.
Qed.
Definition ucos (a m w : I.type) : U :=
  let am := a [*] m in let d := a [*] w in let c := I.cos pr am in let s := I.sin pr am in let d2 := d [*] d in
  mkU c (I.neg (s [*] d)) (I.neg (c [*] fr 1 2 [*] d2)) (m11 [*] (sy (d [*] d2) [*] fr 1 6) [+] m11 [*] (sy (d2 [*] d2) [*] fr 1 24)).
Lemma relU_cos h a m w ia im iw : -1 <= h <= 1 -> -2 <= a*w <= 2 -> has ia a -> has im m -> has iw w -> relU h (cos (a*(m+w*h))) (ucos ia im iw).
Proof.
intros H D A M W. assert (Dh : -2 <= a*w*h <= 2) by nra. destruct (cos_taylor (a*m) (a*w*h) Dh) as (e&f&E&F&EQ).
replace (a*(m+w*h)) with (a*m+a*w*h) by ring. rewrite EQ.
assert (AM := has_mul _ _ _ _ A M). assert (AW := has_mul _ _ _ _ A W). assert (C := has_cos _ _ AM). assert (S' := has_sin _ _ AM). assert (D2 := has_mul _ _ _ _ AW AW).
assert (Q1 := sq01 h H). assert (I1 : has m11 e) by (apply has_seg; lra). assert (I2 : has m11 f) by (apply has_seg; lra).
exists (cos (a*m)), (-(sin (a*m)*(a*w))), (-(cos (a*m)*(1/2)*(a*w*(a*w)))), (e*(a*w*(a*w*(a*w))*(h*(h*h))*(1/6)) + f*(a*w*(a*w)*(a*w*(a*w))*(h*h*(h*h))*(1/24))).
unfold ucos; cbv zeta; simpl. sp; try assumption.
- apply has_neg, has_mul; assumption.
- apply has_neg. apply has_mul; [|exact D2]. apply has_mul; [exact C|]. apply (has_fr 1 2); lra.
- apply has_add; (apply has_mul; [assumption|]); (apply has_mul; [apply has_sy|]).
  + apply pr11; [exact H|lra].
  + now apply has_mul.
  + apply (has_fr 1 6); lra.
  + apply pr11; lra.
  + now apply has_mul.
  + apply (has_fr 1 24); lra.
- ring.
Qed.

(* inverse of a positive form *)
Definition tinvT (x : T) : T :=
  let k := I.inv pr (t0 x) in
  let e := mkT i0 (k [*] t1 x) (k [*] t2 x) (k [*] t3 x) (k [*] t4 x) (k [*] t5 x) (k [*] t6 x) (k [*] t7 x) (k [*] t8 x) (k [*] t9 x) (k [*] tr x) in
  let g := tl_ e [+] tq_ e [+] tr e in
  let s := tadd (tsub (tcst i1) e) (tmul e e) in
  tscl k (mkT (t0 s) (t1 s) (t2 s) (t3 s) (t4 s) (t5 s) (t6 s) (t7 s) (t8 s) (t9 s) (tr s [-] g [*] g [*] g [*] I.inv pr (i1 [+] g))).
Lemma relT_inv h k l x X : -1 <= h <= 1 -> -1 <= k <= 1 -> -1 <= l <= 1 -> 0 < x -> ipos (t0 X) = true -> relT h k l x X -> relT h k l (/x) (tinvT X).
Proof.
intros H K L Px PP R. destruct R as (a0&a1&a2&a3&a4&a5&a6&a7&a8&a9&r&A0&A1&A2&A3&A4&A5&A6&A7&A8&A9&R0&Ex). assert (P0 := ipos_ok _ _ PP A0).
assert (Kk := has_inv _ _ (Rgt_not_eq _ _ P0) A0). unfold tinvT; cbv zeta. set (ik := I.inv pr (t0 X)) in *.
set (e := mkT i0 _ _ _ _ _ _ _ _ _ _). set (re := x*/a0 - 1).
assert (Re : relT h k l re e).
{ exists 0, (/a0*a1), (/a0*a2), (/a0*a3), (/a0*a4), (/a0*a5), (/a0*a6), (/a0*a7), (/a0*a8), (/a0*a9), (/a0*r). unfold e; simpl. sp; try (apply has_mul; assumption); try exact h0. unfold re. rewrite Ex. unfold poly. field. lra. }
assert (P1 := pr11 _ _ H K). assert (P2 := pr11 _ _ H L). assert (P3 := pr11 _ _ K L).
assert (G : has (tl_ e [+] tq_ e [+] tr e) re).
{ destruct Re as (b0&b1&b2&b3&b4&b5&b6&b7&b8&b9&q&B0&B1&B2&B3&B4&B5&B6&B7&B8&B9&Q0&Eq). assert (b0 = 0).
  { clear - B0. unfold e, i0, iz in B0. simpl in B0. generalize (has_Z 0). revert B0. unfold has, iz. vm_compute (I.convert (I.fromZ pr 0)). simpl. intros; lra. }
  subst b0. rewrite Eq. unfold poly. replace (0 + b1*h + b2*k + b3*l + b4*(h*h) + b5*(k*k) + b6*(l*l) + b7*(h*k) + b8*(h*l) + b9*(k*l) + q) with ((b1*h+b2*k+b3*l) + (b4*(h*h)+b5*(k*k)+b6*(l*l)+b7*(h*k)+b8*(h*l)+b9*(k*l)) + q) by ring.
  apply has_add; [apply has_add|exact Q0]; unfold tl_, tq_; repeat first [assumption|apply has_add|apply has_po|apply has_sy]. }
set (g := tl_ e [+] tq_ e [+] tr e) in *. assert (Ie : 1 + re = x*/a0) by (unfold re; ring). assert (Pe : 0 < 1+re) by (rewrite Ie; apply Rmult_lt_0_compat; [exact Px|now apply Rinv_0_lt_compat]).
assert (S1 : relT h k l (1 - re + re*re) (tadd (tsub (tcst i1) e) (tmul e e))).
{ apply relT_add; [apply relT_sub; [apply relT_cst; exact h1|exact Re]|]. apply (relT_mul h k l H K L); exact Re. }
set (s := tadd _ _) in *. replace (/x) with (/a0*((1 - re + re*re) - re*re*re*/(1+re))).
- apply relT_scl; [exact Kk|]. destruct S1 as (b0&b1&b2&b3&b4&b5&b6&b7&b8&b9&q&B0&B1&B2&B3&B4&B5&B6&B7&B8&B9&Q0&Eq).
  exists b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,(q - re*re*re*/(1+re)). simpl. sp; try assumption; [|rewrite Eq; unfold poly; ring].
  apply has_sub; [exact Q0|]. apply has_mul; [now repeat apply has_mul|]. apply has_inv; [lra|]. apply has_add; [exact h1|exact G].
- rewrite Ie. unfold re. field. split; lra.
Qed.

Section Wav.
Variable D : Z.
Hypothesis HD : (0 < D)%Z.
Variable wv : list (Z * Z * Z).        (* (c,a,b) stands for c/10000 cos(a x/100) cos(b y/100) *)
Variables Kn Kd Mn Md Hn Hd : Z.       (* K, M and the constant H *)
Hypothesis (KP : (0 <= Kn)%Z) (KQ : (0 < Kd)%Z) (MP : (0 <= Mn)%Z) (MQ : (0 < Md)%Z) (HQ : (0 < Hd)%Z).
Definition Wv (x y : R) : R := fold_right (fun t z => (let '(c,a,b) := t in IZR c/10000*cos (IZR a/100*x)*cos (IZR b/100*y)) + z) 0 wv.
Notation K := (IZR Kn/IZR Kd). Notation M := (IZR Mn/IZR Md). Notation H := (IZR Hn/IZR Hd).

Record node2 := mkN2 { n2A : Z; n2B : Z; q2 : U; cl : list U; cr : list U }.
Definition mknode2 (A B : Z) : node2 :=
  let m := fr (A+B) (2*D) in let w := fr (B-A) (2*D) in let s := usd m w in
  mkN2 A B (umul s s) (map (fun t => let '(c,a,b) := t in uscl (fr c 10000) (ucos (fr a 100) m w)) wv) (map (fun t => let '(c,a,b) := t in ucos (fr b 100) m w) wv).
Definition at2 (N : node2) (s h : R) : Prop := -1 <= h <= 1 /\ relU h (s*s) (q2 N) /\
  Forall2 (fun t u => relU h (let '(c,a,b) := t in IZR c/10000*cos (IZR a/100*s)) u) wv (cl N) /\ Forall2 (fun t u => relU h (let '(c,a,b) := t in cos (IZR b/100*s)) u) wv (cr N).
Definition small (B A : Z) := Forall (fun t => let '(c,a,b) := t in (Z.abs a*(B-A) <= 400*D)%Z /\ (Z.abs b*(B-A) <= 400*D)%Z) wv.
Lemma small_ok a A B : (Z.abs a*(B-A) <= 400*D)%Z -> (A < B)%Z -> -2 <= IZR a/100*(IZR (B-A)/IZR (2*D)) <= 2.
Proof.
intros S L. apply IZR_le in S. rewrite !mult_IZR in S. assert (D0 := IZR_lt _ _ HD). assert (L0 : 0 < IZR (B-A)) by (apply (IZR_lt 0); lia). rewrite abs_IZR in S.
assert (E : IZR a/100*(IZR (B-A)/IZR (2*D)) = (IZR a*IZR (B-A))/(200*IZR D)) by (rewrite mult_IZR; field; lra). rewrite E.
assert (T1 := Rle_abs (IZR a)). assert (T2 := Rle_abs (-IZR a)). rewrite Rabs_Ropp in T2.
split; apply (Rmult_le_reg_r (200*IZR D)); try lra; unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra; nra.
Qed.
Definition ok2 (A B : Z) (N : node2) : Prop := n2A N = A /\ n2B N = B /\ forall s, inN D A B s -> exists h, at2 N s h.
Lemma mknode2_ok A B : (A < B)%Z -> small B A -> ok2 A B (mknode2 A B).
Proof.
intros HB Sm. split; [reflexivity|split; [reflexivity|]]. intros s (S1&S2).
assert (B0 := IZR_lt _ _ HB). assert (D0 := IZR_lt _ _ HD).
set (m := IZR (A+B)/IZR (2*D)). set (w := IZR (B-A)/IZR (2*D)).
assert (D2 : IZR (2*D) = 2*IZR D) by (rewrite mult_IZR; reflexivity). assert (D2' : IZR (2*D) <> 0) by lra.
assert (M0 : m = (IZR A+IZR B)/(2*IZR D)) by (unfold m; rewrite D2, plus_IZR; reflexivity).
assert (W0 : w = (IZR B-IZR A)/(2*IZR D)) by (unfold w; rewrite D2, minus_IZR; reflexivity).
assert (Wp : 0 < w) by (rewrite W0; apply Rdiv_lt_0_compat; lra).
set (h := (s-m)/w). assert (E : s = m+w*h) by (unfold h; field; lra).
assert (Hh : -1 <= h <= 1).
{ assert (F1 : m + w = IZR B/IZR D) by (rewrite M0, W0; field; lra). assert (F2 : m - w = IZR A/IZR D) by (rewrite M0, W0; field; lra).
  assert (G1 : s <= m+w) by (rewrite F1; apply (Rmult_le_reg_r (IZR D)); [lra|]; unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra; lra).
  assert (G2 : m-w <= s) by (rewrite F2; apply (Rmult_le_reg_r (IZR D)); [lra|]; unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra; lra).
  split; apply (Rmult_le_reg_l w); try exact Wp; rewrite E in G1, G2; lra. }
assert (Im : has (fr (A+B) (2*D)) m) by (apply has_fr; exact D2'). assert (Iw : has (fr (B-A) (2*D)) w) by (apply has_fr; exact D2').
assert (Us : relU h s (usd (fr (A+B) (2*D)) (fr (B-A) (2*D)))) by (rewrite E at 1; now apply relU_sd).
exists h. split; [exact Hh|split; [now apply relU_mul|]]. unfold mknode2; cbv zeta. cbn [cl cr].
split; apply Forall2_map with (Q := fun t => let '(c,a,b) := t in (Z.abs a*(B-A) <= 400*D)%Z /\ (Z.abs b*(B-A) <= 400*D)%Z); try exact Sm; intros [[c a] b] [Ha Hb].
- apply relU_scl; [apply (has_fr c 10000); lra|]. rewrite E. apply relU_cos; try assumption; [now apply small_ok|apply (has_fr a 100); lra].
- rewrite E. apply relU_cos; try assumption; [now apply small_ok|apply (has_fr b 100); lra].
Qed.

Inductive tree2 := Lf2 (N : node2) | Nd2 (N : node2) (l r : tree2).
Definition root2 t := match t with Lf2 N => N | Nd2 N _ _ => N end.
Inductive okt2 : Z -> Z -> tree2 -> Prop :=
  | okL2 A B N : (0 <= A)%Z -> ok2 A B N -> okt2 A B (Lf2 N)
  | okD2 A B C N l r : (0 <= A)%Z -> ok2 A B N -> okt2 A C l -> okt2 C B r -> okt2 A B (Nd2 N l r).
Lemma okt2_root A B t : okt2 A B t -> (0 <= A)%Z /\ ok2 A B (root2 t). Proof. intros []; auto. Qed.
Fixpoint build2 (k : nat) (A B : Z) : tree2 := let N := mknode2 A B in match k with O => Lf2 N | S k' => let C := ((A+B)/2)%Z in if ((A <? C) && (C <? B))%Z then Nd2 N (build2 k' A C) (build2 k' C B) else Lf2 N end.
Lemma small_sub A B A' B' : (A <= A')%Z -> (A' <= B')%Z -> (B' <= B)%Z -> small B A -> small B' A'.
Proof. intros H1 H2 H3. apply Forall_impl. intros [[c a] b] [Ha Hb]. split; nia. Qed.
Lemma build2_ok k : forall A B, (0 <= A)%Z -> (A < B)%Z -> small B A -> okt2 A B (build2 k A B).
Proof.
induction k; intros A B HA HB Sm; simpl; [constructor; [exact HA|now apply mknode2_ok]|]. set (C := ((A+B)/2)%Z).
case_eq ((A <? C)%Z && (C <? B)%Z); intros E; [|constructor; [exact HA|now apply mknode2_ok]]. apply andb_prop in E. destruct E as [E1 E2]. apply Z.ltb_lt in E1, E2.
apply okD2 with C; [exact HA|now apply mknode2_ok|apply IHk; try lia|apply IHk; try lia]; apply (small_sub A B); try lia; exact Sm.
Qed.

Definition test2 (N0 N1 : node2) : bool :=
  let X := tu3 (q2 N0) (q2 N1) (ucst i0) in
  let t := Z.sqrt ((n2A N0+n2B N0)*(n2A N0+n2B N0)+(n2A N1+n2B N1)*(n2A N1+n2B N1)) in
  if (0 <? t)%Z then if ipos (t0 X) then
    let it := fr (2*D) t in let k := fr Kn Kd in let h2 := fr 1 2 in
    let a := I.neg (h2 [*] (it [*] it [*] it) [+] h2 [*] (k [*] it)) in let b := fr 3 2 [*] it [-] h2 [*] (k [*] fr t (2*D)) in
    tpos (tsub (tadd (tscl b (tinvT X)) (tscl (fr Mn Md) X)) (tadd (e01 (ker1 (cl N0) (cr N1))) (tcst (fr Hn Hd [-] a))))
  else false else false.
Lemma tangent q t : 0 < t -> 0 < q -> -(1/2*(/t*/t*/t)) + 3/2*/t*(q*q) <= q*q*q.
Proof.
intros T Q. set (p := /t). assert (P : 0 < p) by now apply Rinv_0_lt_compat. assert (0 <= (q-p)*(q-p)*(q+1/2*p)) by (apply Rmult_le_pos; [apply Rle_0_sqr|lra]). lra.
Qed.
Lemma agm q t : 0 < t -> 0 < q -> q <= 1/2*/t + 1/2*t*(q*q).
Proof.
intros T Q. assert (P : 0 < /t) by now apply Rinv_0_lt_compat. assert (A : 0 <= /t*((t*q-1)*(t*q-1))) by (apply Rmult_le_pos; [lra|apply Rle_0_sqr]).
replace (/t*((t*q-1)*(t*q-1))) with (t*(q*q) - 2*q + /t) in A by (field; lra). lra.
Qed.
Lemma ker1_w h k x y l : -1 <= h <= 1 -> -1 <= k <= 1 -> forall a b,
  Forall2 (fun t u => relU h (let '(c,a,b) := t in IZR c/10000*cos (IZR a/100*x)) u) l a -> Forall2 (fun t u => relU k (let '(c,a,b) := t in cos (IZR b/100*y)) u) l b ->
  relB h k (fold_right (fun t z => (let '(c,a,b) := t in IZR c/10000*cos (IZR a/100*x)*cos (IZR b/100*y)) + z) 0 l) (ker1 a b).
Proof.
intros H0 K0. induction l as [|[[c a] b] l IH]; intros la lb A B; inversion A as [|t1 u l1 a' A1 A2]; inversion B as [|t2 v l2 b' B1 B2]; subst; [apply relB_zero|].
assert (P := relB_prod h k _ _ _ _ H0 K0 A1 B1). simpl. destruct a' as [|x' a'].
- inversion A2; subst. simpl. rewrite Rplus_0_r. exact P.
- apply relB_add; [exact P|apply IH; assumption].
Qed.
Lemma test2_ok N0 N1 x y h k r : at2 N0 x h -> at2 N1 y k -> 0 < r -> r*r = x*x + y*y -> test2 N0 N1 = true -> H + Wv x y < /r*/r*/r - K*/r + M*(r*r).
Proof.
intros (H0&X0&L0&_) (K0&Y0&_&R1) Hr E. unfold test2. cbv zeta. set (X := tu3 _ _ _). set (t := Z.sqrt _).
case_eq (0 <? t)%Z; intros T; [|discriminate]. apply Z.ltb_lt, IZR_lt in T. case_eq (ipos (t0 X)); intros PX; [|discriminate]. intros Tp.
assert (D0 := IZR_lt _ _ HD). assert (Kq := IZR_lt _ _ KQ). assert (Mq := IZR_lt _ _ MQ). assert (Hq := IZR_lt _ _ HQ). assert (Kp := IZR_le _ _ KP).
assert (L : -1 <= 0 <= 1) by lra. set (tt := IZR t/IZR (2*D)). assert (D2 : IZR (2*D) = 2*IZR D) by (rewrite mult_IZR; reflexivity).
assert (Ttp : 0 < tt) by (unfold tt; rewrite D2; apply Rdiv_lt_0_compat; lra). assert (Ei : IZR (2*D)/IZR t = /tt) by (unfold tt; rewrite D2; field; lra).
assert (RX : relT h k 0 (x*x+y*y) X) by (replace (x*x+y*y) with (x*x+y*y+0) by ring; apply relT_u3; [assumption|assumption|apply relU_cst; exact h0]).
assert (Pxy : 0 < x*x+y*y) by (rewrite <- E; nra).
assert (RV := relT_inv h k 0 _ X H0 K0 L Pxy PX RX).
assert (Ht : has (fr (2*D) t) (/tt)) by (rewrite <- Ei; apply has_fr; lra). assert (Ht' : has (fr t (2*D)) tt) by (apply has_fr; lra).
assert (Hk : has (fr Kn Kd) K) by (apply has_fr; lra). assert (Hh : has (fr 1 2) (1/2)) by (apply (has_fr 1 2); lra). assert (H3 : has (fr 3 2) (3/2)) by (apply (has_fr 3 2); lra).
assert (F : 0 < ((3/2*/tt - 1/2*(K*tt))*/(x*x+y*y) + M*(x*x+y*y)) - (Wv x y + (H - -(1/2*(/tt*/tt*/tt) + 1/2*(K*/tt))))).
{ apply (tpos_ok h k 0 H0 K0 L _ _ Tp). apply relT_sub; [apply relT_add; (apply relT_scl; [|assumption])|apply relT_add; [|apply relT_cst]].
  - apply has_sub; repeat (apply has_mul; try assumption).
  - apply has_fr; lra.
  - apply relT_01. apply ker1_w; assumption.
  - apply has_sub; [apply has_fr; lra|]. apply has_neg, has_add; repeat (apply has_mul; try assumption). }
assert (Q : 0 < /r) by now apply Rinv_0_lt_compat. rewrite <- E in F. assert (T1 := tangent (/r) tt Ttp Q). assert (T2 := agm (/r) tt Ttp Q).
assert (Kpos : 0 <= K) by (apply Rmult_le_pos; [lra|left; now apply Rinv_0_lt_compat]). assert (T3 := Rmult_le_compat_l _ _ _ Kpos T2).
rewrite Rinv_mult in F. lra.
Qed.
Variables Lo Hi : Z.
Fixpoint rec2 (f : nat) (P Q : tree2) {struct f} : bool := match f with O => false | S f =>
  let p := root2 P in let q := root2 Q in
  if (Hi <=? n2A p*n2A p + n2A q*n2A q)%Z then true else if (n2B p*n2B p + n2B q*n2B q <=? Lo)%Z then true else
  if test2 p q then true else
  if (n2B q - n2A q <=? n2B p - n2A p)%Z then match P with Lf2 _ => false | Nd2 _ l r => if rec2 f l Q then rec2 f r Q else false end
  else match Q with Lf2 _ => false | Nd2 _ l r => if rec2 f P l then rec2 f P r else false end end.
Lemma rec2_ok f : forall P Q A B A' B', okt2 A B P -> okt2 A' B' Q -> rec2 f P Q = true -> forall x y r, inN D A B x -> inN D A' B' y -> 0 < r -> r*r = x*x+y*y ->
  IZR Lo < r*r*(IZR D*IZR D) < IZR Hi -> H + Wv x y < /r*/r*/r - K*/r + M*(r*r).
Proof.
induction f; intros P Q A B A' B' OP OQ E x y r Hx Hy Hr Er Hd'; [discriminate E|].
destruct (okt2_root _ _ _ OP) as (A0&NA&NB&NX). destruct (okt2_root _ _ _ OQ) as (A0'&NA'&NB'&NY). assert (D0 := IZR_lt _ _ HD).
assert (RR : r*r*(IZR D*IZR D) = x*IZR D*(x*IZR D) + y*IZR D*(y*IZR D)) by (rewrite Er; ring). apply IZR_le in A0, A0'.
simpl in E. rewrite NA, NB, NA', NB' in E. revert E. destruct Hx as [X1 X2], Hy as [Y1 Y2].
case_eq (Hi <=? A*A + A'*A')%Z; intros E1. { apply Z.leb_le, IZR_le in E1. rewrite plus_IZR, !mult_IZR in E1. exfalso. nra. }
case_eq (B*B + B'*B' <=? Lo)%Z; intros E2. { apply Z.leb_le, IZR_le in E2. rewrite plus_IZR, !mult_IZR in E2. exfalso. nra. }
case_eq (test2 (root2 P) (root2 Q)); intros E3.
{ intros _. destruct (NX x (conj X1 X2)) as (h&Ax). destruct (NY y (conj Y1 Y2)) as (k&Ay). exact (test2_ok _ _ _ _ _ _ _ Ax Ay Hr Er E3). }
destruct (B'-A' <=? B-A)%Z.
- destruct P as [N|N l q]; intros E; [discriminate E|]. inversion OP as [|? ? C ? ? ? _ _ Ol Or]; subst. revert E. case_eq (rec2 f l Q); intros F1 F2; [|discriminate F2].
  destruct (Rlt_dec (x*IZR D) (IZR C)); [apply (IHf _ _ _ _ _ _ Ol OQ F1)|apply (IHf _ _ _ _ _ _ Or OQ F2)]; try assumption; split; lra.
- destruct Q as [N|N l q]; intros E; [discriminate E|]. inversion OQ as [|? ? C ? ? ? _ _ Ol Or]; subst. revert E. case_eq (rec2 f P l); intros F1 F2; [|discriminate F2].
  destruct (Rlt_dec (y*IZR D) (IZR C)); [apply (IHf _ _ _ _ _ _ OP Ol F1)|apply (IHf _ _ _ _ _ _ OP Or F2)]; try assumption; split; lra.
Qed.

(* the whole quarter plane : cells of side L/D *)
Definition cells (k N : nat) (L : Z) : list tree2 := map (fun i => build2 k (Z.of_nat i*L) ((Z.of_nat i+1)*L)) (seq 0 N).
Definition run2 (f k N : nat) (L : Z) : bool := let c := cells k N L in forallb (fun P => forallb (rec2 f P) c) c.
Lemma cells_ok k N L : (0 < L)%Z -> small L 0 -> forall x, 0 <= x -> x*IZR D < INR N*IZR L -> exists P A B, In P (cells k N L) /\ okt2 A B P /\ inN D A B x.
Proof.
intros HL Sm x Hx. assert (D0 := IZR_lt _ _ HD). assert (L0 := IZR_lt _ _ HL).
assert (K : forall M0, (M0 <= N)%nat -> x*IZR D < INR M0*IZR L -> exists i, (i < N)%nat /\ INR i*IZR L <= x*IZR D < (INR i+1)*IZR L).
{ induction M0; intros I J; [simpl in J; rewrite Rmult_0_l in J; exfalso; assert (0 <= x*IZR D) by (apply Rmult_le_pos; lra); lra|].
  destruct (Rlt_dec (x*IZR D) (INR M0*IZR L)) as [C|C]; [apply IHM0; [lia|exact C]|]. exists M0. split; [lia|]. rewrite S_INR in J. lra. }
intros J. destruct (K N (le_n N) J) as (i&I1&I2). exists (build2 k (Z.of_nat i*L) ((Z.of_nat i+1)*L)), (Z.of_nat i*L)%Z, ((Z.of_nat i+1)*L)%Z. split; [|split].
- apply in_map_iff. exists i. split; [reflexivity|apply in_seq; lia].
- apply build2_ok; try lia. revert Sm. apply Forall_impl. intros [[c a] b] [Ha Hb]. split; nia.
- unfold inN. rewrite !mult_IZR, plus_IZR, <- INR_IZR_INZ. lra.
Qed.
Lemma Wv_abs x y : Wv (Rabs x) (Rabs y) = Wv x y.
Proof.
assert (A : forall a z, cos (a*Rabs z) = cos (a*z)). { intros a z. unfold Rabs. destruct (Rcase_abs z); [|reflexivity]. replace (a*-z) with (-(a*z)) by ring. apply cos_neg. }
unfold Wv. induction wv as [|[[c a] b] l IH]; simpl; [reflexivity|]. rewrite !A, IH. reflexivity.
Qed.
Lemma run2_ok f k N L : (0 < L)%Z -> small L 0 -> run2 f k N L = true -> (Hi <= (Z.of_nat N*L)*(Z.of_nat N*L))%Z -> forall x y r, 0 < r -> r*r = x*x+y*y ->
  IZR Lo < r*r*(IZR D*IZR D) < IZR Hi -> H + Wv x y < /r*/r*/r - K*/r + M*(r*r).
Proof.
intros HL Sm E HH x y r Hr Er J. assert (D0 := IZR_lt _ _ HD). assert (L0 := IZR_lt _ _ HL). apply IZR_le in HH. rewrite !mult_IZR, <- INR_IZR_INZ in HH.
rewrite <- Wv_abs. assert (Er' : r*r = Rabs x*Rabs x + Rabs y*Rabs y) by (rewrite Er; unfold Rabs; destruct (Rcase_abs x), (Rcase_abs y); ring).
assert (Px := Rabs_pos x). assert (Py := Rabs_pos y). assert (N0 : 0 <= INR N) by apply pos_INR.
assert (G : forall u v, 0 <= u -> 0 <= v -> r*r = u*u + v*v -> u*IZR D < INR N*IZR L).
{ intros u v Hu Hv Eu. destruct (Rlt_dec (u*IZR D) (INR N*IZR L)) as [C|C]; [exact C|exfalso]. assert (0 <= INR N*IZR L) by (apply Rmult_le_pos; lra).
  assert (INR N*IZR L*(INR N*IZR L) <= u*IZR D*(u*IZR D)) by (apply Rmult_le_compat; lra). assert (0 <= v*IZR D*(v*IZR D)) by apply Rle_0_sqr.
  assert (r*r*(IZR D*IZR D) = u*IZR D*(u*IZR D) + v*IZR D*(v*IZR D)) by (rewrite Eu; ring). lra. }
destruct (cells_ok k N L HL Sm _ Px (G _ _ Px Py Er')) as (P&A&B&P1&P2&P3). destruct (cells_ok k N L HL Sm _ Py (G _ _ Py Px ltac:(rewrite Er'; ring))) as (Q&A'&B'&Q1&Q2&Q3).
unfold run2 in E. cbv zeta in E. rewrite forallb_forall in E. specialize (E P P1). rewrite forallb_forall in E. specialize (E Q Q1). exact (rec2_ok f P Q _ _ _ _ P2 Q2 E _ _ _ P3 Q3 Hr Er' J).
Qed.
Definition amp : R := fold_right (fun t z => (let '(c,a,b) := t in IZR c/10000) + z) 0 wv.
Hypothesis cpos : Forall (fun t => let '(c,a,b) := t in (0 <= c)%Z) wv.
Lemma Wv_le x y : Wv x y <= amp.
Proof.
unfold Wv, amp. clear - cpos. induction cpos as [|[[c a] b] l C F IH]; simpl; [lra|]. specialize (IH F). apply IZR_le in C. assert (A := COS_bound (IZR a/100*x)). assert (B := COS_bound (IZR b/100*y)).
assert (Q : cos (IZR a/100*x)*cos (IZR b/100*y) <= 1) by nra. assert (IZR c/10000*(cos (IZR a/100*x)*cos (IZR b/100*y)) <= IZR c/10000*1) by (apply Rmult_le_compat_l; lra). lra.
Qed.
End Wav.
