(* The inequality on triangles : data attached to an interval of lengths, kernels on pairs of sides, subdivision. *)
From Coq Require Import Reals ZArith Lra Lia Bool List.
Import ListNotations.
Require Import Taylor.
Open Scope R_scope.
#[global] Arguments I.add : simpl never.
#[global] Arguments I.sub : simpl never.
#[global] Arguments I.mul : simpl never.
#[global] Arguments I.inv : simpl never.
#[global] Arguments I.neg : simpl never.
#[global] Arguments I.abs : simpl never.
#[global] Arguments I.fromZ : simpl never.
#[global] Arguments I.div : simpl never.
#[global] Arguments iz : simpl never.
#[global] Arguments fr : simpl never.
#[global] Arguments i0 : simpl never.

(* functions of one length s, with u = 1/s :  Po l = u p(2u-6/5), p having the integer coefficients l ;  EE = u^2 - s/n *)
Inductive uf := Po (l : list Z) | EE.
Definition term := (Z * Z * uf * uf)%type.   (* (p,q,f,g) stands for (p/q) f(s) g(s') *)
Fixpoint horR (l : list Z) (z : R) : R := match l with nil => 0 | a::l' => IZR a + z*horR l' z end.

Section Cert.
Variable n D : Z.
Hypothesis Hn : (0 < n)%Z.
Hypothesis HD : (0 < D)%Z.
Definition uR (f : uf) (s : R) : R := match f with Po l => /s * horR l (2*/s + -6/5) | EE => /s*/s - /IZR n*s end.
Definition tmR (t : term) (s s' : R) : R := let '(p,q,f,g) := t in IZR p/IZR q * uR f s * uR g s'.
Definition sumK (l : list term) (s s' : R) : R := fold_right (fun t x => tmR t s s' + x) 0 l.
Definition okden (t : term) := let '(p,q,f,g) := t in (0 < q)%Z.

Variable lin : list (Z * Z * uf).       (* pair part, linear terms *)
Variable quad : list term.              (* pair part, products of two functions *)
Variable ps qs : Z.                     (* pair part, coefficient of s^2 *)
Variable kt : list (list term).         (* kernels, for the angles 0, 1, 2, ... *)
Hypothesis Hlin : Forall (fun t => let '(p,q,f) := t in (0 < q)%Z) lin.
Hypothesis Hquad : Forall okden quad.
Hypothesis Hqs : (0 < qs)%Z.
Hypothesis Hkt : Forall (Forall okden) kt.
Definition linR (s : R) := fold_right (fun t x => (let '(p,q,f) := t in IZR p/IZR q * uR f s) + x) 0 lin.
Definition PR (s : R) : R := linR s + sumK quad s s + IZR ps/IZR qs*(s*s).

(* sum of k_m T_m(c) : sumT l c 1, with T_(-1) = c *)
Fixpoint sumT (l : list R) (c p q : R) : R := match l with nil => 0 | k::l' => k*q + sumT l' c q (2*c*q - p) end.
Definition co (s s' o : R) := (s*s + s'*s' - o*o)*(/s*/s')*(1/2).
Definition VR (s s' o : R) : R := sumT (map (fun l => sumK l s s') kt) (co s s' o) (co s s' o) 1.
Definition EX (x y z : R) : R := PR x + PR y + PR z - VR x y z - VR y z x - VR x z y.

(* ---- one variable *)
Fixpoint horU (l : list Z) (z : U) : U := match l with nil => ucst i0 | a::l' => match l' with nil => ucst (iz a) | _ => uaddc (iz a) (umul z (horU l' z)) end end.
Lemma relU_hor h z zu l : -1 <= h <= 1 -> relU h z zu -> relU h (horR l z) (horU l zu).
Proof.
intros H Z. induction l as [|a l IH]; [apply relU_cst; exact h0|]. simpl. destruct l as [|b l].
- simpl. replace (IZR a + z*0) with (IZR a) by ring. apply relU_cst, has_Z.
- apply relU_addc; [apply has_Z|]. apply relU_mul; assumption.
Qed.
Definition ufU (f : uf) (s u z : U) : U := match f with Po l => umul u (horU l z) | EE => usub (umul u u) (uscl (I.inv pr (iz n)) s) end.
Lemma Dpos z : (0 < z)%Z -> IZR z <> 0. Proof. intros H. apply IZR_lt in H. lra. Qed.
Lemma relU_uf h f s us uu uz : -1 <= h <= 1 -> relU h s us -> relU h (/s) uu -> relU h (2*/s + -6/5) uz -> relU h (uR f s) (ufU f us uu uz).
Proof.
intros H S' U' Z. destruct f as [l|]; simpl.
- apply relU_mul; [exact H|exact U'|now apply relU_hor].
- apply relU_sub; [now apply relU_mul|]. apply relU_scl; [apply has_inv; [now apply Dpos|apply has_Z]|exact S'].
Qed.

Record node := mkN { nA : Z; nB : Z; nm : I.type; nw : I.type; nx : U; ny : U; nu : U; np : U; nl : list (list U); nr : list (list U) }.
Fixpoint usum (l : list U) : U := match l with nil => ucst i0 | x::l' => uadd x (usum l') end.
Definition mknode (A B : Z) : node :=
  let m := fr (A+B) (2*D) in let w := fr (B-A) (2*D) in let s := usd m w in let u := uinv m w in
  let z := uadd (uscl (iz 2) u) (ucst (fr (-6) 5)) in let x := umul s s in let g f := ufU f s u z in
  mkN A B m w x (uscl (iz (-1)) x) u
    (uadd (uadd (usum (map (fun t => let '(p,q,f) := t in uscl (fr p q) (g f)) lin)) (usum (map (fun t => let '(p,q,f,f') := t in umul (uscl (fr p q) (g f)) (g f')) quad))) (uscl (fr ps qs) x))
    (map (map (fun t : term => let '(p,q,f,f') := t in uscl (fr p q) (g f))) kt)
    (map (map (fun t : term => let '(p,q,f,f') := t in g f')) kt).
Definition lef (s : R) (t : term) := let '(p,q,f,f') := t in IZR p/IZR q*uR f s.
Definition rig (s : R) (t : term) := let '(p,q,f,f') := t in uR f' s.
Definition atN (N : node) (s h : R) : Prop :=
  -1 <= h <= 1 /\ (exists m w, has (nm N) m /\ has (nw N) w /\ 0 < w /\ s = m + w*h) /\ relU h (s*s) (nx N) /\ relU h (-(s*s)) (ny N) /\ relU h (/s) (nu N) /\ relU h (PR s) (np N) /\
  Forall2 (Forall2 (fun t u => relU h (lef s t) u)) kt (nl N) /\ Forall2 (Forall2 (fun t u => relU h (rig s t) u)) kt (nr N).
Definition inN (A B : Z) (s : R) := IZR A <= s*IZR D < IZR B.
Definition okN (A B : Z) (N : node) : Prop := nA N = A /\ nB N = B /\ forall s, inN A B s -> exists h, atN N s h.

Lemma Forall2_map (X Y : Type) (P : X -> Y -> Prop) (Q : X -> Prop) (f : X -> Y) l : Forall Q l -> (forall x, Q x -> P x (f x)) -> Forall2 P l (map f l).
Proof. intros H K. induction H; simpl; constructor; auto. Qed.
Lemma mknode_ok A B : (0 < A)%Z -> (A < B)%Z -> okN A B (mknode A B).
Proof.
intros HA HB. split; [reflexivity|split; [reflexivity|]]. intros s (S1&S2).
assert (A0 := IZR_lt _ _ HA). assert (B0 := IZR_lt _ _ HB). assert (D0 := IZR_lt _ _ HD).
assert (Sp : 0 < s) by (apply (Rmult_lt_reg_r (IZR D)); [exact D0|lra]).
set (m := IZR (A+B)/IZR (2*D)). set (w := IZR (B-A)/IZR (2*D)).
assert (D2 : IZR (2*D) = 2*IZR D) by (rewrite mult_IZR; reflexivity). assert (D2' : IZR (2*D) <> 0) by lra.
assert (M0 : m = (IZR A+IZR B)/(2*IZR D)) by (unfold m; rewrite D2, plus_IZR; reflexivity).
assert (W0 : w = (IZR B-IZR A)/(2*IZR D)) by (unfold w; rewrite D2, minus_IZR; reflexivity).
assert (Mp : 0 < m) by (rewrite M0; apply Rdiv_lt_0_compat; lra). assert (Wp : 0 < w) by (rewrite W0; apply Rdiv_lt_0_compat; lra).
set (h := (s-m)/w). assert (E : s = m+w*h) by (unfold h; field; lra).
assert (Hh : -1 <= h <= 1).
{ assert (F1 : m + w = IZR B/IZR D) by (rewrite M0, W0; field; lra). assert (F2 : m - w = IZR A/IZR D) by (rewrite M0, W0; field; lra).
  assert (G1 : s <= m+w) by (rewrite F1; apply (Rmult_le_reg_r (IZR D)); [lra|]; unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra; lra).
  assert (G2 : m-w <= s) by (rewrite F2; apply (Rmult_le_reg_r (IZR D)); [lra|]; unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra; lra).
  split; apply (Rmult_le_reg_l w); try exact Wp; rewrite E in G1, G2; lra. }
assert (Im : has (fr (A+B) (2*D)) m) by (apply has_fr; exact D2'). assert (Iw : has (fr (B-A) (2*D)) w) by (apply has_fr; exact D2').
assert (Us : relU h s (usd (fr (A+B) (2*D)) (fr (B-A) (2*D)))) by (rewrite E at 1; now apply relU_sd).
assert (Uu : relU h (/s) (uinv (fr (A+B) (2*D)) (fr (B-A) (2*D)))) by (rewrite E at 1; apply relU_inv; try assumption; [lra|rewrite <- E; lra]).
assert (Uz : relU h (2*/s + -6/5) (uadd (uscl (iz 2) (uinv (fr (A+B) (2*D)) (fr (B-A) (2*D)))) (ucst (fr (-6) 5)))).
{ apply relU_add; [apply relU_scl; [exact (has_Z 2)|exact Uu]|apply relU_cst]. apply (has_fr (-6) 5). lra. }
assert (Uf : forall f, relU h (uR f s) (ufU f (usd (fr (A+B) (2*D)) (fr (B-A) (2*D))) (uinv (fr (A+B) (2*D)) (fr (B-A) (2*D))) (uadd (uscl (iz 2) (uinv (fr (A+B) (2*D)) (fr (B-A) (2*D)))) (ucst (fr (-6) 5))))) by (intros; now apply relU_uf).
assert (Ux : relU h (s*s) (umul (usd (fr (A+B) (2*D)) (fr (B-A) (2*D))) (usd (fr (A+B) (2*D)) (fr (B-A) (2*D))))) by now apply relU_mul.
exists h. unfold mknode; cbv zeta. split; [exact Hh|]. cbn [nm nw nx ny nu np nl nr]. split; [exists m, w; auto|]. split; [exact Ux|]. split; [|split; [exact Uu|split; [|split]]].
- replace (-(s*s)) with (IZR (-1)*(s*s)) by (simpl; ring). apply relU_scl; [apply has_Z|exact Ux].
- unfold PR. apply relU_add; [apply relU_add|].
  + unfold linR. clear - Hlin Uf. induction Hlin as [|[[p q] f] l Hq Hl IH]; simpl; [apply relU_cst; exact h0|]. apply relU_add; [|exact (IH Hl)]. apply relU_scl; [apply has_fr; now apply Dpos|apply Uf].
  + unfold sumK. clear - Hquad Uf Hh. induction Hquad as [|[[[p q] f] f'] l Hq Hl IH]; simpl; [apply relU_cst; exact h0|]. apply relU_add; [|exact (IH Hl)]. apply relU_mul; [exact Hh| |apply Uf]. apply relU_scl; [apply has_fr; now apply Dpos|apply Uf].
  + apply relU_scl; [apply has_fr; now apply Dpos|exact Ux].
- apply Forall2_map with (Q := Forall okden); [exact Hkt|]. intros l Hl. apply Forall2_map with (Q := okden); [exact Hl|]. intros [[[p q] f] f'] Hq. apply relU_scl; [apply has_fr; now apply Dpos|apply Uf].
- apply Forall2_map with (Q := Forall okden); [exact Hkt|]. intros l Hl. apply Forall2_map with (Q := okden); [exact Hl|]. intros [[[p q] f] f'] Hq. apply Uf.
Qed.

(* ---- kernels *)
Fixpoint ker1 (l r : list U) : B := match l, r with x::l', y::r' => match l' with nil => bprod x y | _ => badd (bprod x y) (ker1 l' r') end | _, _ => bzero end.
Fixpoint ker2 (l r : list (list U)) : list B := match l, r with x::l', y::r' => ker1 x y :: ker2 l' r' | _, _ => nil end.
Definition ker (N M : node) : B * list B := (bprod (nu N) (nu M), ker2 (nl N) (nr M)).
Lemma ker1_ok h k s s' l : -1 <= h <= 1 -> -1 <= k <= 1 -> forall a b, Forall2 (fun t u => relU h (lef s t) u) l a -> Forall2 (fun t u => relU k (rig s' t) u) l b -> relB h k (sumK l s s') (ker1 a b).
Proof.
intros H K. induction l as [|t l IH]; intros a b A B; inversion A as [|t1 x l1 a' A1 A2]; inversion B as [|t2 y l2 b' B1 B2]; subst; [apply relB_zero|].
assert (P : relB h k (tmR t s s') (bprod x y)).
{ replace (tmR t s s') with (lef s t*rig s' t) by (destruct t as [[[p q] f] g]; reflexivity). apply relB_prod; assumption. }
simpl. destruct a' as [|x' a'].
- inversion A2; subst. simpl. replace (tmR t s s' + 0) with (tmR t s s') by ring. exact P.
- apply relB_add; [exact P|apply IH; assumption].
Qed.
Lemma ker2_ok h k s s' : -1 <= h <= 1 -> -1 <= k <= 1 -> forall kk a b, Forall2 (Forall2 (fun t u => relU h (lef s t) u)) kk a -> Forall2 (Forall2 (fun t u => relU k (rig s' t) u)) kk b ->
  Forall2 (fun l b => relB h k (sumK l s s') b) kk (ker2 a b).
Proof.
intros H K. induction kk as [|t l IH]; intros a b A B; inversion A; inversion B; subst; simpl; constructor; [now apply ker1_ok|now apply IH].
Qed.

(* ---- three variables *)
Fixpoint clT (e : B -> T) (lx qx : I.type) (c2 : T) (l : list B) : T * T := match l with
  | nil => (tcst i0, tcst i0)
  | k::l' => match l' with nil => (e k, tcst i0) | _ => let (y1,y2) := clT e lx qx c2 l' in (tadd (tsub (tmulg lx qx c2 y1) y2) (e k), y1) end end.
Definition vT (e : B -> T) (x2 : T) (K : B * list B) : T :=
  let c2 := tmul x2 (e (fst K)) in let (y0,y1) := clT e (tl_ c2) (tq_ c2) c2 (snd K) in tsub y0 (tmul (tscl (fr 1 2) c2) y1).
Section At.
Variables h k l : R.
Hypothesis (H : -1 <= h <= 1) (K : -1 <= k <= 1) (L : -1 <= l <= 1).
Lemma clT_ok e c c2 (Rb : R -> B -> Prop) : (forall x b, Rb x b -> relT h k l x (e b)) -> relT h k l (2*c) c2 -> forall ks bs, Forall2 Rb ks bs ->
  exists y0 y1, relT h k l y0 (fst (clT e (tl_ c2) (tq_ c2) c2 bs)) /\ relT h k l y1 (snd (clT e (tl_ c2) (tq_ c2) c2 bs)) /\ forall p q, sumT ks c p q = y0*q - y1*p.
Proof.
intros He C ks bs F. induction F as [|x b ks bs Hx F IH].
- exists 0, 0. simpl. split; [|split]; try (apply relT_cst; exact h0). intros; ring.
- destruct IH as (y0&y1&Y0&Y1&E). simpl. destruct bs as [|b' bs].
  + inversion F; subst. exists x, 0. simpl. split; [now apply He|split; [apply relT_cst; exact h0|intros; ring]].
  + destruct (clT e (tl_ c2) (tq_ c2) c2 (b'::bs)) as [z0 z1]. simpl in Y0, Y1. exists (2*c*y0 - y1 + x), y0. simpl. split; [|split; [exact Y0|intros p q; rewrite E; ring]].
    apply relT_add; [apply relT_sub; [exact (relT_mul h k l H K L _ _ _ _ C Y0)|exact Y1]|now apply He].
Qed.
Lemma vT_ok e (Rb : R -> B -> Prop) ks X x2 uu uB bs : (forall x b, Rb x b -> relT h k l x (e b)) -> relT h k l X x2 -> Rb uu uB -> Forall2 Rb ks bs ->
  let c := X*uu*(1/2) in relT h k l (sumT ks c c 1) (vT e x2 (uB,bs)).
Proof.
intros He HX Hu F c. unfold vT. cbv [fst snd]. set (c2 := tmul x2 (e uB)).
assert (C : relT h k l (2*c) c2) by (replace (2*c) with (X*uu) by (unfold c; field); apply relT_mul; auto).
destruct (clT_ok e c c2 Rb He C ks bs F) as (y0&y1&Y0&Y1&E). destruct (clT e (tl_ c2) (tq_ c2) c2 bs) as [z0 z1]. simpl in Y0, Y1.
rewrite E. replace (y0*1 - y1*c) with (y0 - (1/2*(2*c))*y1) by field. apply relT_sub; [exact Y0|]. apply relT_mul; auto. apply relT_scl; [apply (has_fr 1 2); lra|exact C].
Qed.
End At.

Definition total (N0 N1 N2 : node) (K01 K12 K02 : B * list B) : T :=
  tsub (tsub (tsub (tu3 (np N0) (np N1) (np N2)) (vT e01 (tu3 (nx N0) (nx N1) (ny N2)) K01)) (vT e12 (tu3 (ny N0) (nx N1) (nx N2)) K12)) (vT e02 (tu3 (nx N0) (ny N1) (nx N2)) K02).
Definition test (tg : I.type) (N0 N1 N2 : node) (K01 K12 K02 : B * list B) : bool :=
  let f := tsub (total N0 N1 N2 K01 K12 K02) (tcst tg) in
  if tpos f then true else if ineg0 (t3 f) then tpos (tneg3 (nm N0 [+] nm N1 [-] nm N2) (nw N0) (nw N1) (nw N2) f) else false.

Lemma Forall2_weak (X Y : Type) (P Q : X -> Y -> Prop) l m : (forall x y, P x y -> Q x y) -> Forall2 P l m -> Forall2 Q l m.
Proof. intros H F. induction F; constructor; auto. Qed.
Lemma Forall2_mapl (X Y Z : Type) (P : Z -> Y -> Prop) (f : X -> Z) l m : Forall2 (fun x y => P (f x) y) l m -> Forall2 P (map f l) m.
Proof. intros F. induction F; simpl; constructor; auto. Qed.
Lemma test_ok tg g N0 N1 N2 x y z h k l : has tg g -> atN N0 x h -> atN N1 y k -> atN N2 z l -> z <= x + y ->
  test tg N0 N1 N2 (ker N0 N1) (ker N1 N2) (ker N0 N2) = true -> g < EX x y z.
Proof.
intros G (H&(m0&w0&M0&W0&P0&E0)&X0&Y0&U0&Q0&L0&R0) (K&(m1&w1&M1&W1&P1&E1)&X1&Y1&U1&Q1&L1&R1) (L&(m2&w2&M2&W2&P2&E2)&X2&Y2&U2&Q2&L2&R2) Tr.
assert (F : relT h k l (EX x y z - g) (tsub (total N0 N1 N2 (ker N0 N1) (ker N1 N2) (ker N0 N2)) (tcst tg))).
{ apply relT_sub; [|now apply relT_cst]. unfold EX, total. apply relT_sub; [apply relT_sub; [apply relT_sub|]|].
  - apply relT_u3; assumption.
  - apply (vT_ok h k l H K L e01 (relB h k) _ (x*x+y*y-z*z) _ (/x*/y)); [intros; now apply relT_01| | |].
    + replace (x*x+y*y-z*z) with (x*x+y*y+-(z*z)) by ring. apply relT_u3; assumption.
    + now apply relB_prod.
    + apply Forall2_mapl. now apply ker2_ok.
  - apply (vT_ok h k l H K L e12 (relB k l) _ (y*y+z*z-x*x) _ (/y*/z)); [intros; now apply relT_12| | |].
    + replace (y*y+z*z-x*x) with (-(x*x)+y*y+z*z) by ring. apply relT_u3; assumption.
    + now apply relB_prod.
    + apply Forall2_mapl. now apply ker2_ok.
  - apply (vT_ok h k l H K L e02 (relB h l) _ (x*x+z*z-y*y) _ (/x*/z)); [intros; now apply relT_02| | |].
    + replace (x*x+z*z-y*y) with (x*x+-(y*y)+z*z) by ring. apply relT_u3; assumption.
    + now apply relB_prod.
    + apply Forall2_mapl. now apply ker2_ok. }
unfold test. set (f := tsub _ _) in *. cbv zeta. case_eq (tpos f); intros T0 _T; [assert (0 < EX x y z - g) by exact (tpos_ok h k l H K L _ _ T0 F); lra|].
revert _T. case_eq (ineg0 (t3 f)); intros T1 T2; [|discriminate T2].
assert (0 < EX x y z - g); [|lra]. apply (tneg3_ok h k l H K L _ f _ (m0+m1-m2) _ _ _ w0 w1 w2 (has_sub _ _ _ _ (has_add _ _ _ _ M0 M1) M2) W0 W1 W2 P2); try assumption. rewrite E0, E1, E2 in Tr. lra.
Qed.

(* ---- subdivision *)
Inductive tree := Lf (N : node) | Nd (N : node) (l r : tree).
Definition root t := match t with Lf N => N | Nd N _ _ => N end.
Inductive okt : Z -> Z -> tree -> Prop :=
  | okL A B N : okN A B N -> okt A B (Lf N)
  | okD A B C N l r : okN A B N -> okt A C l -> okt C B r -> okt A B (Nd N l r).
Lemma okt_root A B t : okt A B t -> okN A B (root t). Proof. intros []; assumption. Qed.
Fixpoint build (k : nat) (A B : Z) : tree := let N := mknode A B in match k with O => Lf N | S k' => let C := ((A+B)/2)%Z in if ((A <? C) && (C <? B))%Z then Nd N (build k' A C) (build k' C B) else Lf N end.
Lemma build_ok k : forall A B, (0 < A)%Z -> (A < B)%Z -> okt A B (build k A B).
Proof.
induction k; intros A B HA HB; simpl; [constructor; now apply mknode_ok|]. set (C := ((A+B)/2)%Z).
case_eq ((A <? C)%Z && (C <? B)%Z); intros E; [|constructor; now apply mknode_ok]. apply andb_prop in E. destruct E as [E1 E2]. apply Z.ltb_lt in E1, E2.
apply okD with C; [now apply mknode_ok|apply IHk; lia|apply IHk; lia].
Qed.
Fixpoint rec (f : nat) (tg : I.type) (X Y Z : tree) (K01 K12 K02 : B * list B) {struct f} : bool := match f with O => false | S f =>
  let x := root X in let y := root Y in let z := root Z in
  if (nB y <=? nA x)%Z then true else if (nB z <=? nA y)%Z then true else if (nB x + nB y <=? nA z)%Z then true else
  if test tg x y z K01 K12 K02 then true else
  let wx := (nB x - nA x)%Z in let wy := (nB y - nA y)%Z in let wz := (nB z - nA z)%Z in
  if (if (wy <=? wx)%Z then (wz <=? wx)%Z else false) then
    match X with Lf _ => false | Nd _ l r => if rec f tg l Y Z (ker (root l) y) K12 (ker (root l) z) then rec f tg r Y Z (ker (root r) y) K12 (ker (root r) z) else false end
  else if (wz <=? wy)%Z then
    match Y with Lf _ => false | Nd _ l r => if rec f tg X l Z (ker x (root l)) (ker (root l) z) K02 then rec f tg X r Z (ker x (root r)) (ker (root r) z) K02 else false end
  else
    match Z with Lf _ => false | Nd _ l r => if rec f tg X Y l K01 (ker y (root l)) (ker x (root l)) then rec f tg X Y r K01 (ker y (root r)) (ker x (root r)) else false end
  end.
Lemma rec_ok tg g : has tg g -> forall f X Y Z A B A' B' A'' B'', okt A B X -> okt A' B' Y -> okt A'' B'' Z ->
  rec f tg X Y Z (ker (root X) (root Y)) (ker (root Y) (root Z)) (ker (root X) (root Z)) = true ->
  forall x y z, inN A B x -> inN A' B' y -> inN A'' B'' z -> x <= y -> y <= z -> z <= x + y -> g < EX x y z.
Proof.
intros G. induction f; intros X Y Z A B A' B' A'' B'' OX OY OZ E x y z Hx Hy Hz XY YZ XYZ; [discriminate E|].
destruct (okt_root _ _ _ OX) as (NA&NB&NX). destruct (okt_root _ _ _ OY) as (NA'&NB'&NY). destruct (okt_root _ _ _ OZ) as (NA''&NB''&NZ).
assert (D0 := IZR_lt _ _ HD). assert (XY' : x*IZR D <= y*IZR D) by (apply Rmult_le_compat_r; lra). assert (YZ' : y*IZR D <= z*IZR D) by (apply Rmult_le_compat_r; lra).
assert (XYZ' : z*IZR D <= x*IZR D + y*IZR D) by (rewrite <- Rmult_plus_distr_r; apply Rmult_le_compat_r; lra).
simpl in E. rewrite NA, NB, NA', NB', NA'', NB'' in E. revert E.
case_eq (B' <=? A)%Z; intros E1. { apply Z.leb_le, IZR_le in E1. destruct Hx, Hy. lra. }
case_eq (B'' <=? A')%Z; intros E2. { apply Z.leb_le, IZR_le in E2. destruct Hz, Hy. lra. }
case_eq (B + B' <=? A'')%Z; intros E3. { apply Z.leb_le, IZR_le in E3. rewrite plus_IZR in E3. destruct Hx, Hy, Hz. lra. }
case_eq (test tg (root X) (root Y) (root Z) (ker (root X) (root Y)) (ker (root Y) (root Z)) (ker (root X) (root Z))); intros E4.
{ intros _. destruct (NX _ Hx) as (h&Ax). destruct (NY _ Hy) as (k&Ay). destruct (NZ _ Hz) as (l&Az). exact (test_ok tg g _ _ _ _ _ _ _ _ _ G Ax Ay Az XYZ E4). }
destruct (if (B'-A' <=? B-A)%Z then (B''-A'' <=? B-A)%Z else false); [|destruct (B''-A'' <=? B'-A')%Z].
- destruct X as [N|N l r]; intros E; [discriminate E|]. inversion OX as [|? ? C ? ? ? _ Ol Or]; subst.
  simpl root in E at 2 5. revert E. case_eq (rec f tg l Y Z (ker (root l) (root Y)) (ker (root Y) (root Z)) (ker (root l) (root Z))); intros F1 F2; [|discriminate F2].
  destruct (Rlt_dec (x*IZR D) (IZR C)); [apply (IHf _ _ _ _ _ _ _ _ _ Ol OY OZ F1); try assumption; destruct Hx; split; lra|apply (IHf _ _ _ _ _ _ _ _ _ Or OY OZ F2); try assumption; destruct Hx; split; lra].
- destruct Y as [N|N l r]; intros E; [discriminate E|]. inversion OY as [|? ? C ? ? ? _ Ol Or]; subst.
  revert E. case_eq (rec f tg X l Z (ker (root X) (root l)) (ker (root l) (root Z)) (ker (root X) (root Z))); intros F1 F2; [|discriminate F2].
  destruct (Rlt_dec (y*IZR D) (IZR C)); [apply (IHf _ _ _ _ _ _ _ _ _ OX Ol OZ F1); try assumption; destruct Hy; split; lra|apply (IHf _ _ _ _ _ _ _ _ _ OX Or OZ F2); try assumption; destruct Hy; split; lra].
- destruct Z as [N|N l r]; intros E; [discriminate E|]. inversion OZ as [|? ? C ? ? ? _ Ol Or]; subst.
  revert E. case_eq (rec f tg X Y l (ker (root X) (root Y)) (ker (root Y) (root l)) (ker (root X) (root l))); intros F1 F2; [|discriminate F2].
  destruct (Rlt_dec (z*IZR D) (IZR C)); [apply (IHf _ _ _ _ _ _ _ _ _ OX OY Ol F1); try assumption; destruct Hz; split; lra|apply (IHf _ _ _ _ _ _ _ _ _ OX OY Or F2); try assumption; destruct Hz; split; lra].
Qed.
Definition run (f : nat) (tg : I.type) (X Y Z : tree) : bool := rec f tg X Y Z (ker (root X) (root Y)) (ker (root Y) (root Z)) (ker (root X) (root Z)).
Lemma run_ok tg g f X Y Z A B A' B' A'' B'' : has tg g -> okt A B X -> okt A' B' Y -> okt A'' B'' Z -> run f tg X Y Z = true ->
  forall x y z, inN A B x -> inN A' B' y -> inN A'' B'' z -> x <= y -> y <= z -> z <= x + y -> g < EX x y z.
Proof. intros G OX OY OZ E. exact (rec_ok tg g G f X Y Z A B A' B' A'' B'' OX OY OZ E). Qed.
End Cert.
