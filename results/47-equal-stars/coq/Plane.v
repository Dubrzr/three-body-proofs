(* n points of the plane : angles, and the sum of the triangle function over all triples. *)
From Coq Require Import Reals ZArith Lra Lia Arith Bool List.
Import ListNotations.
Require Import Taylor Tri Sums.
Open Scope R_scope.

Fixpoint pw (m : nat) (a b : R) : R * R := match m with O => (1,0) | S m => let (u,v) := pw m a b in (u*a - v*b, u*b + v*a) end.
Lemma pw_norm m a b : a*a + b*b = 1 -> fst (pw m a b)*fst (pw m a b) + snd (pw m a b)*snd (pw m a b) = 1.
Proof.
intros H. induction m; simpl; [ring|]. destruct (pw m a b) as [u v]. simpl in *. replace ((u*a-v*b)*(u*a-v*b)+(u*b+v*a)*(u*b+v*a)) with ((u*u+v*v)*(a*a+b*b)) by ring. rewrite IHm, H. ring.
Qed.
Lemma pw_rec m a b a' b' : a*a + b*b = 1 -> a'*a' + b'*b' = 1 -> let c k := fst (pw k a b)*fst (pw k a' b') + snd (pw k a b)*snd (pw k a' b') in
  c (S (S m)) = 2*c 1%nat*c (S m) - c m.
Proof.
intros H H' c. unfold c. simpl. destruct (pw m a b) as [u v]. destruct (pw m a' b') as [u' v']. simpl.
replace (u*u'+v*v') with ((u*u'+v*v')*(a*a+b*b)*(a'*a'+b'*b')) by (rewrite H, H'; ring). ring.
Qed.

Section Pts.
Variable n : nat.
Variables X Y : nat -> R.
Definition r2 (i j : nat) : R := (X j - X i)*(X j - X i) + (Y j - Y i)*(Y j - Y i).
Definition r (i j : nat) : R := sqrt (r2 i j).
Hypothesis distinct : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < r2 i j.
Lemma r2_sym i j : r2 i j = r2 j i. Proof. unfold r2. ring. Qed.
Lemma r_sym i j : r i j = r j i. Proof. unfold r. now rewrite r2_sym. Qed.
Lemma r_pos i j : (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < r i j. Proof. intros. now apply sqrt_lt_R0, distinct. Qed.
Lemma r_sq i j : r i j * r i j = r2 i j.
Proof. apply sqrt_sqrt. unfold r2. assert (A := Rle_0_sqr (X j - X i)). assert (B := Rle_0_sqr (Y j - Y i)). unfold Rsqr in *. lra. Qed.
Definition re (m i j : nat) : R := fst (pw m ((X j - X i)*/r i j) ((Y j - Y i)*/r i j)).
Definition im (m i j : nat) : R := snd (pw m ((X j - X i)*/r i j) ((Y j - Y i)*/r i j)).
Definition C (m i j l : nat) : R := re m i j*re m i l + im m i j*im m i l.
Lemma unit i j : (i < n)%nat -> (j < n)%nat -> i <> j -> (X j - X i)*/r i j*((X j - X i)*/r i j) + (Y j - Y i)*/r i j*((Y j - Y i)*/r i j) = 1.
Proof. intros H K N. assert (P := r_pos _ _ H K N). replace (_ + _) with (r2 i j*/r i j*/r i j) by (unfold r2; ring). rewrite <- r_sq. field. lra. Qed.
Lemma C_rec m i j l : (i < n)%nat -> (j < n)%nat -> (l < n)%nat -> i <> j -> i <> l -> C (S (S m)) i j l = 2*C 1 i j l*C (S m) i j l - C m i j l.
Proof. intros. apply pw_rec; now apply unit. Qed.
Lemma C_0 i j l : C 0 i j l = 1. Proof. unfold C, re, im. simpl. ring. Qed.
Lemma C_1 i j l : (i < n)%nat -> (j < n)%nat -> (l < n)%nat -> i <> j -> i <> l -> C 1 i j l = co (r i j) (r i l) (r j l).
Proof.
intros Hi Hj Hl N M. unfold C, re, im, co. simpl. rewrite !r_sq. assert (P := r_pos _ _ Hi Hj N). assert (Q := r_pos _ _ Hi Hl M). unfold r2 at 1 2 3. field. lra.
Qed.
Lemma re_im m i j : (i < n)%nat -> (j < n)%nat -> i <> j -> re m i j*re m i j + im m i j*im m i j = 1.
Proof. intros. now apply pw_norm, unit. Qed.

Variable nb : Z.
Notation uR := (uR nb). Notation sumK := (sumK nb).
Fixpoint WT (kt : list (list term)) (m i j l : nat) : R := match kt with nil => 0 | t::kt' => sumK t (r i j) (r i l)*C m i j l + WT kt' (S m) i j l end.
Lemma sumT_WT i j l : (i < n)%nat -> (j < n)%nat -> (l < n)%nat -> i <> j -> i <> l -> forall kt m,
  sumT (map (fun t => sumK t (r i j) (r i l)) kt) (C 1 i j l) (C m i j l) (C (S m) i j l) = WT kt (S m) i j l.
Proof.
intros Hi Hj Hl N M. induction kt as [|t kt IH]; intros m; [reflexivity|]. simpl map. cbn [sumT WT]. rewrite <- C_rec by assumption. now rewrite IH.
Qed.
Lemma VR_WT kt i j l : (i < n)%nat -> (j < n)%nat -> (l < n)%nat -> i <> j -> i <> l -> VR nb kt (r i j) (r i l) (r j l) = WT kt 0 i j l.
Proof.
intros Hi Hj Hl N M. unfold VR. rewrite <- C_1 by assumption. destruct kt as [|t kt]; [reflexivity|]. simpl map. cbn [sumT WT]. rewrite C_0.
rewrite <- (sumT_WT i j l Hi Hj Hl N M kt 0), C_0. do 2 f_equal; ring.
Qed.

Definition Phi (m : nat) (f g : uf) : R := sm n (fun i =>
  sm n (fun j => od i j (uR f (r i j)*re m i j))*sm n (fun j => od i j (uR g (r i j)*re m i j)) + sm n (fun j => od i j (uR f (r i j)*im m i j))*sm n (fun j => od i j (uR g (r i j)*im m i j))).
Definition Dd (f g : uf) : R := s2 n (fun i j => uR f (r i j)*uR g (r i j)).
Definition D1 (f : uf) : R := s2 n (fun i j => uR f (r i j)).
Definition Ds : R := s2 n (fun i j => r i j*r i j).
Lemma s3_term m f g : s3 n (fun i j l => uR f (r i j)*uR g (r i l)*C m i j l) = Phi m f g - Dd f g.
Proof.
rewrite (s3_ext n _ (fun i j l => uR f (r i j)*re m i j*(uR g (r i l)*re m i l) + uR f (r i j)*im m i j*(uR g (r i l)*im m i l))) by (intros; unfold C; ring).
rewrite s3_add, (s3_prod n (fun i j => uR f (r i j)*re m i j) (fun i l => uR g (r i l)*re m i l)), (s3_prod n (fun i j => uR f (r i j)*im m i j) (fun i l => uR g (r i l)*im m i l)).
unfold Phi, Dd. rewrite sm_add.
assert (E : s2 n (fun i j => uR f (r i j)*uR g (r i j)) = s2 n (fun i j => uR f (r i j)*re m i j*(uR g (r i j)*re m i j)) + s2 n (fun i j => uR f (r i j)*im m i j*(uR g (r i j)*im m i j))).
{ rewrite <- s2_add. apply s2_ext; intros i j Hi Hj N. replace (_ + _) with (uR f (r i j)*uR g (r i j)*(re m i j*re m i j+im m i j*im m i j)) by ring. rewrite re_im by assumption. ring. }
rewrite E. ring.
Qed.
Definition wK (m : nat) (l : list term) : R := fold_right (fun t x => (let '(p,q,f,g) := t in IZR p/IZR q*(Phi m f g - Dd f g)) + x) 0 l.
Fixpoint WS (kt : list (list term)) (m : nat) : R := match kt with nil => 0 | t::kt' => wK m t + WS kt' (S m) end.
Lemma s3_wK m l : s3 n (fun i j k => sumK l (r i j) (r i k)*C m i j k) = wK m l.
Proof.
induction l as [|[[[p q] f] g] l IH]; simpl.
- rewrite (s3_ext n _ (fun _ _ _ => 0)) by (intros; unfold sumK; simpl; ring). rewrite s3_cst. ring.
- rewrite (s3_ext n _ (fun i j k => IZR p/IZR q*(uR f (r i j)*uR g (r i k)*C m i j k) + sumK l (r i j) (r i k)*C m i j k)) by (intros; unfold sumK; simpl; ring).
  rewrite s3_add, s3_scl, s3_term, IH. reflexivity.
Qed.
Lemma s3_WT kt : forall m, s3 n (WT kt m) = WS kt m.
Proof.
induction kt as [|t kt IH]; intros m; simpl; [rewrite (s3_cst n 0); ring|].
rewrite (s3_add n (fun i j l => sumK t (r i j) (r i l)*C m i j l) (WT kt (S m))), s3_wK, IH. reflexivity.
Qed.

Variable lin : list (Z * Z * uf). Variable quad : list term. Variables ps qs : Z. Variable kt : list (list term).
Notation PR := (PR nb lin quad ps qs). Notation EX := (EX nb lin quad ps qs kt).
Definition wL : R := fold_right (fun t x => (let '(p,q,f) := t in IZR p/IZR q*D1 f) + x) 0 lin.
Definition wQ : R := fold_right (fun t x => (let '(p,q,f,g) := t in IZR p/IZR q*Dd f g) + x) 0 quad.
Lemma s2_PR : s2 n (fun i j => PR (r i j)) = wL + wQ + IZR ps/IZR qs*Ds.
Proof.
unfold PR. rewrite s2_add, s2_add, (s2_scl n (IZR ps/IZR qs) (fun i j => r i j*r i j)). fold Ds. f_equal. f_equal.
- unfold wL, linR. induction lin as [|[[p q] f] l IH]; simpl; [rewrite s2_cst; ring|]. rewrite s2_add, s2_scl, IH. reflexivity.
- unfold wQ. induction quad as [|[[[p q] f] g] l IH]; simpl; [unfold sumK; simpl; rewrite s2_cst; ring|].
  rewrite (s2_ext n _ (fun i j => IZR p/IZR q*(uR f (r i j)*uR g (r i j)) + sumK l (r i j) (r i j))) by (intros; unfold sumK; simpl; ring). rewrite s2_add, s2_scl, IH. reflexivity.
Qed.
Lemma s3_EX : s3 n (fun i j l => EX (r i j) (r j l) (r i l)) = 3*((INR n - 2)*(wL + wQ + IZR ps/IZR qs*Ds) - WS kt 0).
Proof.
rewrite (s3_ext n _ (fun i j l => (PR (r i j) + PR (r j l) + PR (r i l)) + (-1)*((WT kt 0 j i l + WT kt 0 l j i) + WT kt 0 i j l))).
2:{ intros i j l Hi Hj Hl N M O. unfold EX. rewrite <- !VR_WT by auto. rewrite (r_sym j i), (r_sym l i), (r_sym l j). ring. }
rewrite s3_add, s3_scl, !s3_add.
assert (P1 : s3 n (fun i j _ => PR (r i j)) = (INR n - 2)*s2 n (fun i j => PR (r i j))) by exact (s3_two n (fun i j => PR (r i j))).
assert (P2 : s3 n (fun i _ l => PR (r i l)) = s3 n (fun i j _ => PR (r i j))) by exact (eq_sym (s3_23 n (fun i j _ => PR (r i j)))).
assert (P3 : s3 n (fun _ j l => PR (r j l)) = s3 n (fun i _ l => PR (r i l))) by exact (eq_sym (s3_12 n (fun i _ l => PR (r i l)))).
assert (Q1 : s3 n (fun i j l => WT kt 0 j i l) = s3 n (WT kt 0)) by exact (eq_sym (s3_12 n (WT kt 0))).
assert (Q2 : s3 n (fun i j l => WT kt 0 l i j) = s3 n (fun i j l => WT kt 0 j i l)) by exact (eq_sym (s3_23 n (fun i j l => WT kt 0 j i l))).
assert (Q3 : s3 n (fun i j l => WT kt 0 l j i) = s3 n (fun i j l => WT kt 0 l i j)) by exact (eq_sym (s3_12 n (fun i j l => WT kt 0 l i j))).
rewrite P3, P2, P1, Q3, Q2, Q1, (s3_WT kt 0), s2_PR. ring.
Qed.

(* squares *)
Lemma Phi_ge0 m f : 0 <= Phi m f f.
Proof. unfold Phi. apply sm_ge0. intros i _. cbv beta. assert (A := Rle_0_sqr (sm n (fun j => od i j (uR f (r i j)*re m i j)))). assert (B := Rle_0_sqr (sm n (fun j => od i j (uR f (r i j)*im m i j)))). unfold Rsqr in *. lra. Qed.
Lemma Phi0_ge0 f k : 0 <= Phi 0 f f + 2*k*D1 f + INR n*(k*k).
Proof.
assert (E : Phi 0 f f + 2*k*D1 f + INR n*(k*k) = sm n (fun i => (k + sm n (fun j => od i j (uR f (r i j))))*(k + sm n (fun j => od i j (uR f (r i j)))))).
{ unfold Phi, D1, s2. rewrite <- (sm_cst n (k*k)), <- sm_scl, <- !sm_add. apply sm_ext; intros i _.
  rewrite (sm_ext n (fun j => od i j (uR f (r i j)*re 0 i j)) (fun j => od i j (uR f (r i j)))) by (intros; apply od_ext; intros; unfold re; simpl; ring).
  rewrite (sm_ext n (fun j => od i j (uR f (r i j)*im 0 i j)) (fun j => 0)) by (intros; unfold im, od; simpl; destruct (_ =? _)%nat; ring). rewrite sm_0. ring. }
rewrite E. apply sm_ge0. intros i _. apply Rle_0_sqr.
Qed.

(* relative equilibria, with angular velocity 1 *)
Definition w (i j : nat) : R := /r i j*/r i j*/r i j.
Hypothesis centralX : forall i, (i < n)%nat -> sm n (fun j => od i j ((X j - X i)*w i j)) = - X i.
Hypothesis centralY : forall i, (i < n)%nat -> sm n (fun j => od i j ((Y j - Y i)*w i j)) = - Y i.
Lemma w_sym i j : w i j = w j i. Proof. unfold w. now rewrite r_sym. Qed.
Lemma sum0 (Z : nat -> R) : (forall i, (i < n)%nat -> sm n (fun j => od i j ((Z j - Z i)*w i j)) = - Z i) -> sm n Z = 0.
Proof.
intros H. assert (A : s2 n (fun i j => (Z j - Z i)*w i j) = - sm n Z).
{ unfold s2. rewrite (sm_ext n _ (fun i => (-1)*Z i)) by (intros i Hi; rewrite H by exact Hi; ring). rewrite sm_scl. ring. }
assert (B : s2 n (fun i j => (Z j - Z i)*w i j) = (-1)*s2 n (fun i j => (Z j - Z i)*w i j)).
{ rewrite s2_sym at 1. rewrite <- s2_scl. apply s2_ext; intros i j _ _ _. rewrite (w_sym j i). ring. }
lra.
Qed.
Hypothesis nb_n : IZR nb = INR n.
Hypothesis n_pos : (0 < n)%nat.
Lemma nR : 0 < INR n. Proof. now apply lt_0_INR. Qed.
Lemma center (Z : nat -> R) i : (i < n)%nat -> (forall i, (i < n)%nat -> sm n (fun j => od i j ((Z j - Z i)*w i j)) = - Z i) ->
  sm n (fun j => od i j (uR EE (r i j)*((Z j - Z i)*/r i j))) = 0.
Proof.
intros Hi H. assert (N := nR).
rewrite (sm_ext n _ (fun j => od i j ((Z j - Z i)*w i j) + (-/INR n)*(Z j - Z i))).
- rewrite sm_add, H by exact Hi. rewrite sm_scl, sm_sub, sm_cst, sum0 by exact H. field. lra.
- intros j Hj. unfold od. destruct (Nat.eqb_spec i j) as [->|K]; [ring|]. unfold w. simpl. rewrite nb_n. assert (P := r_pos _ _ Hi Hj K). field. lra.
Qed.
Lemma Phi1_EE g : Phi 1 EE g = 0 /\ Phi 1 g EE = 0.
Proof.
assert (A : forall i, (i < n)%nat -> sm n (fun j => od i j (uR EE (r i j)*re 1 i j)) = 0).
{ intros i Hi. rewrite <- (center X i Hi centralX). apply sm_ext; intros j _. unfold re. f_equal. simpl. ring. }
assert (B : forall i, (i < n)%nat -> sm n (fun j => od i j (uR EE (r i j)*im 1 i j)) = 0).
{ intros i Hi. rewrite <- (center Y i Hi centralY). apply sm_ext; intros j _. unfold im. f_equal. simpl. ring. }
split; unfold Phi; rewrite (sm_ext n _ (fun _ => 0)); try apply sm_0; intros i Hi; rewrite (A i Hi), (B i Hi); ring.
Qed.
Lemma virial_part (Z : nat -> R) : (forall i, (i < n)%nat -> sm n (fun j => od i j ((Z j - Z i)*w i j)) = - Z i) ->
  s2 n (fun i j => (Z j - Z i)*(Z j - Z i)*(w i j - /INR n)) = 0.
Proof.
intros H. assert (N := nR). set (g := fun i j => (Z j - Z i)*(w i j - /INR n)).
assert (G : forall i, (i < n)%nat -> sm n (fun j => od i j (g i j)) = 0).
{ intros i Hi. rewrite (sm_ext n _ (fun j => od i j ((Z j - Z i)*w i j) + (-/INR n)*(Z j - Z i))) by (intros j _; unfold g, od; destruct (Nat.eqb_spec i j) as [->|K]; ring).
  rewrite sm_add, H by exact Hi. rewrite sm_scl, sm_sub, sm_cst, sum0 by exact H. field. lra. }
assert (A : s2 n (fun i j => Z i*g i j) = 0).
{ unfold s2. rewrite (sm_ext n _ (fun _ => 0)); [apply sm_0|]. intros i Hi. rewrite (sm_ext n _ (fun j => Z i*od i j (g i j))) by (intros; apply od_scl). rewrite sm_scl, G by exact Hi. ring. }
assert (B : s2 n (fun i j => Z j*g i j) = (-1)*s2 n (fun i j => Z i*g i j)).
{ rewrite s2_sym, <- s2_scl. apply s2_ext; intros i j _ _ _. unfold g. rewrite (w_sym j i). ring. }
rewrite (s2_ext n _ (fun i j => Z j*g i j + (-1)*(Z i*g i j))) by (intros; unfold g; ring). rewrite s2_add, s2_scl, B, A. ring.
Qed.
Lemma virial : INR n*D1 (Po [1%Z]) = Ds.
Proof.
assert (N := nR). assert (E : s2 n (fun i j => /r i j) + (-/INR n)*Ds = 0).
{ unfold Ds. rewrite <- s2_scl, <- s2_add.
  rewrite (s2_ext n _ (fun i j => (X j - X i)*(X j - X i)*(w i j - /INR n) + (Y j - Y i)*(Y j - Y i)*(w i j - /INR n))).
  - rewrite s2_add, (virial_part X centralX), (virial_part Y centralY). ring.
  - intros i j Hi Hj K. assert (P := r_pos _ _ Hi Hj K). replace (_ + (Y j - Y i)*(Y j - Y i)*(w i j - /INR n)) with (r2 i j*(w i j - /INR n)) by (unfold r2; ring). rewrite <- r_sq. unfold w. field. lra. }
unfold D1. rewrite (s2_ext n _ (fun i j => /r i j)) by (intros; simpl; ring). apply (Rmult_eq_reg_l (/INR n)); [|apply Rinv_neq_0_compat; lra]. rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra. lra.
Qed.

(* the two traces *)
Definition c2_ i j := ((X j - X i)*(X j - X i) - (Y j - Y i)*(Y j - Y i))*/r2 i j.
Definition s2_ i j := 2*(X j - X i)*(Y j - Y i)*/r2 i j.
Definition p1 : R := 2*INR n - 3 - s2 n w.
Definition trS2 : R := 5*s2 n (fun i j => w i j*w i j) + sm n (fun i => 1/2*(sm n (fun j => od i j (w i j))*sm n (fun j => od i j (w i j)))
  + 9/2*(sm n (fun j => od i j (w i j*c2_ i j))*sm n (fun j => od i j (w i j*c2_ i j)) + sm n (fun j => od i j (w i j*s2_ i j))*sm n (fun j => od i j (w i j*s2_ i j)))).
Definition p2 : R := 2*INR n - 3 - 6*s2 n w + trS2.
Definition WW := Po [36; 60; 25]%Z.
Lemma WW_ok s : 0 < s -> uR WW s = 100*(/s*/s*/s).
Proof. intros H. unfold WW. simpl. field. lra. Qed.
Lemma D1_WW : D1 WW = 100*s2 n w.
Proof. unfold D1. rewrite <- s2_scl. apply s2_ext; intros i j Hi Hj N. apply WW_ok. now apply r_pos. Qed.
Lemma traces : p1 = 2*INR n - 3 - D1 WW/100 /\ p2 = 2*INR n - 3 - 6*(D1 WW/100) + (5*Dd WW WW + 1/2*Phi 0 WW WW + 9/2*Phi 2 WW WW)/10000.
Proof.
rewrite D1_WW. split; [unfold p1; field|]. unfold p2, trS2.
assert (E0 : Dd WW WW = 10000*s2 n (fun i j => w i j*w i j)).
{ unfold Dd. rewrite <- s2_scl. apply s2_ext; intros i j Hi Hj N. rewrite !WW_ok by (apply r_pos; assumption). unfold w. ring. }
assert (E1 : Phi 0 WW WW = 10000*sm n (fun i => sm n (fun j => od i j (w i j))*sm n (fun j => od i j (w i j)))).
{ unfold Phi. rewrite <- sm_scl. apply sm_ext; intros i Hi.
  rewrite (sm_ext n (fun j => od i j (uR WW (r i j)*re 0 i j)) (fun j => 100*od i j (w i j))) by (intros j Hj; rewrite <- od_scl; apply od_ext; intros N; rewrite WW_ok by (apply r_pos; assumption); unfold re, w; simpl; ring).
  rewrite (sm_ext n (fun j => od i j (uR WW (r i j)*im 0 i j)) (fun j => 0)) by (intros; unfold im, od; simpl; destruct (_ =? _)%nat; ring). rewrite sm_0, sm_scl. ring. }
assert (E2 : Phi 2 WW WW = 10000*sm n (fun i => sm n (fun j => od i j (w i j*c2_ i j))*sm n (fun j => od i j (w i j*c2_ i j)) + sm n (fun j => od i j (w i j*s2_ i j))*sm n (fun j => od i j (w i j*s2_ i j)))).
{ unfold Phi. rewrite <- sm_scl. apply sm_ext; intros i Hi.
  rewrite (sm_ext n (fun j => od i j (uR WW (r i j)*re 2 i j)) (fun j => 100*od i j (w i j*c2_ i j))) by (intros j Hj; rewrite <- od_scl; apply od_ext; intros N; assert (P := r_pos _ _ Hi Hj N); rewrite WW_ok by exact P; unfold re, w, c2_; rewrite <- r_sq; simpl; field; lra).
  rewrite (sm_ext n (fun j => od i j (uR WW (r i j)*im 2 i j)) (fun j => 100*od i j (w i j*s2_ i j))) by (intros j Hj; rewrite <- od_scl; apply od_ext; intros N; assert (P := r_pos _ _ Hi Hj N); rewrite WW_ok by exact P; unfold im, w, s2_; rewrite <- r_sq; simpl; field; lra).
  rewrite !sm_scl. ring. }
rewrite E0, E1, E2, sm_add, !sm_scl. field.
Qed.

(* all distances are bounded when p1 >= 0 *)
Lemma far q a b : 0 < q -> (a < n)%nat -> (b < n)%nat -> a <> b -> 0 <= p1 -> r a b*r a b <= ((2*INR n - 3)*(/q*/q) + 2*q*(INR n*(INR n - 1)))/3.
Proof.
intros Q Ha Hb N P. assert (Np := nR). assert (Qi : 0 < /q) by now apply Rinv_0_lt_compat.
assert (V : INR n*s2 n (fun i j => /r i j) = Ds). { rewrite <- virial. f_equal. unfold D1. apply s2_ext; intros; simpl; ring. }
assert (A : s2 n (fun i j => /r i j) <= ((2*INR n - 3)*(/q*/q) + 2*q*(INR n*(INR n - 1)))/3).
{ apply Rle_trans with (s2 n (fun i j => (/q*/q/3)*w i j + 2*q/3)).
  - apply s2_le; intros i j Hi Hj K. assert (R := Rinv_0_lt_compat _ (r_pos _ _ Hi Hj K)). unfold w. set (t := /r i j) in *.
    assert (Z : 0 <= /q*/q*((t-q)*(t-q)*(t+2*q))) by (apply Rmult_le_pos; [nra|apply Rmult_le_pos; [apply Rle_0_sqr|lra]]).
    replace (/q*/q*((t-q)*(t-q)*(t+2*q))) with (/q*/q*(t*t*t) - 3*t + 2*q) in Z by (field; lra). lra.
  - rewrite s2_add, s2_scl, s2_cst. unfold p1 in P. assert (/q*/q/3*s2 n w <= /q*/q/3*(2*INR n-3)) by (apply Rmult_le_compat_l; [nra|lra]). lra. }
assert (B : Ds = 2*INR n*(sm n (fun i => X i*X i + Y i*Y i))).
{ unfold Ds. rewrite (s2_ext n _ r2) by (intros; apply r_sq). rewrite <- (s2_all n r2) by (intros; unfold r2; ring).
  rewrite (sm_ext n _ (fun i => sm n (fun j => X j*X j + Y j*Y j) + (INR n*(X i*X i+Y i*Y i) + (-2)*(X i*sm n X + Y i*sm n Y)))).
  - set (S0 := sm n (fun j => X j*X j + Y j*Y j)). rewrite (sm_ext n _ (fun i => S0 + INR n*(X i*X i+Y i*Y i))) by (intros; rewrite (sum0 X centralX), (sum0 Y centralY); ring).
    rewrite (sm_add n (fun _ => S0) (fun i => INR n*(X i*X i+Y i*Y i))), sm_cst, sm_scl. fold S0. ring.
  - intros i _. rewrite (sm_ext n (fun j => r2 i j) (fun j => (X j*X j + Y j*Y j) + ((X i*X i+Y i*Y i) + ((-2*X i)*X j + (-2*Y i)*Y j)))) by (intros; unfold r2; ring).
    rewrite (sm_add n (fun j => X j*X j + Y j*Y j) (fun j => (X i*X i+Y i*Y i) + ((-2*X i)*X j + (-2*Y i)*Y j))), (sm_add n (fun _ => X i*X i+Y i*Y i) (fun j => (-2*X i)*X j + (-2*Y i)*Y j)), sm_cst.
    rewrite (sm_add n (fun j => (-2*X i)*X j) (fun j => (-2*Y i)*Y j)), !sm_scl. ring. }
assert (C2 : X a*X a + Y a*Y a + (X b*X b + Y b*Y b) <= sm n (fun i => X i*X i + Y i*Y i)).
{ set (f := fun i => X i*X i + Y i*Y i). assert (F : forall i, 0 <= f i) by (intros; unfold f; assert (A1 := Rle_0_sqr (X i)); assert (A2 := Rle_0_sqr (Y i)); unfold Rsqr in *; lra).
  assert (G := sm_pick n (fun i => if (i =? b)%nat then 0 else f i) a Ha ltac:(intros; cbv beta; destruct (_ =? _)%nat; [lra|apply F])). cbv beta in G. destruct (Nat.eqb_spec a b); [contradiction|].
  rewrite (sm_ext n (fun i => if (i =? b)%nat then 0 else f i) (fun i => f i - (if (i =? b)%nat then 1 else 0)*f b)) in G by (intros i _; destruct (Nat.eqb_spec i b); [subst; ring|ring]).
  rewrite sm_sub, sm_sclr, sm_one in G by exact Hb. unfold f in *. lra. }
apply Rle_trans with (s2 n (fun i j => /r i j)); [|exact A]. apply (Rmult_le_reg_l (INR n)); [exact Np|]. rewrite V, B, r_sq. rewrite (Rmult_comm 2), Rmult_assoc. apply Rmult_le_compat_l; [lra|].
unfold r2. assert (A1 := Rle_0_sqr (X b + X a)). assert (A2 := Rle_0_sqr (Y b + Y a)). unfold Rsqr in *. lra.
Qed.
End Pts.

Lemma tri_ineq X Y i j l : r X Y i l <= r X Y i j + r X Y j l.
Proof.
unfold r, r2. set (a := X j - X i). set (b := Y j - Y i). set (c := X l - X j). set (d := Y l - Y j). replace (X l - X i) with (a+c) by (unfold a, c; ring). replace (Y l - Y i) with (b+d) by (unfold b, d; ring).
set (u := sqrt (a*a+b*b)). set (v := sqrt (c*c+d*d)). assert (U0 : 0 <= u) by apply sqrt_pos. assert (V0 : 0 <= v) by apply sqrt_pos.
assert (U1 : u*u = a*a+b*b) by (apply sqrt_sqrt; assert (A := Rle_0_sqr a); assert (B := Rle_0_sqr b); unfold Rsqr in *; lra).
assert (V1 : v*v = c*c+d*d) by (apply sqrt_sqrt; assert (A := Rle_0_sqr c); assert (B := Rle_0_sqr d); unfold Rsqr in *; lra).
assert (C : a*c+b*d <= u*v). { destruct (Rle_dec (a*c+b*d) 0) as [N|N]; [assert (0 <= u*v) by (apply Rmult_le_pos; assumption); lra|]. apply Rsqr_incr_0_var; [|now apply Rmult_le_pos]. unfold Rsqr. replace (u*v*(u*v)) with ((a*a+b*b)*(c*c+d*d)) by (rewrite <- U1, <- V1; ring). assert (A := Rle_0_sqr (a*d-b*c)). unfold Rsqr in A. lra. }
apply Rsqr_incr_0_var; [|lra]. unfold Rsqr. rewrite sqrt_sqrt; [nra|]. assert (A := Rle_0_sqr (a+c)). assert (B := Rle_0_sqr (b+d)). unfold Rsqr in *. lra.
Qed.

(* the indicator of one pair *)
Definition one (a b i j : nat) : R := (if (i =? a)%nat then 1 else 0)*(if (j =? b)%nat then 1 else 0) + (if (i =? b)%nat then 1 else 0)*(if (j =? a)%nat then 1 else 0).
Lemma s2_one n a b : (a < n)%nat -> (b < n)%nat -> a <> b -> s2 n (one a b) = 2.
Proof.
intros Ha Hb N. rewrite <- s2_all.
- unfold one. rewrite (sm_ext n _ (fun i => (if (i =? a)%nat then 1 else 0) + (if (i =? b)%nat then 1 else 0))) by (intros i _; rewrite sm_add, !sm_scl, !sm_one by assumption; ring).
  rewrite sm_add, !sm_one by assumption. ring.
- intros i _. unfold one. destruct (Nat.eqb_spec i a), (Nat.eqb_spec i b); subst; try ring. now contradiction N.
Qed.
Lemma s3_one n a b : (a < n)%nat -> (b < n)%nat -> a <> b -> s3 n (fun i j l => one a b i j + one a b j l + one a b i l) = 6*(INR n - 2).
Proof.
intros Ha Hb N. rewrite !s3_add.
assert (P1 : s3 n (fun i j _ => one a b i j) = (INR n - 2)*s2 n (one a b)) by exact (s3_two n (one a b)).
assert (P2 : s3 n (fun i _ l => one a b i l) = s3 n (fun i j _ => one a b i j)) by exact (eq_sym (s3_23 n (fun i j _ => one a b i j))).
assert (P3 : s3 n (fun _ j l => one a b j l) = s3 n (fun i _ l => one a b i l)) by exact (eq_sym (s3_12 n (fun i _ l => one a b i l))).
rewrite P3, P2, P1, s2_one by assumption. ring.
Qed.

(* the triangle function does not depend on the order of the sides *)
Section Sym.
Variable nb : Z. Variable lin : list (Z * Z * uf). Variable quad : list term. Variables ps qs : Z. Variable kt : list (list term).
Hypothesis sym : Forall (fun t => forall s s', sumK nb t s s' = sumK nb t s' s) kt.
Lemma VR_sym s s' o : VR nb kt s s' o = VR nb kt s' s o.
Proof.
unfold VR. replace (co s' s o) with (co s s' o) by (unfold co; ring). f_equal. induction sym as [|t l H K IH]; simpl; [reflexivity|]. now rewrite H, IH.
Qed.
Notation EX := (EX nb lin quad ps qs kt).
Lemma EX_12 x y z : EX x y z = EX y x z. Proof. unfold EX. rewrite (VR_sym y x z). ring. Qed.
Lemma EX_23 x y z : EX x y z = EX x z y. Proof. unfold EX. rewrite (VR_sym z y x). ring. Qed.
Lemma sorted (P : R -> R -> R -> Prop) : (forall x y z, P x y z -> P y x z) -> (forall x y z, P x y z -> P x z y) -> (forall x y z, x <= y -> y <= z -> P x y z) -> forall x y z, P x y z.
Proof.
intros A B S x y z. destruct (Rle_dec x y), (Rle_dec y z), (Rle_dec x z).
- now apply S. - exfalso; lra. - apply B, S; lra. - apply B, A, S; lra. - apply A, S; lra. - apply A, B, S; lra. - exfalso; lra. - apply A, B, A, S; lra.
Qed.
End Sym.
