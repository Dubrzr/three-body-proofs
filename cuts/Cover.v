(* The search, cut in parts which can be done on different computers.
   A part is given by the first choices of the search : false = left half, true = right half. *)
From Coq Require Import PrimFloat Uint63 List Bool Arith ZArith.
From Interval Require Import Interval.Float_full_primfloat.
Require Import Lp Heur Low Prog Sums Sound Sym.
Require Plane.
Import ListNotations.
From Coq Require Import Reals Lra Lia.

Fixpoint follow (fuel : nat) (bs : list bool) (P inn : I.type) (z : box) : option box :=
  match fuel with O => Some z | S fuel => match step P inn z with
  | Done => None
  | Go z None => follow fuel bs P inn z
  | Go z (Some (b, ax, t)) => match bs with nil => Some z | u :: bs => follow fuel bs P inn (if u then righth z b ax t else lefth z b ax t) end
  end end.
Definition sub (fuel : nat) (P inn : I.type) (z : box) (bs : list bool) : bool := match follow fuel bs P inn z with None => true | Some z => search fuel P inn z end.
(* a list of choices is written as a number : its binary digits, after the first one *)
Fixpoint digits (p : positive) (l : list bool) : list bool := match p with xH => l | xO p => digits p (false :: l) | xI p => digits p (true :: l) end.
Definition paths (l : list positive) : list (list bool) := map (fun p => digits p nil) l.
Definition parts (n fuel : nat) (l : list positive) : bool := forallb (sub fuel (Pn n) (inn_ n) (big0 n)) (paths l).
(* do these parts cover everything ? *)
Definition tails (u : bool) (l : list (list bool)) : list (list bool) := flat_map (fun p => match p with v :: p => if Bool.eqb u v then [p] else nil | nil => nil end) l.
Fixpoint covers (d : nat) (l : list (list bool)) : bool := match l with nil => false | _ =>
  if existsb (fun p => match p with nil => true | _ => false end) l then true else match d with O => false | S d => if covers d (tails false l) then covers d (tails true l) else false end end.
Lemma covers_eq d l : covers d l = true -> In nil l \/ exists d', d = S d' /\ covers d' (tails false l) = true /\ covers d' (tails true l) = true.
Proof.
destruct d as [|d]; cbn [covers]; destruct l as [|p l]; try discriminate; destruct (existsb _ _) eqn:E; intros H; try discriminate;
  try (left; apply existsb_exists in E as ([|u q] & Hq & E); [exact Hq|discriminate]).
right. exists d. split; [reflexivity|]. destruct (covers d (tails false (p :: l))); [now split|discriminate].
Qed.
Lemma tails_in u l p : In p (tails u l) -> In (u :: p) l.
Proof. unfold tails. rewrite in_flat_map. intros (q & Hq & H). destruct q as [|v q]; [destruct H|]. destruct (Bool.eqb_spec u v) as [->|N]; [|destruct H]. destruct H as [->|[]]. exact Hq. Qed.
Lemma covers_ne d : forall l, covers d l = true -> exists p, In p l.
Proof. intros [|p l] H; [destruct d; discriminate|]. exists p. now left. Qed.

Open Scope R_scope.
Section Cover.
Variable n : nat.
Variables X Y : nat -> R.
Hypothesis n2 : (2 <= n)%nat.
Hypothesis D : forall i j, (i < n)%nat -> (j < n)%nat -> i <> j -> 0 < Plane.r2 X Y i j.
Hypothesis CX : forall i, (i < n)%nat -> sm n (fun j => od i j ((X j - X i)*Plane.w X Y i j)) = - X i.
Hypothesis CY : forall i, (i < n)%nat -> sm n (fun j => od i j ((Y j - Y i)*Plane.w X Y i j)) = - Y i.
Hypothesis S1 : s2 n (Plane.w X Y) <= 2*INR n - 3.
Hypothesis X0 : 0 <= X 0%nat.
Hypothesis far : forall i, (1 <= i < n)%nat -> X i*X i + Y i*Y i <= X 0%nat*X 0%nat.
Hypothesis dec : forall i, (1 <= i)%nat -> (S i < n)%nat -> Y (S i) <= Y i.
Hypothesis upp : 0 <= Y 1%nat + Y (Nat.pred n).
Variables P inn : I.type.
Hypothesis HP : has P ((2*INR n - 3)/2).
Hypothesis Hinn : has inn (/INR n).
Lemma cover fuel f1 : forall d l z, covers d l = true -> inb n X Y z -> (forall p, In p l -> match follow f1 p P inn z with None => True | Some z' => search fuel P inn z' = true end) -> concl n X Y.
Proof.
assert (St := step_ok n X Y n2 D CX CY S1 X0 far dec upp P inn HP Hinn). assert (Se := search_ok n X Y n2 D CX CY S1 X0 far dec upp P inn HP Hinn fuel). assert (Ha := half_ok n X Y n2).
induction f1 as [|f1 IH]; intros d l z C Hz H.
- destruct (covers_ne d l C) as (p & Hp). exact (Se z Hz (H p Hp)).
- assert (K := St z Hz). cbn [follow] in H. destruct (step P inn z) as [|z' [[[b ax] t]|]]; [exact K| |exact (IH d l z' C K H)].
  assert (N : In nil l -> concl n X Y) by (intros Hn; exact (Se z' K (H nil Hn))).
  destruct (covers_eq d l C) as [Hn|(d' & -> & C1 & C2)]; [exact (N Hn)|]. destruct (Ha z' b ax t K) as [L|L].
  + apply (IH d' _ _ C1 L). intros p Hp. exact (H (false :: p) (tails_in _ _ _ Hp)).
  + apply (IH d' _ _ C2 L). intros p Hp. exact (H (true :: p) (tails_in _ _ _ Hp)).
Qed.
End Cover.

Theorem parts_target n d fuel l : (2 <= n)%nat -> covers d (paths l) = true -> parts n fuel l = true -> target n.
Proof.
intros n2 C H X Y D CX CY S1 X0 far dec upp Hb.
apply (cover n X Y n2 D CX CY S1 X0 far dec upp (Pn n) (inn_ n) (P_ok n) (inn_ok n ltac:(lia)) fuel fuel d (paths l) _ C Hb). intros p Hp.
unfold parts in H. rewrite forallb_forall in H. specialize (H p Hp). unfold sub in H. destruct (follow _ _ _ _ _); [exact H|exact Logic.I].
Qed.
Lemma parts_app n fuel l l' : parts n fuel l = true -> parts n fuel l' = true -> parts n fuel (l ++ l') = true.
Proof. unfold parts, paths. rewrite map_app, forallb_app. now intros -> ->. Qed.
