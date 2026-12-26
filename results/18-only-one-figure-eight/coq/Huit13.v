(* La matrice : accroissement des trois quantites lues entre deux solutions de la boite et deux instants du dernier pas ; contraction. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Huit5 Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Val Ech Point2 Repere Pasok Pasok3 Coupe Depart ProgH Huit1 Huit2 Huit3 Huit4 Huit10 Huit11 Huit12. Import ListNotations. Open Scope R_scope.
(* ---- accroissements, en reels ---- *)
Definition DdpR (x x' d:vec) := (b1R x*d 2%nat+b1R d*x' 2%nat)+(x 1%nat*c1R d+d 1%nat*c1R x')-((a1R x*d 3%nat+a1R d*x' 3%nat)+(x 0%nat*d1R d+d 0%nat*d1R x')).
Definition DptR (la la' dl x y x1 y1 x' y' x1' y1' Dx Dy Dx1 Dy1:R) := (x*Dx1+Dx*x1')+(la*(y*Dy1+Dy*y1')+dl*(y'*y1')).
Definition Dw1R (x x' d:vec) := DptR (x 11%nat) (x' 11%nat) (d 11%nat) (x 0%nat) (x 1%nat) (a1R x) (b1R x) (x' 0%nat) (x' 1%nat) (a1R x') (b1R x') (d 0%nat) (d 1%nat) (a1R d) (b1R d)
 +DptR (x 11%nat) (x' 11%nat) (d 11%nat) (x 2%nat) (x 3%nat) (c1R x) (d1R x) (x' 2%nat) (x' 3%nat) (c1R x') (d1R x') (d 2%nat) (d 3%nat) (c1R d) (d1R d)
 +DptR (x 11%nat) (x' 11%nat) (d 11%nat) (x 0%nat+x 2%nat) (x 1%nat+x 3%nat) (a1R x+c1R x) (b1R x+d1R x) (x' 0%nat+x' 2%nat) (x' 1%nat+x' 3%nat) (a1R x'+c1R x') (b1R x'+d1R x') (d 0%nat+d 2%nat) (d 1%nat+d 3%nat) (a1R d+c1R d) (b1R d+d1R d).
Definition Huit6delR (x:vec) := x 1%nat*x 2%nat-x 0%nat*x 3%nat.
Definition Gv (x:vec) (i:nat) := match i with O => dpR x | 1%nat => w1R x | _ => is2R x end.
Definition lg (x x' d:vec) (i:nat) := match i with O => DdpR x x' d | 1%nat => Dw1R x x' d | _ => is2R d end.
Ltac ouvre := unfold Gv,lg,DdpR,Dw1R,DptR,dpR,w1R,op1R,op2R,op3R,is2R,a1R,b1R,c1R,d1R.
Lemma Gv_dif x x' i : Gv x i-Gv x' i = lg x x' (fun k => x k-x' k) i. Proof. destruct i as [|[|i]]; ouvre; ring. Qed.
Lemma lg_lin x x' a b c d i : lg x x' (fun k => a*c k+b*d k) i = a*lg x x' c i+b*lg x x' d i. Proof. destruct i as [|[|i]]; ouvre; ring. Qed.
Lemma lg_ext x x' d d' i : (forall k, (k<12)%nat -> d k = d' k) -> lg x x' d i = lg x x' d' i.
Proof. intro H. destruct i as [|[|i]]; ouvre; rewrite ?(H 0%nat),?(H 1%nat),?(H 2%nat),?(H 3%nat),?(H 4%nat),?(H 5%nat),?(H 6%nat),?(H 7%nat),?(H 8%nat),?(H 10%nat),?(H 11%nat) by lia; reflexivity. Qed.
Lemma Gv_der (y:R->vec) (d:vec) s i : (forall k, (k<12)%nat -> is_derive (fun t => y t k) s (d k)) -> is_derive (fun t => Gv (y t) i) s (lg (y s) (y s) d i).
Proof. intro D. pose proof (D 0%nat ltac:(lia)) as D0; pose proof (D 1%nat ltac:(lia)) as D1; pose proof (D 2%nat ltac:(lia)) as D2; pose proof (D 3%nat ltac:(lia)) as D3; pose proof (D 4%nat ltac:(lia)) as D4; pose proof (D 5%nat ltac:(lia)) as D5; pose proof (D 6%nat ltac:(lia)) as D6; pose proof (D 7%nat ltac:(lia)) as D7; pose proof (D 8%nat ltac:(lia)) as D8; pose proof (D 10%nat ltac:(lia)) as D10; pose proof (D 11%nat ltac:(lia)) as D11. clear D.
 assert (A1: is_derive (fun t => a1R (y t)) s (a1R d)) by (unfold a1R; now apply dsub). assert (B1: is_derive (fun t => b1R (y t)) s (b1R d)) by (unfold b1R; now apply dsub).
 assert (C1: is_derive (fun t => c1R (y t)) s (c1R d)) by (unfold c1R; apply dopp,dadd; [assumption|now apply dsca]). assert (DD: is_derive (fun t => d1R (y t)) s (d1R d)) by (unfold d1R; apply dopp,dadd; [assumption|now apply dsca]).
 assert (PT: forall f g f1 g1 a b a1 b1, is_derive f s a -> is_derive g s b -> is_derive f1 s a1 -> is_derive g1 s b1 -> is_derive (fun t => f t*f1 t+y t 11%nat*(g t*g1 t)) s ((a*f1 s+f s*a1)+(d 11%nat*(g s*g1 s)+y s 11%nat*(b*g1 s+g s*b1)))). { intros. apply dadd. now apply dmul. apply (dmul (fun t => y t 11%nat) (fun t => g t*g1 t)); auto. now apply dmul. }
 destruct i as [|[|i]]; cbn [Gv lg].
 - unfold dpR. eapply dval. apply dsub; apply dadd; apply dmul; eassumption. unfold DdpR. ring.
 - unfold w1R,op1R,op2R,op3R. eapply dval. apply dadd; [apply dadd|]. exact (PT _ _ _ _ _ _ _ _ D0 D1 A1 B1). exact (PT _ _ _ _ _ _ _ _ D2 D3 C1 DD). exact (PT _ _ _ _ _ _ _ _ (dadd _ _ _ _ _ D0 D2) (dadd _ _ _ _ _ D1 D3) (dadd _ _ _ _ _ A1 C1) (dadd _ _ _ _ _ B1 DD)). unfold Dw1R,DptR. ring.
 - unfold is2R. now apply dsub. Qed.
(* ---- leur encadrement ---- *)
Section L.
Variable U:nat->R. Hypothesis HU : bor U.
Notation dans := (Poly2.dans (n:=3) U).
Lemma dm_ D x y a b : dans x a -> dans y b -> dans (x*y) (tdot D [a] [b]). Proof. apply (dm U HU). Qed.
Lemma dn_ c x a y : dans x a -> IZR (Num.zz c)*x = y -> dans y (tsc c a). Proof. intros H <-. now apply (d_sc U). Qed.
Section X.
Variables (D:nat)(x x' d:vec)(X Y:list t3). Hypotheses (E:etd U x X)(E':etd U x' X)(Ed:etd U d Y).
Ltac t_ := repeat first [assumption|apply (d_ad U)|apply (d_su U)|apply dm_].
Lemma ex z Z i : etd U z Z -> (i<12)%nat -> dans (z i) (ntt i Z). Proof. intros H Hi. now apply H. Qed.
Lemma lgD_ok i : (i<3)%nat -> dans (lg x x' d i) (nth i (ligne D X Y) t0).
Proof. intro Hi. assert (P: forall z Z, etd U z Z -> dans (a1R z) (tsu (ntt 6 Z) (ntt 4 Z)) /\ dans (b1R z) (tsu (ntt 7 Z) (ntt 5 Z)) /\ dans (c1R z) (tsc (-1) (tad (ntt 4 Z) (tsc 2 (ntt 6 Z)))) /\ dans (d1R z) (tsc (-1) (tad (ntt 5 Z) (tsc 2 (ntt 7 Z))))). { intros z Z H. pose proof (da1 U z Z H). pose proof (db1 U z Z H). pose proof (dc1 U z Z H). pose proof (dd1 U z Z H). auto. }
 destruct (P x X E) as [p1 [p2 [p3 p4]]]. destruct (P x' X E') as [q1 [q2 [q3 q4]]]. destruct (P d Y Ed) as [r1 [r2 [r3 r4]]]. clear P.
 pose proof (ex _ _ 0 E ltac:(lia)); pose proof (ex _ _ 1 E ltac:(lia)); pose proof (ex _ _ 2 E ltac:(lia)); pose proof (ex _ _ 3 E ltac:(lia)); pose proof (ex _ _ 11 E ltac:(lia)).
 pose proof (ex _ _ 0 E' ltac:(lia)); pose proof (ex _ _ 1 E' ltac:(lia)); pose proof (ex _ _ 2 E' ltac:(lia)); pose proof (ex _ _ 3 E' ltac:(lia)); pose proof (ex _ _ 11 E' ltac:(lia)).
 pose proof (ex _ _ 0 Ed ltac:(lia)); pose proof (ex _ _ 1 Ed ltac:(lia)); pose proof (ex _ _ 2 Ed ltac:(lia)); pose proof (ex _ _ 3 Ed ltac:(lia)); pose proof (ex _ _ 11 Ed ltac:(lia)); pose proof (ex _ _ 8 Ed ltac:(lia)); pose proof (ex _ _ 10 Ed ltac:(lia)).
 destruct i as [|[|[|i]]]; try lia; unfold ligne; cbn [nth lg].
 - unfold DdpR,Ddp,a1T,b1T,c1T,d1T,a1D,b1D,c1D,d1D. t_.
 - unfold Dw1R,Dw1,DptR,Dpt,a1T,b1T,c1T,d1T,a1D,b1D,c1D,d1D. t_.
 - unfold is2R,Dis2. t_. Qed.
Lemma del_ok : dans (Huit6delR x) (del D X). Proof. unfold Huit6delR,del. pose proof (ex _ _ 0 E ltac:(lia)); pose proof (ex _ _ 1 E ltac:(lia)); pose proof (ex _ _ 2 E ltac:(lia)); pose proof (ex _ _ 3 E ltac:(lia)). t_. Qed.
End X.
End L.
