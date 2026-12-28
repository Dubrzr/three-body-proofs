(* Ce que calculent les programmes : le mouvement relatif, et la difference de deux mouvements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog2 Boule2. Import ListNotations. Open Scope R_scope.
Definition vec := nat -> R.
(* 0,1 : q1-q3 ; 2,3 : q2-q1 ; 4..7 : leurs vitesses ; 8,9,10 : inverses des distances 13, 12, 23. Masses 8, 12, 15. *)
Definition q3 (x:vec) := x 8%nat*x 8%nat. Definition q2 (x:vec) := x 9%nat*x 9%nat. Definition q1 (x:vec) := x 10%nat*x 10%nat.
Definition G3 x := x 8%nat*q3 x. Definition G2 x := x 9%nat*q2 x. Definition G1 x := x 10%nat*q1 x.
Definition X1 (x:vec) := x 0%nat+x 2%nat. Definition Y1 (x:vec) := x 1%nat+x 3%nat. Definition U1 (x:vec) := x 4%nat+x 6%nat. Definition V1 (x:vec) := x 5%nat+x 7%nat.
Definition s3 (x:vec) := x 0%nat*x 4%nat+x 1%nat*x 5%nat. Definition s2 (x:vec) := x 2%nat*x 6%nat+x 3%nat*x 7%nat. Definition s1 x := X1 x*U1 x+Y1 x*V1 x.
Definition Fa_ (a3 a2 a1:R) := facR 12 (a2-a1)-facR 23 a3. Definition Fb_ (a3 a2 a1:R) := facR 15 (a3-a1)-facR 20 a2.
Definition F (x:vec) (i:nat) : R := match i with
 | 0 => x 4%nat | 1 => x 5%nat | 2 => x 6%nat | 3 => x 7%nat
 | 4 => Fa_ (x 0%nat*G3 x) (x 2%nat*G2 x) (X1 x*G1 x) | 5 => Fa_ (x 1%nat*G3 x) (x 3%nat*G2 x) (Y1 x*G1 x)
 | 6 => Fb_ (x 0%nat*G3 x) (x 2%nat*G2 x) (X1 x*G1 x) | 7 => Fb_ (x 1%nat*G3 x) (x 3%nat*G2 x) (Y1 x*G1 x)
 | 8 => facR (-1) (s3 x*G3 x) | 9 => facR (-1) (s2 x*G2 x) | 10 => facR (-1) (s1 x*G1 x) | _ => R0 end%nat.
(* a b - a' b' = a (b-b') + (a-a') b' *)
Definition dq3 (x x' d:vec) := x 8%nat*d 8%nat+d 8%nat*x' 8%nat. Definition dq2 (x x' d:vec) := x 9%nat*d 9%nat+d 9%nat*x' 9%nat. Definition dq1 (x x' d:vec) := x 10%nat*d 10%nat+d 10%nat*x' 10%nat.
Definition dG3 x x' d := x 8%nat*dq3 x x' d+d 8%nat*q3 x'. Definition dG2 x x' d := x 9%nat*dq2 x x' d+d 9%nat*q2 x'. Definition dG1 x x' d := x 10%nat*dq1 x x' d+d 10%nat*q1 x'.
Definition pr (a da b' db:R) := a*db+da*b'.
Definition L (x x' d:vec) (i:nat) : R := match i with
 | 0 => d 4%nat | 1 => d 5%nat | 2 => d 6%nat | 3 => d 7%nat
 | 4 => Fa_ (pr (x 0%nat) (d 0%nat) (G3 x') (dG3 x x' d)) (pr (x 2%nat) (d 2%nat) (G2 x') (dG2 x x' d)) (pr (X1 x) (X1 d) (G1 x') (dG1 x x' d))
 | 5 => Fa_ (pr (x 1%nat) (d 1%nat) (G3 x') (dG3 x x' d)) (pr (x 3%nat) (d 3%nat) (G2 x') (dG2 x x' d)) (pr (Y1 x) (Y1 d) (G1 x') (dG1 x x' d))
 | 6 => Fb_ (pr (x 0%nat) (d 0%nat) (G3 x') (dG3 x x' d)) (pr (x 2%nat) (d 2%nat) (G2 x') (dG2 x x' d)) (pr (X1 x) (X1 d) (G1 x') (dG1 x x' d))
 | 7 => Fb_ (pr (x 1%nat) (d 1%nat) (G3 x') (dG3 x x' d)) (pr (x 3%nat) (d 3%nat) (G2 x') (dG2 x x' d)) (pr (Y1 x) (Y1 d) (G1 x') (dG1 x x' d))
 | 8 => facR (-1) (pr (s3 x) (pr (x 0%nat) (d 0%nat) (x' 4%nat) (d 4%nat)+pr (x 1%nat) (d 1%nat) (x' 5%nat) (d 5%nat)) (G3 x') (dG3 x x' d))
 | 9 => facR (-1) (pr (s2 x) (pr (x 2%nat) (d 2%nat) (x' 6%nat) (d 6%nat)+pr (x 3%nat) (d 3%nat) (x' 7%nat) (d 7%nat)) (G2 x') (dG2 x x' d))
 | 10 => facR (-1) (pr (s1 x) (pr (X1 x) (X1 d) (U1 x') (U1 d)+pr (Y1 x) (Y1 d) (V1 x') (V1 d)) (G1 x') (dG1 x x' d)) | _ => R0 end%nat.
Notation chB := (champ p_base (oo o_base)). Notation chU := (champ p_un (oo o_un)). Notation chP := (champ p_plein (oo o_plein)).
Ltac cas i n := match n with O => idtac | S ?m => destruct i as [|i]; [|cas i m] end.
Lemma champ_base z i s : (i<11)%nat -> chB z i s = F (fun k => z k s) i.
Proof. intro H. cas i 11%nat; try lia; reflexivity. Qed.
Lemma champ_un0 z i s : (i<11)%nat -> chU z i s = F (fun k => z k s) i.
Proof. intro H. cas i 11%nat; try lia; reflexivity. Qed.
Lemma champ_un1 z i s : (i<11)%nat -> chU z (11+i)%nat s = L (fun k => z k false) (fun k => z k true) (fun k => z (11+k)%nat s) i.
Proof. intro H. cas i 11%nat; try lia; reflexivity. Qed.
Lemma champ_plein0 z i s : (i<11)%nat -> chP z i s = F (fun k => z k s) i.
Proof. intro H. cas i 11%nat; try lia; reflexivity. Qed.
Lemma champ_plein1 z j i s : (j<8)%nat -> (i<11)%nat -> chP z (11+11*j+i)%nat s = L (fun k => z k false) (fun k => z k true) (fun k => z (11+11*j+k)%nat s) i.
Proof. intros J H. cas j 8%nat; try lia; (cas i 11%nat; try lia; reflexivity). Qed.
Lemma F_L x x' i : F x i-F x' i = L x x' (fun k => x k-x' k) i.
Proof. cas i 11%nat; cbn [F L]; unfold Fa_,Fb_,pr,dG3,dG2,dG1,dq3,dq2,dq1,s3,s2,s1,X1,Y1,U1,V1,G3,G2,G1,q3,q2,q1,facR; ring. Qed.
Lemma L_plus x x' u w i : L x x' (fun k => u k+w k) i = L x x' u i+L x x' w i.
Proof. cas i 11%nat; cbn [F L]; unfold Fa_,Fb_,pr,dG3,dG2,dG1,dq3,dq2,dq1,X1,Y1,U1,V1,facR; ring. Qed.
Lemma L_scal x x' a u i : L x x' (fun k => a*u k) i = a*L x x' u i.
Proof. cas i 11%nat; cbn [F L]; unfold Fa_,Fb_,pr,dG3,dG2,dG1,dq3,dq2,dq1,X1,Y1,U1,V1,facR; ring. Qed.
Lemma L_ext x x' u w i : (forall k, (k<11)%nat -> u k = w k) -> L x x' u i = L x x' w i.
Proof. intro H. cas i 11%nat; cbn [L]; unfold pr,dG3,dG2,dG1,dq3,dq2,dq1,X1,Y1,U1,V1; rewrite ?H by lia; reflexivity. Qed.
Lemma F_ext x x' i : (forall k, (k<11)%nat -> x k = x' k) -> F x i = F x' i.
Proof. intro H. cas i 11%nat; cbn [F]; unfold s3,s2,s1,X1,Y1,U1,V1,G3,G2,G1,q3,q2,q1; rewrite ?H by lia; reflexivity. Qed.
Lemma L_ext2 x x' y y' u i : (forall k, (k<11)%nat -> x k = y k) -> (forall k, (k<11)%nat -> x' k = y' k) -> L x x' u i = L y y' u i.
Proof. intros H K. cas i 11%nat; cbn [L]; unfold pr,dG3,dG2,dG1,dq3,dq2,dq1,s3,s2,s1,X1,Y1,U1,V1,G3,G2,G1,q3,q2,q1; rewrite ?H,?K by lia; reflexivity. Qed.
Lemma L_som x x' n (a:nat->R) (u:nat->vec) i : L x x' (fun k => som n (fun j => a j*u j k)) i = som n (fun j => a j*L x x' (u j) i).
Proof. induction n as [|n IH]. - cbn [som]. transitivity (0*L x x' (fun _ => 0) i). rewrite <- L_scal. apply L_ext. intros; ring. ring.
 - cbn [som]. rewrite (L_plus x x' (fun k => som n (fun j => a j*u j k)) (fun k => a n*u n k)),IH,L_scal. reflexivity. Qed.
Lemma okB : okpb 11 p_base = true /\ length o_base = 11%nat /\ forallb (fun o => Nat.ltb o (length p_base+11)) o_base = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma okU : okpb 22 p_un = true /\ length o_un = 22%nat /\ forallb (fun o => Nat.ltb o (length p_un+22)) o_un = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma okP : okpb 99 p_plein = true /\ length o_plein = 99%nat /\ forallb (fun o => Nat.ltb o (length p_plein+99)) o_plein = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma oo_ok (p:list op) (outs:list nat) d : length outs = d -> forallb (fun o => Nat.ltb o (length p+d)) outs = true -> forall i, (i<d)%nat -> (oo outs i<length p+d)%nat.
Proof. intros Lo Oo i Hi. rewrite forallb_forall in Oo. apply Nat.ltb_lt,Oo,nth_In. lia. Qed.
Global Opaque p_base p_un p_plein o_base o_un o_plein.
