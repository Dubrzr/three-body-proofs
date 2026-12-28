(* Ce que calculent ces programmes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot. Require Import Gen1 Gen2 Gen5 Prog2 Boule2 Champ2 Prog3 Jets Jets2. Import ListNotations. Open Scope R_scope.
Definition e3 (z:env R) : env jt := fun i s => Jt (z i s) (z (11+i)%nat s) (z (22+i)%nat s) (z (33+i)%nat s).
Definition e2 (z:env R) : env jt := fun i s => Jt (z i s) (z (11+i)%nat s) (z (22+i)%nat s) 0.
Definition eF (z:env R) : env jt := fun i s => Jt (z i s) (z (13+i)%nat s) (z (26+i)%nat s) (z (39+i)%nat s).
Notation J11 := (fun e i s => evJ p_base e (oo o_base i) s).
Ltac kk k := destruct k as [|[|[|[|k]]]]; try lia.
Lemma champ_j3 z i k s : (i<11)%nat -> (k<4)%nat -> champ p_j3 (oo o_j3) z (11*k+i) s = jc k (J11 (e3 z) i s).
Proof. intros H K. kk k; cas i 11%nat; try lia; reflexivity. Qed.
Lemma champ_j2 z i k s : (i<11)%nat -> (k<3)%nat -> champ p_j2 (oo o_j2) z (11*k+i) s = jc k (J11 (e2 z) i s).
Proof. intros H K. destruct k as [|[|[|k]]]; try lia; cas i 11%nat; try lia; reflexivity. Qed.
Lemma ok3 : okpb 44 p_j3 = true /\ length o_j3 = 44%nat /\ forallb (fun o => Nat.ltb o (length p_j3+44)) o_j3 = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma ok2 : okpb 33 p_j2 = true /\ length o_j2 = 33%nat /\ forallb (fun o => Nat.ltb o (length p_j2+33)) o_j2 = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma okF : okpb 13 p_fin = true /\ length o_fin = 13%nat /\ forallb (fun o => Nat.ltb o (length p_fin+13)) o_fin = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma okJF : okpb 52 p_jf = true /\ length o_jf = 52%nat /\ forallb (fun o => Nat.ltb o (length p_jf+52)) o_jf = true. Proof. repeat split; vm_compute; reflexivity. Qed.
