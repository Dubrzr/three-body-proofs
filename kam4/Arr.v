(* L'arrivee : le champ d'arrivee mene a l'instant ou la distance des etoiles 1 et 2 est stationnaire ; developpement d'ordre 3 des quatre nombres invariants. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Orb2 Geo2 Nomb2 Exist2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pas3b Pas3ok Fin3 Boj. Import ListNotations. Open Scope R_scope.
Definition a1f (Y:vec) : R := Y 6%nat*Y 6%nat+Y 7%nat*Y 7%nat+(Y 2%nat*F Y 6%nat+Y 3%nat*F Y 7%nat).
Definition sgf (Y:vec) : R := Y 2%nat*Y 6%nat+Y 3%nat*Y 7%nat.
(* derivee de a1f le long du mouvement *)
Definition a2f (Y:vec) : R := 3*(Y 6%nat*F Y 6%nat+Y 7%nat*F Y 7%nat)+(Y 2%nat*L Y Y (F Y) 6%nat+Y 3%nat*L Y Y (F Y) 7%nat).
Lemma ok_fin : okpb 13 p_fin = true /\ length o_fin = 13%nat /\ forallb (fun o => Nat.ltb o (length p_fin+13)) o_fin = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma op_fin : okp 13 p_fin. Proof. apply okpb_ok,ok_fin. Qed. Lemma oo_fin i : (i<13)%nat -> (oo o_fin i<length p_fin+13)%nat. Proof. apply oo_ok; apply ok_fin. Qed.
Definition cfin (z:vec) (i:nat) : R := if Nat.ltb i 11 then -(z 12%nat*z 11%nat)*F z i else if Nat.eqb i 11 then z 12%nat*(z 11%nat*(z 11%nat*z 11%nat))*a2f z else 0.
Lemma ch_fin z i s : (i<13)%nat -> champ p_fin (oo o_fin) z i s = cfin (fun k => z k s) i.
Proof. intro H. unfold cfin,a2f. cas i 13%nat; try lia; unfold champ,evR; cbv [ev p_fin o_fin oo nth cs opA Nat.ltb Nat.leb Nat.eqb L F Fa_ Fb_ pr dG3 dG2 dG1 G3 G2 G1 dq3 dq2 dq1 q3 q2 q1 s3 s2 s1 X1 Y1 U1 V1 facR]; ring. Qed.
Definition eFx (z:R->vec) := z.
Lemma ok_jf : okpb 52 p_jf = true /\ length o_jf = 52%nat /\ forallb (fun o => Nat.ltb o (length p_jf+52)) o_jf = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma op_jf : okp 52 p_jf. Proof. apply okpb_ok,ok_jf. Qed. Lemma oo_jf i : (i<52)%nat -> (oo o_jf i<length p_jf+52)%nat. Proof. apply oo_ok; apply ok_jf. Qed.
Lemma ch_jf z i k s : (i<13)%nat -> (k<4)%nat -> champ p_jf (oo o_jf) z (13*k+i) s = jc k (evJ p_fin (eF z) (oo o_fin i) s).
Proof. intros H K. destruct k as [|[|[|[|k]]]]; try lia; cas i 13%nat; try lia; reflexivity. Qed.
