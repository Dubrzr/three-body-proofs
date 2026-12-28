(* Les memes formules sur des encadrements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Pas2 Boule2 Mat2 Chaine2 Nomb2 Norm. Import ListNotations. Open Scope R_scope.
Definition ob := option bo.
Definition l2o (f:bo->bo->bo) (a b:ob) : ob := match a,b with Some x,Some y => Some (f x y) | _,_ => None end.
Definition adO := l2o (plus Sc). Definition suO := l2o (moins Sc). Definition muO := l2o (mul P Sc).
Definition ivO (a:ob) : ob := match a with Some x => match divb uno (mul P Sc x x) with Some g => Some (mul P Sc x g) | None => None end | None => None end.
Definition posb (x:bo) : bool := BigZ.ltb 0 (bm x-be x).
Definition sqO (a:ob) : ob := match a with Some x => if posb x then racb x else None | None => None end.
Definition fzO (z:Z) : ob := Some (ex (BigZ.shiftl (BigZ.of_Z z) P)).
Definition ro (x:R) (o:ob) : Prop := match o with Some b => inb x b | None => True end.
Lemma ro_ad x y a b : ro x a -> ro y b -> ro (x+y) (adO a b). Proof. destruct a as [a|],b as [b|]; cbn [adO l2o ro]; auto. intros. now apply b_plus. Qed.
Lemma ro_su x y a b : ro x a -> ro y b -> ro (x-y) (suO a b). Proof. destruct a as [a|],b as [b|]; cbn [suO l2o ro]; auto. intros. now apply b_moins. Qed.
Lemma ro_mu x y a b : ro x a -> ro y b -> ro (x*y) (muO a b). Proof. destruct a as [a|],b as [b|]; cbn [muO l2o ro]; auto. intros. now apply b_mul. Qed.
Lemma unP400 : Num.un P = IZR (2^400). Proof. unfold Num.un. apply (f_equal IZR). vm_compute. reflexivity. Qed.
Lemma U400 : IZR (2^400) <> 0. Proof. apply not_0_IZR. discriminate. Qed.
Lemma q_shl z : q (BigZ.shiftl (BigZ.of_Z z) P) = IZR z.
Proof. unfold q. rewrite BigZ.spec_shiftl by (vm_compute; discriminate). rewrite BigZ.spec_of_Z. change (zz P) with 400%Z. rewrite Z.shiftl_mul_pow2,mult_IZR by lia. rewrite unP400. pose proof U400 as U. revert U. generalize (IZR (2^400)). intros u U. field. exact U. Qed.
Lemma ro_fz z : ro (IZR z) (fzO z). Proof. cbn [ro fzO]. eapply inb_eq; [|apply ex_ok]. apply q_shl. Qed.
Lemma ro_iv x a : ro x a -> ro (/x) (ivO a) /\ (match ivO a with Some _ => x<>0 | None => True end).
Proof. destruct a as [a|]; [|cbn; auto]. cbn [ro ivO]. intro H. destruct (divb uno (mul P Sc a a)) as [g|] eqn:E; [|cbn; auto]. destruct (b_div _ _ _ _ _ b_uno (b_mul _ _ _ _ H H) E) as [G N]. assert (x<>0) by (intro Z; subst; lra). split; auto. cbn [ro]. eapply inb_eq; [|exact (b_mul _ _ _ _ H G)]. field. auto. Qed.
Lemma pos_ok x b : inb x b -> posb b = true -> 0<x.
Proof. intros H T. unfold posb in T. apply q_lt0 in T as [T _]. pose proof (inb_r _ _ H) as Q. unfold q in *. rewrite BigZ.spec_sub,minus_IZR in T. unfold Rdiv in *. rewrite Rmult_minus_distr_r in T. apply Rabs_le_between in Q. lra. Qed.
Lemma ro_sq x a : ro x a -> ro (sqrt x) (sqO a) /\ (match sqO a with Some _ => 0<x | None => True end).
Proof. destruct a as [a|]; [|cbn; auto]. cbn [ro sqO]. intro H. destruct (posb a) eqn:Ps; [|cbn; auto]. pose proof (pos_ok _ _ H Ps). destruct (racb a) as [c|] eqn:E; [|cbn; auto]. split; auto. cbn [ro]. apply (b_rac x a); auto. lra. Qed.
