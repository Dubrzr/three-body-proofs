(* Series entieres absolument convergentes de plusieurs variables (ecrites avec des mots), appliquees aux elements d'une algebre :
   valeur, differentielle, reste d'ordre deux, variation de la differentielle. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg. Import ListNotations. Open Scope R_scope.
Definition mot := (R*list nat)%type. Definition vec := nat->R.
Definition vad (x y:vec) : vec := fun i => x i+y i.
Fixpoint mon (w:list nat) (x:vec) : R := match w with [] => 1 | i::w => x i*mon w x end.
Fixpoint dmon (w:list nat) (x y:vec) : R := match w with [] => 0 | i::w => y i*mon w x+x i*dmon w x y end.
Fixpoint rmon (w:list nat) (x y:vec) : R := match w with [] => 0 | i::w => (x i+y i)*rmon w x y+y i*dmon w x y end.
Fixpoint gmon (w:list nat) (x z:vec) : R := match w with [] => 0 | i::w => z i*mon w (vad x z)+x i*gmon w x z end.
Fixpoint emon (w:list nat) (x z y:vec) : R := match w with [] => 0 | i::w => y i*gmon w x z+z i*dmon w (vad x z) y+x i*emon w x z y end.
Lemma rmon_ok w x y : mon w (vad x y) = mon w x+dmon w x y+rmon w x y. Proof. induction w as [|i w IH]; cbn [mon dmon rmon]. ring. rewrite IH. unfold vad. ring. Qed.
Lemma gmon_ok w x z : mon w (vad x z) = mon w x+gmon w x z. Proof. induction w as [|i w IH]; cbn [mon gmon]. ring. rewrite IH. unfold vad. ring. Qed.
Lemma emon_ok w x z y : dmon w (vad x z) y = dmon w x y+emon w x z y. Proof. induction w as [|i w IH]; cbn [dmon emon]. ring. rewrite IH,gmon_ok. unfold vad. ring. Qed.
Lemma dmon_ad w x y y' : dmon w x (vad y y') = dmon w x y+dmon w x y'. Proof. induction w as [|i w IH]; cbn [dmon]. ring. rewrite IH. unfold vad. ring. Qed.
Lemma dmon_sc w x c y : dmon w x (fun i => c*y i) = c*dmon w x y. Proof. induction w as [|i w IH]; cbn [dmon]. ring. rewrite IH. ring. Qed.
Lemma mon_ext w x x' : (forall i, x i = x' i) -> mon w x = mon w x'. Proof. intro E. induction w as [|i w IH]; cbn [mon]. auto. now rewrite IH,E. Qed.
Lemma dmon_ext w x x' y y' : (forall i, x i = x' i) -> (forall i, y i = y' i) -> dmon w x y = dmon w x' y'. Proof. intros E F. induction w as [|i w IH]; cbn [dmon]. auto. now rewrite IH,E,F,(mon_ext w x x'). Qed.
Section B.
Context {P:Type} {b:(P->R)->R->Prop}. Hypothesis A : calg b.
Notation at_ X p := (fun i => X i p).
Variables (X Y Z:nat->P->R)(a m m' d rho:R). Hypotheses (HX:forall i, b (X i) a)(HY:forall i, b (Y i) m)(HZ:forall i, b (Z i) m')(d0:0<d)(a0:0<=a)(ar:a+d<=rho).
Lemma mb w : b (fun p => mon w (at_ X p)) (a^length w).
Proof. induction w as [|i w IH]; cbn [mon length pow]. pose proof (ca_cst _ A 1) as H. now rewrite Rabs_R1 in H. now apply (ca_mul _ A (X i) (fun p => mon w (at_ X p))). Qed.
Lemma pw n : 0<=a^n<=rho^n. Proof. split. now apply pow_le. apply pow_incr. lra. Qed.
Lemma m0 : 0<=m. Proof. apply (ca_pos _ A _ _ (HY 0%nat)). Qed. Lemma m0' : 0<=m'. Proof. apply (ca_pos _ A _ _ (HZ 0%nat)). Qed.
Lemma rp n : 0<=rho^n. Proof. apply pow_le. lra. Qed.
Lemma db w : b (fun p => dmon w (at_ X p) (at_ Y p)) (/d*rho^length w*m).
Proof. pose proof m0 as m1. induction w as [|i w IH]; cbn [dmon length]. { apply (b_le A _ 0). apply Rmult_le_pos; auto. apply Rmult_le_pos. apply Rlt_le,Rinv_0_lt_compat; auto. apply rp. apply (b_0 A). }
 pose proof (ca_mul _ A _ _ _ _ (HY i) (mb w)) as Q1. pose proof (ca_mul _ A _ _ _ _ (HX i) IH) as Q2. pose proof (ca_add _ A _ _ _ _ Q1 Q2) as Q. cbv beta in Q. eapply (b_le A); [|exact Q]. destruct (pw (length w)) as [p1 p2]. set (n := length w) in *. cbn [pow].
 replace (/d*(rho*rho^n)*m) with (m*rho^n+(rho-d)*(/d*rho^n*m)) by (field; lra). apply Rplus_le_compat. now apply Rmult_le_compat_l. apply Rmult_le_compat_r. apply Rmult_le_pos; auto. apply Rmult_le_pos. apply Rlt_le,Rinv_0_lt_compat; auto. apply rp. lra. Qed.
End B.
Section B2.
Context {P:Type} {b:(P->R)->R->Prop}. Hypothesis A : calg b.
Notation at_ X p := (fun i => X i p).
Variables (X Y Z:nat->P->R)(a m m' d rho:R). Hypotheses (HX:forall i, b (X i) a)(HY:forall i, b (Y i) m)(HZ:forall i, b (Z i) m')(d0:0<d)(a0:0<=a).
Lemma id0 : 0</d. Proof. now apply Rinv_0_lt_compat. Qed.
Lemma rb w : a+m+d<=rho -> b (fun p => rmon w (at_ X p) (at_ Y p)) (/d*/d*rho^length w*(m*m)).
Proof. intro ar. pose proof (m0 A Y m HY) as m1. pose proof id0 as i0. assert (ar': a+d<=rho) by lra. assert (r0: forall n, 0<=rho^n) by (intro; apply pow_le; lra). induction w as [|i w IH]; cbn [rmon length]. { apply (b_le A _ 0). repeat apply Rmult_le_pos; auto; lra. apply (b_0 A). }
 pose proof (ca_mul _ A _ _ _ _ (ca_add _ A _ _ _ _ (HX i) (HY i)) IH) as Q1. pose proof (ca_mul _ A _ _ _ _ (HY i) (db A X Y a m d rho HX HY d0 a0 ar' w)) as Q2. pose proof (ca_add _ A _ _ _ _ Q1 Q2) as Q. cbv beta in Q. eapply (b_le A); [|exact Q]. specialize (r0 (length w)). set (n := length w) in *. cbn [pow]. set (T := /d*/d*rho^n*(m*m)). assert (T0: 0<=T) by (unfold T; repeat apply Rmult_le_pos; auto; lra).
 replace (/d*/d*(rho*rho^n)*(m*m)) with ((rho-d)*T+m*(/d*rho^n*m)) by (unfold T; field; lra). apply Rplus_le_compat_r. apply Rmult_le_compat_r; auto. lra. Qed.
Lemma gb w : a+m'+d<=rho -> b (fun p => gmon w (at_ X p) (at_ Z p)) (/d*rho^length w*m').
Proof. intro ar. pose proof (m0 A Z m' HZ) as m1. pose proof id0 as i0. assert (r0: forall n, 0<=rho^n) by (intro; apply pow_le; lra). induction w as [|i w IH]; cbn [gmon length]. { apply (b_le A _ 0). repeat apply Rmult_le_pos; auto; lra. apply (b_0 A). }
 assert (HXZ: forall i, b (fun p => X i p+Z i p) (a+m')) by (intro j; now apply (ca_add _ A)). pose proof (ca_mul _ A _ _ _ _ (HZ i) (mb A (fun i p => X i p+Z i p) (a+m') HXZ w)) as Q1. pose proof (ca_mul _ A _ _ _ _ (HX i) IH) as Q2. pose proof (ca_add _ A _ _ _ _ Q1 Q2) as Q. cbv beta in Q. eapply (b_le A); [|exact Q]. pose proof (r0 (length w)) as r1. set (n := length w) in *. cbn [pow]. assert (E: (a+m')^n<=rho^n) by (apply pow_incr; lra). set (T := /d*rho^n*m'). assert (T0: 0<=T) by (unfold T; repeat apply Rmult_le_pos; auto; lra).
 replace (/d*(rho*rho^n)*m') with (m'*rho^n+(rho-d)*T) by (unfold T; field; lra). apply Rplus_le_compat. now apply Rmult_le_compat_l. apply Rmult_le_compat_r; auto. lra. Qed.
Lemma eb w : a+m'+d<=rho -> b (fun p => emon w (at_ X p) (at_ Z p) (at_ Y p)) (2*(/d*/d)*rho^length w*(m'*m)).
Proof. intro ar. pose proof (m0 A Z m' HZ) as m1. pose proof (m0 A Y m HY) as m2. pose proof id0 as i0. assert (r0: forall n, 0<=rho^n) by (intro; apply pow_le; lra). induction w as [|i w IH]; cbn [emon length]. { apply (b_le A _ 0). repeat apply Rmult_le_pos; auto; lra. apply (b_0 A). }
 assert (HXZ: forall i, b (fun p => X i p+Z i p) (a+m')) by (intro j; now apply (ca_add _ A)). pose proof (ca_mul _ A _ _ _ _ (HY i) (gb w ar)) as Q1. assert (p1: 0<=a+m') by lra. pose proof (ca_mul _ A _ _ _ _ (HZ i) (db A (fun i p => X i p+Z i p) Y (a+m') m d rho HXZ HY d0 p1 ar w)) as Q2. pose proof (ca_mul _ A _ _ _ _ (HX i) IH) as Q3. pose proof (ca_add _ A _ _ _ _ (ca_add _ A _ _ _ _ Q1 Q2) Q3) as Q. cbv beta in Q. eapply (b_le A); [|exact Q]. pose proof (r0 (length w)) as r1. set (n := length w) in *. cbn [pow]. set (T := 2*(/d*/d)*rho^n*(m'*m)). assert (T0: 0<=T) by (unfold T; repeat apply Rmult_le_pos; auto; lra).
 replace (2*(/d*/d)*(rho*rho^n)*(m'*m)) with (m*(/d*rho^n*m')+m'*(/d*rho^n*m)+(rho-d)*T) by (unfold T; field; lra). apply Rplus_le_compat_l. apply Rmult_le_compat_r; auto. lra. Qed.
End B2.
