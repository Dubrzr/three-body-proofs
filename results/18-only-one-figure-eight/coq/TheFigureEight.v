(* THERE IS EXACTLY ONE FIGURE EIGHT.  The final theorems; the words are defined in Statement9.v. *)
From Coq Require Import Reals Lra List. From Coquelicot Require Import Coquelicot.
Require Import Statement9. Require Huit21 Huit26 Huit29 Huit30. Open Scope R_scope.
(* it exists, for each period *)
Theorem the_figure_eight_exists : forall P, 0<P -> exists m X Y, figure_eight m X Y P.
Proof. apply Huit30.chaque_periode. destruct Huit21.z_existe as [z [a [B [T [p [q H]]]]]]. exact (Huit29.huit_entier z a B T p q H). Qed.
(* two figure eights are the same curve, run in the same way, up to the scale and the symmetries about the axes *)
Theorem the_figure_eight_is_unique : forall m X Y P m' X' Y' P', figure_eight m X Y P -> figure_eight m' X' Y' P' ->
 exists c sx sy, 0<c /\ (sx = 1 \/ sx = -1) /\ (sy = 1 \/ sy = -1) /\ P' = c^3*P /\ forall t, X' (c^3*t) = sx*(c^2*X t) /\ Y' (c^3*t) = sy*(c^2*Y t).
Proof. exact (Huit26.huit_seul Huit21.seul Huit21.il_existe). Qed.
(* for a given period there is nothing left to choose but these symmetries *)
Theorem one_figure_eight_for_each_period : forall m X Y m' X' Y' P, figure_eight m X Y P -> figure_eight m' X' Y' P ->
 exists sx sy, (sx = 1 \/ sx = -1) /\ (sy = 1 \/ sy = -1) /\ forall t, X' t = sx*X t /\ Y' t = sy*Y t.
Proof. intros m X Y m' X' Y' P H H'. destruct (the_figure_eight_is_unique _ _ _ _ _ _ _ _ H H') as [c [sx [sy [c0 [hx [hy [E K]]]]]]]. assert (P0: 0<P) by apply H. assert (c1: c^3 = 1) by (apply (Rmult_eq_reg_r P); lra).
 assert (c2: c = 1). { assert (F: (c-1)*(c^2+c+1) = 0) by (transitivity (c^3-1); [ring|lra]). apply Rmult_integral in F as [F|F]; [lra|]. pose proof (pow2_ge_0 c). lra. }
 exists sx,sy. split; [exact hx|split; [exact hy|]]. intro t. destruct (K t) as [k l]. rewrite c1,c2 in k,l. rewrite !Rmult_1_l in k,l. split; lra. Qed.
(* the heart of the proof, about one twelfth of an eight: from a crossing to the next isosceles triangle, without any alignment in between.
   Nothing is assumed about what happens before or after, nor about periodicity. Such an arc exists... *)
Theorem an_arc_exists : exists m A B T, eight_arc m A B T.
Proof. destruct Huit21.il_existe as [m [A [B [T [H _]]]]]. exists m,A,B,T. exact H. Qed.
(* ... and there is only one, up to the scale, the place, the orientation, and the names of the bodies 1 and 2 *)
Theorem the_arc_is_unique : forall m A B T m' A' B' T', eight_arc m A B T -> eight_arc m' A' B' T' ->
 same_arc m m' T T' same_names \/ same_arc m m' T T' swap_1_and_2.
Proof. intros m A B T m' A' B' T' H H'. destruct (Huit21.seul m A B T m' A' B' T' H H') as [s [[->| ->] S]]; [left|right]; exact S. Qed.
