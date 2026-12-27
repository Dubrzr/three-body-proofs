(* Un chemin minimisant de la classe a spineur : definition, derivees de sa taille, et les chemins partiels qu'il fournit. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Flot30 Conv30 Etat30 Rot30 Donnee30 Taille30 Triple30 Spin31 Exis31 Conc31 Rel31 Topo31 Lisse31 Relie31 Coupe31 Tour31 Cert31 Iso31 Hopf31 Forme31 Desc31 Pli31 Comp31. Open Scope R_scope.
Notation mv1 := (mv 1 1 1). Notation W1 := (W 1 1 1). Notation aS1 := (atteintS 1 1 1).
Record MiS (h:R) (X Y:vec) (dl:R) (f:R->vec) (A B T:R) (S:R->R) : Prop := {
 miM : mv1 dl f A B; miT : 0<T<B; miX : exS (f 0) X; miY : exS (f T) Y;
 miE : forall t, A<t<B -> K1 (vt (f t)) = W1 dl (f t)+h; miS : forall t, A<t<B -> is_derive S t (2*K1 (vt (f t)));
 miR : forall t, 0<=t<=T -> relS (f t) /\ cw4 f t; miC : forall c, aS1 dl h X Y c -> S T-S 0<=c }.
Section M.
Variables (h:R) (X Y:vec) (dl:R) (f:R->vec) (A B T:R) (S:R->R). Hypotheses (h0 : 0<h) (d0 : 0<dl) (H : MiS h X Y dl f A B T S).
Lemma mA : A<0. Proof. destruct (miM _ _ _ _ _ _ _ _ _ H) as [_ [P _]]. lra. Qed.
Lemma mr t : 0<=t<=T -> A<t<B. Proof. pose proof mA. pose proof (miT _ _ _ _ _ _ _ _ _ H). lra. Qed.
Lemma mrel t : A<t<B -> rel (f t) -> True. Proof. auto. Qed.
Lemma route_f a b : 0<=a -> a<b -> b<=T -> aS1 dl h (f a) (f b) (S b-S a).
Proof. intros Ha Hab Hb. pose proof (miM _ _ _ _ _ _ _ _ _ H) as Mv. apply (aS_ab 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 dl h a b f (fun t => vt (f t)) (fun _ => 1) S (fun t => 2*K1 (vt (f t)))); auto; try lra.
 - intros u Hu i Hi. apply (mv_x 1 1 1 dl f A B Mv); auto. apply mr. lra.
 - intros u Hu i Hi. apply (mv_c 1 1 1 dl f A B Mv u (10+i)%nat). apply mr. lra. lia.
 - intros u Hu i Hi. apply (mv_c 1 1 1 dl f A B Mv u i). apply mr. lra. lia.
 - intros u Hu. exact (proj1 (proj1 (miR _ _ _ _ _ _ _ _ _ H u ltac:(lra)))).
 - intros u Hu. exact (proj2 (proj1 (miR _ _ _ _ _ _ _ _ _ H u ltac:(lra)))).
 - intros u Hu. exact (proj2 (miR _ _ _ _ _ _ _ _ _ H u ltac:(lra))).
 - intros u Hu. lra.
 - intros u Hu. apply continuous_const.
 - intros u Hu. apply (miS _ _ _ _ _ _ _ _ _ H). apply mr. lra.
 - intros u Hu. rewrite (miE _ _ _ _ _ _ _ _ _ H u) by (apply mr; lra). lra. Qed.
Lemma route_d b : 0<b<=T -> route dl h f S b.
Proof. intro Hb. split; [|split]. intros t Ht. apply (miR _ _ _ _ _ _ _ _ _ H). lra. intros t Ht. apply (miR _ _ _ _ _ _ _ _ _ H). lra. intros s t Hs Hst Ht. apply route_f; lra. Qed.
Lemma route_r b : 0<=b<T -> route dl h (fun t => f (T-t)) (fun t => -S (T-t)) (T-b).
Proof. intro Hb. split; [|split].
 - intros t Ht. apply (miR _ _ _ _ _ _ _ _ _ H). lra.
 - intros t Ht. destruct (miR _ _ _ _ _ _ _ _ _ H (T-t) ltac:(lra)) as [_ [c1 [c2 [c3 c4]]]]. assert (L: continuous (fun t => T-t) t) by (apply (continuous_minus (V:=R_NormedModule)); [apply continuous_const|apply continuous_id]).
   split; [|split; [|split]]; [apply (continuous_comp (fun t => T-t) (fun s => wa (f s)))|apply (continuous_comp (fun t => T-t) (fun s => wb (f s)))|apply (continuous_comp (fun t => T-t) (fun s => wc (f s)))|apply (continuous_comp (fun t => T-t) (fun s => wd (f s)))]; auto.
 - intros s t Hs Hst Ht. replace (-S (T-t)-(-S (T-s))) with (S (T-s)-S (T-t)) by ring. apply (aS_rev 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1). lra. exact (proj1 (proj1 (miR _ _ _ _ _ _ _ _ _ H (T-s) ltac:(lra)))). apply route_f; lra. Qed.
(* la taille *)
Definition RR t := 2*K1 (f t). Definition PP t := -Q1 (f t) (vt (f t)). Definition KK t := K1 (vt (f t)).
Lemma U1_ t : 0<=t<=T -> 0<Us (f t). Proof. intro Ht. apply (Us0 (f t)). apply (miR _ _ _ _ _ _ _ _ _ H t Ht). Qed.
Lemma eK1 t : 0<=t<=T -> Us (f t)<=KK t.
Proof. intro Ht. unfold KK. rewrite (miE _ _ _ _ _ _ _ _ _ H t (mr t Ht)),W1_e. destruct (Us0 (f t) (proj1 (miR _ _ _ _ _ _ _ _ _ H t Ht))) as [_ [_ w]]. unfold Us,W2,t3 in *. assert (0<=dl*(/ns 0 (f t)^2+/ns 1 (f t)^2+/ns 2 (f t)^2)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma dRR t : A<t<B -> is_derive RR t (-(2*PP t)).
Proof. intro Ht. unfold RR,PP. evar_last. apply dsc. apply (dK_ 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 f (vt (f t))). intros i Hi. now apply (mv_x 1 1 1 dl f A B (miM _ _ _ _ _ _ _ _ _ H)). ring. Qed.
Lemma dPP t : A<t<B -> is_derive PP t (-(Us (f t)+2*h)).
Proof. intro Ht. pose proof (miM _ _ _ _ _ _ _ _ _ H) as Mv. unfold PP. evar_last. apply (is_derive_opp (fun t => Q1 (f t) (vt (f t)))). apply (dDq 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 f (fun t => vt (f t)) (vt (f t)) (acc 1 1 1 dl (f t)) t). intros i Hi. now apply (mv_x 1 1 1 dl f A B Mv). intros i Hi. now apply (mv_v 1 1 1 dl f A B Mv).
 unfold opp; simpl. rewrite (Dq_xx 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1). rewrite (Dq_sy 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 (f t)),(Dacc 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1). rewrite (miE _ _ _ _ _ _ _ _ _ H t Ht),W1_e.
 assert (N: forall e, (e<3)%nat -> 0<ns e (f t)) by (intros e He; now apply (mv_n 1 1 1 dl f A B t e Mv)).
 assert (Q: dW 1 1 1 dl (f t) (f t) = -(Us (f t)+2*(dl*W2 (f t)))).
 { unfold Base30.dW,Us,W2,t3,tr. assert (P: forall e, (e<3)%nat -> phi dl (ns e (f t))*(s1 e (f t)*s1 e (f t)+s2 e (f t)*s2 e (f t)) = /ns e (f t)+2*(dl*/ns e (f t)^2)). { intros e He. pose proof (N e He) as n0. replace (s1 e (f t)*s1 e (f t)+s2 e (f t)*s2 e (f t)) with (ns e (f t)*ns e (f t)) by (rewrite ns2; ring). unfold phi. field. lra. } rewrite !P by lia. unfold mu. ring. }
 rewrite Q. unfold Us,W2,t3. ring. Qed.
End M.
