(* L'etreinte se relache : si la paire vient d'un cercle et rejoint un cercle, le potentiel ne peut pas rester au-dessus de sa valeur pour la paire seule. En unites ou le cercle a pour rayon 1. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen5 Flot Outils Topo1 Vis Appr Deux Premier Serrage Arrivee Ineg Sortie. Open Scope R_scope.
Lemma dneg_ (g:R->R) t l : is_derive g (-t) l -> is_derive (fun t => g (-t)) t (-l).
Proof. intro D. evar_last. apply (is_derive_comp g (fun t => -t) t l (-1) D). auto_derive; auto. unfold scal; simpl; unfold mult; simpl. ring. Qed.
Lemma dopp_ (g:R->R) t l : is_derive g t l -> is_derive (fun t => -g t) t (-l). Proof. intro D. exact (is_derive_opp g t l D). Qed.
(* le film a l'envers *)
Lemma sys_rev m r p z w u k : sys m r p z w u k -> sys m (fun t => r (-t)) (fun t => -p (-t)) (fun t => z (-t)) (fun t => -w (-t)) (fun t => u (-t)) (fun t => k (-t)).
Proof. intros [D1 D2 D3 D4 D5 D6 E]. split; intro t.
 - exact (dneg_ r t _ (D1 (-t))).
 - evar_last. apply (dopp_ (fun t => p (-t))). exact (dneg_ p t _ (D2 (-t))). ring.
 - exact (dneg_ z t _ (D3 (-t))).
 - evar_last. apply (dopp_ (fun t => w (-t))). exact (dneg_ w t _ (D4 (-t))). ring.
 - evar_last. exact (dneg_ u t _ (D5 (-t))). ring.
 - evar_last. exact (dneg_ k t _ (D6 (-t))). ring.
 - apply E. Qed.
(* le film la tete en bas *)
Lemma sys_mir m r p z w u k : sys m r p z w u k -> sys m r p (fun t => -z t) (fun t => -w t) u k.
Proof. intros [D1 D2 D3 D4 D5 D6 E]. split; intro t; auto.
 - apply dopp_. apply D3.
 - evar_last. apply dopp_. apply D4. ring.
 - evar_last. apply D6. ring.
 - destruct (E t) as [E1 [E2 [E3 E4]]]. repeat split; auto. rewrite <- E4. ring. Qed.
Definition bas_ (z:R->R) := forall K, exists S, forall t, t<=S -> z t<=-K.
Section Un.
Variables (m:R)(r p z w u k:R->R). Hypotheses (m0:0<m)(H:sys m r p z w u k)(Lu:nul (fun t => u t-1))(Lp:nul p)(Lz:bas_ z).
Notation c := (m/(2+m)).
Lemma c0' : 0<c /\ c*(2+m) = m. Proof. split. apply Rdiv_lt_0_compat; lra. field. lra. Qed.
(* l'energie, comptee a partir du cercle *)
Definition En t := p t^2+(u t-1)^2+c*w t^2-8*m*k t.
Lemma dEn t : is_derive En t 0.
Proof. pose proof (dp _ _ _ _ _ _ _ H t) as D1. pose proof (du _ _ _ _ _ _ _ H t) as D2. pose proof (dw _ _ _ _ _ _ _ H t) as D3. pose proof (dk _ _ _ _ _ _ _ H t) as D4. destruct c0' as [_ C]. unfold En. dv. transitivity (-8*(w t*z t*k t^3)*(c*(2+m)-m)). ring. rewrite C. ring. Qed.
Lemma Ec t t' : En t = En t'.
Proof. destruct (MVT_gen En t t' (fun _ => 0)) as [x [_ E]]. intros x _. apply dEn. intros x _. apply continuity_pt_filterlim,(ex_derive_continuous En). eexists. apply dEn. lra. Qed.
Lemma En0 t : 0<=En t.
Proof. apply Rnot_lt_le. intro N. destruct (nk r z u k (st _ _ _ _ _ _ _ H) Lz (-En t/(16*m))) as [S HS]. apply Rdiv_lt_0_compat; lra. specialize (HS S ltac:(lra)). rewrite (Ec t S) in *. pose proof (Rle_abs (k S)). destruct c0' as [C _].
 assert (8*m*k S<=8*m*(-En S/(16*m))) by (apply Rmult_le_compat_l; lra). replace (8*m*(-En S/(16*m))) with (-En S/2) in * by (field; lra). unfold En at 1 in N. pose proof (pow2_ge_0 (p S)). pose proof (pow2_ge_0 (u S-1)). pose proof (pow2_ge_0 (w S)). assert (0<=c*w S^2) by (apply Rmult_le_pos; lra). assert (-En S = 8*m*k S-(p S^2+(u S-1)^2+c*w S^2)) by (unfold En; ring). lra. Qed.
(* la moitie de la derivee du moment d'inertie *)
Definition J t := r t*p t+c*(z t*w t).
Lemma dJ t : is_derive J t (En t+(u t-1+4*m*k t)).
Proof. pose proof (dr _ _ _ _ _ _ _ H t) as D1. pose proof (dp _ _ _ _ _ _ _ H t) as D2. pose proof (dz _ _ _ _ _ _ _ H t) as D3. pose proof (dw _ _ _ _ _ _ _ H t) as D4. destruct c0' as [_ C]. destruct (st _ _ _ _ _ _ _ H t) as [E1 [_ [_ E2]]]. unfold J,En. dv.
 transitivity (p t^2+(r t*u t)*u t^2-(r t*u t)*u t-4*m*r t^2*k t^3+c*w t^2-4*(c*(2+m))*z t^2*k t^3). ring. rewrite C,E1. replace (p t^2+1*u t^2-1*u t-4*m*r t^2*k t^3+c*w t^2-4*m*z t^2*k t^3) with (p t^2+u t^2-u t+c*w t^2-4*m*k t*(k t^2*(r t^2+z t^2))) by ring. rewrite E2. ring. Qed.
Hypothesis Up : forall t, 0<=u t-1+4*m*k t.
Lemma J_up t t' : t<=t' -> J t<=J t'.
Proof. intro A. apply (croit J _ t t' A (fun x _ => dJ x)). intros x _. pose proof (En0 x). pose proof (Up x). lra. Qed.
(* au premier arret du visiteur, la paire s'elargit *)
Theorem arret T s : z T = 0 -> (forall t, t<T -> z t<0) -> T<=s -> (forall t, T<=t<=s -> 0<=w t) -> w s = 0 -> 0<p s.
Proof. intros zT zn Ts wp ws. apply Rnot_le_lt. intro N. apply (pas_d_arret m r p z w u k T s m0 H zT zn Lu Lp Lz Ts wp ws). intros t Ht. apply Rle_trans with (J s). apply (J_up t s). lra. unfold J. rewrite ws. pose proof (r0 _ _ _ _ _ _ _ H s). assert (0<=r s*-p s) by (apply Rmult_le_pos; lra). lra. Qed.
(* le premier passage, s'il y en a un *)
Lemma premiere t1 : 0<=z t1 -> exists T, z T = 0 /\ (forall t, t<T -> z t<0) /\ T<=t1.
Proof. intro Z. destruct (Lz 1) as [S HS]. pose proof (Rmin_l S t1). pose proof (Rmin_r S t1). set (s := Rmin S t1) in *. pose proof (HS s ltac:(lra)) as Zs.
 destruct (premier (fun t => -z t) s t1 ltac:(lra)) as [T [HT [ET PT]]]. intros x _. apply (ex_derive_continuous (fun t => -z t)). eexists. apply dopp_. apply (dz _ _ _ _ _ _ _ H). cbv beta. lra. cbv beta. lra.
 exists T. split. lra. split; [|lra]. intros t Ht. destruct (Rle_dec t S) as [G|G]. pose proof (HS t G). lra. apply Rnot_le_lt in G. specialize (PT t). cbv beta in PT. lra. Qed.
(* un visiteur venu de tres bas ne peut pas repartir vers le bas sans avoir traverse *)
Lemma traverse : bas_ (fun t => z (-t)) -> exists t, 0<=z t.
Proof. intro F. apply NNPP. intro N. assert (Zn: forall t, z t<0) by (intro t; apply Rnot_le_lt; intro G; apply N; now exists t).
 assert (Wc: forall s t, s<=t -> w s<=w t). { intros s t A. apply (croit w _ s t A (fun x _ => dw _ _ _ _ _ _ _ H x)). intros x _. cbv beta. pose proof (Zn x). pose proof (k0 _ _ _ _ _ _ _ H x). assert (0<k x^3) by now apply pow_lt. replace (-4*(2+m)*z x*k x^3) with (4*(2+m)*(-z x*k x^3)) by ring. apply Rmult_le_pos. lra. apply Rmult_le_pos; lra. }
 assert (W1: exists t1, 0<w t1). { apply NNPP. intro N1. destruct (Lz (1-z 0)) as [S HS]. pose proof (Rmin_l S 0). pose proof (Rmin_r S 0). pose proof (HS (Rmin S 0) ltac:(lra)).
   assert (-z (Rmin S 0)<=-z 0); [|lra]. apply (croit (fun t => -z t) (fun t => -w t) (Rmin S 0) 0 ltac:(lra)). intros x _. apply dopp_. apply (dz _ _ _ _ _ _ _ H). intros x _. cbv beta. assert (w x<=0) by (apply Rnot_lt_le; intro G; apply N1; now exists x). lra. }
 destruct W1 as [t1 W1]. destruct (F (1-z t1)) as [S HS]. pose proof (Rmin_l S (-t1)). pose proof (Rmin_r S (-t1)). specialize (HS (Rmin S (-t1)) ltac:(lra)). cbv beta in HS. set (t2 := -Rmin S (-t1)) in *. assert (z t1<=z t2); [|lra].
 apply (croit z w t1 t2 ltac:(unfold t2; lra)). intros x _. apply (dz _ _ _ _ _ _ _ H). intros x Hx. pose proof (Wc t1 x ltac:(lra)). lra. Qed.
End Un.
(* le film et le film a l'envers, tous deux avec un visiteur venu de tres bas *)
Theorem deux_films m r p z w u k r' p' z' w' u' k' : 0<m -> sys m r p z w u k -> sys m r' p' z' w' u' k' ->
 (forall t, r' t = r (-t)) -> (forall t, p' t = -p (-t)) -> (forall t, z t = 0 -> z' (-t) = 0) -> (forall t, z' t = 0 -> z (-t) = 0) -> (forall t, w t = 0 -> w' (-t) = 0) -> (forall t, w' t = 0 -> w (-t) = 0) ->
 nul (fun t => u t-1) -> nul p -> bas_ z -> nul (fun t => u' t-1) -> nul p' -> bas_ z' -> (exists t, 0<=z t) -> (exists t, 0<=z' t) ->
 (forall t, 0<=u t-1+4*m*k t) -> (forall t, 0<=u' t-1+4*m*k' t) -> False.
Proof. intros m0 H H' Er Ep Z1 Z2 W1 W2 Lu Lp Lz Lu' Lp' Lz' [t1 T1] [t2 T2] Up Up'.
 destruct (premiere m r p z w u k H Lz t1 T1) as [T [zT [zn _]]]. destruct (premiere m r' p' z' w' u' k' H' Lz' t2 T2) as [T' [zT' [zn' _]]].
 pose proof (premier_passage m r p z w u k T m0 (dr _ _ _ _ _ _ _ H) (dp _ _ _ _ _ _ _ H) (dz _ _ _ _ _ _ _ H) (dw _ _ _ _ _ _ _ H) (du _ _ _ _ _ _ _ H) (dk _ _ _ _ _ _ _ H) (st _ _ _ _ _ _ _ H) zT zn Lu Lp Lz) as P.
 pose proof (premier_passage m r' p' z' w' u' k' T' m0 (dr _ _ _ _ _ _ _ H') (dp _ _ _ _ _ _ _ H') (dz _ _ _ _ _ _ _ H') (dw _ _ _ _ _ _ _ H') (du _ _ _ _ _ _ _ H') (dk _ _ _ _ _ _ _ H') (st _ _ _ _ _ _ _ H') zT' zn' Lu' Lp' Lz') as P'. rewrite Ep in P'.
 assert (TT: T< -T'). { apply Rnot_le_lt. intro N. destruct (Req_dec (-T') T) as [E|E]. rewrite E in P'. lra. pose proof (zn (-T') ltac:(lra)). pose proof (Z2 T' zT'). lra. }
 destruct (MVT_gen z T (-T') w) as [c [Hc Ec]]. intros x _. apply (dz _ _ _ _ _ _ _ H). intros x _. apply continuity_pt_filterlim,(ex_derive_continuous z). eexists. apply (dz _ _ _ _ _ _ _ H). rewrite Rmin_left,Rmax_right in Hc by lra. rewrite zT,(Z2 T' zT') in Ec.
 assert (wc: w c = 0). { destruct (Req_dec (w c) 0) as [|N]; auto. exfalso. assert (w c*(-T'-T)<>0) by (apply Rmult_integral_contrapositive_currified; lra). lra. }
 pose proof (Premier.w0 m r z w u k T m0 (dz _ _ _ _ _ _ _ H) (dw _ _ _ _ _ _ _ H) (st _ _ _ _ _ _ _ H) zT zn Lz T ltac:(lra)) as wT. pose proof (Premier.w0 m r' z' w' u' k' T' m0 (dz _ _ _ _ _ _ _ H') (dw _ _ _ _ _ _ _ H') (st _ _ _ _ _ _ _ H') zT' zn' Lz' T' ltac:(lra)) as wT'.
 destruct (premier w T c ltac:(lra)) as [s1 [Hs1 [E1 Q1]]]; auto. intros x _. apply (ex_derive_continuous w). eexists. apply (dw _ _ _ _ _ _ _ H). lra.
 destruct (premier w' T' (-c) ltac:(lra)) as [s2 [Hs2 [E2 Q2]]]; auto. intros x _. apply (ex_derive_continuous w'). eexists. apply (dw _ _ _ _ _ _ _ H'). pose proof (W1 c wc). lra.
 assert (A1: 0<p s1). { apply (arret m r p z w u k m0 H Lu Lp Lz Up T s1 zT zn ltac:(lra)); auto. intros t Ht. destruct (Req_dec t s1) as [->|]. lra. apply Rlt_le,Q1. lra. }
 assert (A2: 0<p' s2). { apply (arret m r' p' z' w' u' k' m0 H' Lu' Lp' Lz' Up' T' s2 zT' zn' ltac:(lra)); auto. intros t Ht. destruct (Req_dec t s2) as [->|]. lra. apply Rlt_le,Q2. lra. }
 rewrite Ep in A2. pose proof (J_up m r p z w u k m0 H Lz Up s1 (-s2) ltac:(lra)) as K. unfold J in K. rewrite E1,(W2 s2 E2) in K. pose proof (r0 _ _ _ _ _ _ _ H s1). pose proof (r0 _ _ _ _ _ _ _ H (-s2)).
 assert (0<r s1*p s1) by (apply Rmult_lt_0_compat; lra). assert (0<r (-s2)*-p (-s2)) by (apply Rmult_lt_0_compat; lra). lra. Qed.
