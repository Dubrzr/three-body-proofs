(* Un lien du reseau, ecrit dans la variable w = tan (E/2) ou tan ((E-PI)/2), donne un morceau de solution dans la variable E. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import LienOk Passage Etoile.
Open Scope R_scope.
Definition ph (I:bool) := if I then 0 else PI.
Definition sg_ (rv:bool) : R := if rv then -1 else 1.
Definition ang (rv:bool) (w0 T E0 E:R) := (if rv then atan (w0+T) else atan w0)+sg_ rv*((E-E0)/2).
Definition lap (w0 T:R) := 2*(atan (w0+T)-atan w0).
Definition debph (rv I:bool) (w0 T:R) := if rv then -(2*atan (w0+T)+ph I) else 2*atan w0+ph I.
Definition finph (rv I:bool) (w0 T:R) := if rv then -(2*atan w0+ph I) else 2*atan (w0+T)+ph I.
Definition meme (E th:R) := cos E = cos th /\ sin E = sin th.
Lemma meme_plus E th d : meme E th -> meme (E+d) (th+d). Proof. intros [A B]. split. now rewrite !cos_plus,A,B. now rewrite !sin_plus,A,B. Qed.
Lemma lap_fin rv I w0 T : debph rv I w0 T+lap w0 T = finph rv I w0 T. Proof. unfold debph,finph,lap. destruct rv; ring. Qed.
Lemma aa_ph I th : -PI/2<th<PI/2 -> (1+cos (2*th+ph I))/2 = aa I (tan th).
Proof. intro H. assert (C: 0<cos th) by (apply cos_gt_0; lra). assert (Q: ee (tan th) = cos th*cos th). { unfold ee,tan. pose proof (sin2_cos2 th) as S. unfold Rsqr in S. replace (1+(sin th/cos th)^2) with ((sin th*sin th+cos th*cos th)/(cos th*cos th)) by (field; lra). rewrite S. field. lra. }
 destruct I; cbn [ph aa]. rewrite Rplus_0_r,cos_2a_cos,Q. field. rewrite neg_cos,cos_2a_cos,Q. field. Qed.
Lemma tan_entre a b th : atan a<th<atan b -> a<tan th<b /\ -PI/2<th<PI/2.
Proof. intro H. pose proof (atan_bound a). pose proof (atan_bound b). assert (T: -(PI/2)<th<PI/2) by lra. split; [|lra]. pose proof (atan_tan th T) as A. split; apply Rnot_le_lt; intro L; destruct (Rle_lt_or_eq_dec _ _ L) as [K|K].
 pose proof (atan_increasing _ _ K). lra. rewrite <- K in H. lra. pose proof (atan_increasing _ _ K). lra. rewrite <- K in A. lra. Qed.
Definition mor (z:R->list R) (rv:bool) (w0 T E0:R) (E:R) (r:nat) : R := sgn 1 1 (sg_ rv) r*nth (3+r) (z (tan (ang rv w0 T E0 E)-w0)) 0.
Definition morc (z:R->list R) (sx sy:R) (rv:bool) (w0 T E0:R) (E:R) (r:nat) : R := sgn sx sy (sg_ rv) r*nth (3+r) (z (tan (ang rv w0 T E0 E)-w0)) 0.
Lemma un_sg rv : un (sg_ rv). Proof. destruct rv; [right|left]; reflexivity. Qed.
Lemma mor_vrai z rv I w0 T E0 E : 0<=T -> meme E0 (debph rv I w0 T) -> -PI/2<ang rv w0 T E0 E<PI/2 -> newton I w0 z (tan (ang rv w0 T E0 E)-w0) -> vrai (mor z rv w0 T E0) E.
Proof. intros HT M B N. set (th:=ang rv w0 T E0 E) in *. unfold newton in N. cbv zeta in N. replace (w0+(tan th-w0)) with (tan th) in N by ring.
 assert (A: aE E = aa I (tan th)). { rewrite <- aa_ph by exact B. unfold aE. f_equal. f_equal. replace E with (E0+(E-E0)) by ring. destruct (meme_plus _ _ (E-E0) M) as [C _]. rewrite C. unfold debph. unfold th,ang. destruct rv; cbn [sg_].
   rewrite <- cos_neg. f_equal. field. f_equal. field. }
 destruct N as (L1&L2&DX&DY&DU&DV). set (t0:=tan th-w0) in *. set (X:=nth 3 (z t0) 0) in *. set (Y:=nth 4 (z t0) 0) in *. set (U:=nth 5 (z t0) 0) in *. set (V:=nth 6 (z t0) 0) in *. set (a:=aa I (tan th)) in *.
 assert (S2: sg_ rv*sg_ rv = 1) by (destruct rv; cbn [sg_]; ring).
 assert (Dt: is_derive (fun s => tan (ang rv w0 T E0 s)-w0) E ((1+tan th^2)*(sg_ rv/2))).
 { assert (C: cos th<>0) by (apply Rgt_not_eq,cos_gt_0; lra). unfold ang in *. assert (Dth: is_derive (fun s => (if rv then atan (w0+T) else atan w0)+sg_ rv*((s-E0)/2)) E (sg_ rv/2)) by (auto_derive; auto; field).
   assert (Dtan: is_derive tan th (1+tan th^2)). { replace (1+tan th^2) with (tan th^2+1) by ring. apply is_derive_tan. exact C. }
   replace ((1+tan th^2)*(sg_ rv/2)) with (sg_ rv/2*(1+tan th^2)-0) by ring. apply (is_derive_minus (K:=R_AbsRing) (V:=R_NormedModule) (fun s => tan ((if rv then atan (w0+T) else atan w0)+sg_ rv*((s-E0)/2))) (fun _ => w0)); [|apply (is_derive_const (K:=R_AbsRing) (V:=R_NormedModule) w0 E)]. apply (is_derive_comp tan); [exact Dtan|exact Dth]. }
 assert (W: ee (tan th)*(1+tan th^2) = 1). { unfold ee. field. pose proof (pow2_ge_0 (tan th)). lra. }
 assert (CH: forall i v, is_derive (fun s => nth i (z s) 0) t0 v -> is_derive (fun s => nth i (z (tan (ang rv w0 T E0 s)-w0)) 0) E ((1+tan th^2)*(sg_ rv/2)*v)) by (intros i v Hv; apply (is_derive_comp (fun s => nth i (z s) 0) (fun s => tan (ang rv w0 T E0 s)-w0)); [exact Hv|exact Dt]).
 assert (V0: forall r, mor z rv w0 T E0 E r = sgn 1 1 (sg_ rv) r*nth (3+r) (z t0) 0) by reflexivity.
 split.
 - unfold libre. rewrite !V0,A. cbn [sgn Nat.add]. rewrite !Rmult_1_l. split; [exact L1|exact L2].
 - intros r Hr. unfold champ. rewrite !V0,A. cbv zeta. cbn [sgn Nat.add]. fold X Y U V.
   assert (G: forall v, is_derive (fun s => nth (3+r) (z (tan (ang rv w0 T E0 s)-w0)) 0) E v -> is_derive (fun s => mor z rv w0 T E0 s r) E (sgn 1 1 (sg_ rv) r*v)) by (intros v Hv; apply is_derive_scal; exact Hv).
   destruct r as [|[|[|[|r]]]]; [| | | |lia]; cbn [Nat.add] in *.
   + specialize (G _ (CH _ _ DX)). cbn [sgn] in G. match goal with |- is_derive _ _ ?g => match type of G with is_derive _ _ ?v => replace g with v; [exact G|] end end. transitivity (2*a*(sg_ rv)*U*(ee (tan th)*(1+tan th^2))). field. rewrite W. ring.
   + specialize (G _ (CH _ _ DY)). cbn [sgn] in G. match goal with |- is_derive _ _ ?g => match type of G with is_derive _ _ ?v => replace g with v; [exact G|] end end. transitivity (2*a*(sg_ rv)*V*(ee (tan th)*(1+tan th^2))). field. rewrite W. ring.
   + specialize (G _ (CH _ _ DU)). cbn [sgn] in G. match goal with |- is_derive _ _ ?g => match type of G with is_derive _ _ ?v => replace g with v; [exact G|] end end. rewrite !Rmult_1_l. match goal with |- _ = -a*?K => transitivity (-a*K*(sg_ rv*sg_ rv)*(ee (tan th)*(1+tan th^2))) end. field. rewrite W,S2. ring.
   + specialize (G _ (CH _ _ DV)). cbn [sgn] in G. match goal with |- is_derive _ _ ?g => match type of G with is_derive _ _ ?v => replace g with v; [exact G|] end end. rewrite !Rmult_1_l. match goal with |- _ = -a*?K => transitivity (-a*K*(sg_ rv*sg_ rv)*(ee (tan th)*(1+tan th^2))) end. field. rewrite W,S2. ring. Qed.
Lemma morc_vrai z sx sy rv I w0 T E0 E : un sx -> un sy -> 0<=T -> meme E0 (debph rv I w0 T) -> -PI/2<ang rv w0 T E0 E<PI/2 -> newton I w0 z (tan (ang rv w0 T E0 E)-w0) -> vrai (morc z sx sy rv w0 T E0) E.
Proof. intros HX HY HT M B N. pose proof (mor_vrai _ _ _ _ _ _ _ HT M B N) as V. assert (E1: 1*E+0 = E) by ring. rewrite <- E1 in V. apply (sym_vrai sx sy 1 0) in V; auto; [|left; reflexivity|now rewrite E1].
 assert (Q: forall s r, (r<4)%nat -> tourne sx sy 1 0 (mor z rv w0 T E0) s r = morc z sx sy rv w0 T E0 s r). { intros s r Hr. unfold tourne,mor,morc. replace (1*s+0) with s by ring. rewrite <- Rmult_assoc. f_equal. destruct r as [|[|[|r]]]; cbn [sgn]; ring. }
 destruct V as [[L1 L2] D]. split. unfold libre in *. rewrite !Q in L1,L2 by lia. split; assumption. intros r Hr. specialize (D r Hr). rewrite (champ_ext E _ (morc z sx sy rv w0 T E0 E)) in D by (auto; intros; now apply Q). eapply is_derive_ext; [|exact D]. intro s. now apply Q. Qed.
Theorem morceau z sx sy rv I w0 T E0 : un sx -> un sy -> 0<=T -> meme E0 (debph rv I w0 T) -> (exists dl, 0<dl /\ forall t, -dl<t<T+dl -> newton I w0 z t) ->
 (exists dl, 0<dl /\ forall E, E0-dl<E<E0+lap w0 T+dl -> vrai (morc z sx sy rv w0 T E0) E) /\
 (forall r, morc z sx sy rv w0 T E0 E0 r = sgn sx sy (sg_ rv) r*nth (3+r) (z (if rv then T else 0)) 0) /\ (forall r, morc z sx sy rv w0 T E0 (E0+lap w0 T) r = sgn sx sy (sg_ rv) r*nth (3+r) (z (if rv then 0 else T)) 0).
Proof. intros HX HY HT M [dl [D1 D2]]. split; [|split].
 - assert (I0: atan (w0-dl)<atan w0) by (apply atan_increasing; lra). assert (I1: atan (w0+T)<atan (w0+T+dl)) by (apply atan_increasing; lra). set (m:=Rmin (atan w0-atan (w0-dl)) (atan (w0+T+dl)-atan (w0+T))). assert (Hm:0<m) by (apply Rmin_pos; lra).
   pose proof (Rmin_l (atan w0-atan (w0-dl)) (atan (w0+T+dl)-atan (w0+T))) as M1. pose proof (Rmin_r (atan w0-atan (w0-dl)) (atan (w0+T+dl)-atan (w0+T))) as M2. fold m in M1,M2. exists (2*m). split. lra. intros E HE. unfold lap in HE.
   assert (B: atan (w0-dl)<ang rv w0 T E0 E<atan (w0+T+dl)) by (unfold ang; destruct rv; cbn [sg_]; lra). destruct (tan_entre _ _ _ B) as [B1 B2]. apply (morc_vrai z sx sy rv I); auto. apply D2. lra.
 - intro r. unfold morc,ang. replace ((if rv then atan (w0+T) else atan w0)+sg_ rv*((E0-E0)/2)) with (if rv then atan (w0+T) else atan w0) by field. destruct rv; rewrite tan_atan; do 3 f_equal; ring.
 - intro r. unfold morc,ang,lap. replace ((if rv then atan (w0+T) else atan w0)+sg_ rv*((E0+2*(atan (w0+T)-atan w0)-E0)/2)) with (if rv then atan w0 else atan (w0+T)) by (destruct rv; cbn [sg_]; field). destruct rv; rewrite tan_atan; do 3 f_equal; ring. Qed.
