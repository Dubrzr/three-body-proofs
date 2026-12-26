(* L'unicite : tout douzieme de huit a son depart dans la petite boite, et il n'y en a qu'un. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Huit5 Huit6 Huit7 Huit8 Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot ProgH Huit1 Huit3 Huit4 Huit9 Huit10 Huit14 Huit15 Huit16 Huit17 Huit18 Huit19 Huit20 Huit24 Net Centre Boites Arbre8. Require Import Statement9. Import ListNotations. Open Scope R_scope.
Lemma toutes_deux : forallb netc toutes = true /\ forallb essai toutes = true.
Proof. pose proof toutes_ok as H. rewrite forallb_forall in H. split; apply forallb_forall; intros k Hk; specialize (H k Hk); apply andb_true_iff in H; tauto. Qed.
Lemma bk_ok : netb bk = true /\ contracte bk Cbk 9 10 = true. Proof. pose proof boite_unique as H. now apply andb_true_iff in H. Qed.
Lemma dedans m A B T : eight_arc m A B T -> 0<=pA m -> dans_boite bk (pA m) (qA m*qA m).
Proof. intros H p0. exact (partout m A B T bk toutes t8 H p0 (proj1 bk_ok) (proj1 toutes_deux) (proj2 toutes_deux) recouvre). Qed.
Lemma positifs m A B T m' A' B' T' : eight_arc m A B T -> eight_arc m' A' B' T' -> 0<=pA m -> 0<=pA m' -> semblable m m' T T' (fun i => i).
Proof. intros H H' p p'. destruct (meme_depart bk Cbk 9 10 m A B T m' A' B' T' (proj2 bk_ok) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) H H' (dedans m A B T H p) (dedans m' A' B' T' H' p')) as [E1 [E2 E3]]. exact (memes m A B T m' A' B' T' H H' E1 E2 E3). Qed.
Lemma sw_sw i : body i -> sw (sw i) = i. Proof. intros [->|[->| ->]]; reflexivity. Qed.
Theorem seul m A B T m' A' B' T' : eight_arc m A B T -> eight_arc m' A' B' T' -> exists s, (s = (fun i => i) \/ s = sw) /\ semblable m m' T T' s.
Proof. intros H H'. pose proof (arc_ech m A B T H) as G. pose proof (arc_ech m' A' B' T' H') as G'. destruct (pq_ech m ltac:(apply H)) as [e1 _]. destruct (pq_ech m' ltac:(apply H')) as [e1' _].
 destruct (Rle_dec 0 (pA m)) as [p|p]; destruct (Rle_dec 0 (pA m')) as [p'|p'].
 - exists (fun i => i). split; [now left|]. exact (positifs _ _ _ _ _ _ _ _ H H' p p').
 - exists sw. split; [now right|]. destruct (positifs _ _ _ _ _ _ _ _ H G' p ltac:(lra)) as [c [a [b [e [dx [dy [c0 [cs [He [ET K]]]]]]]]]]. exists c,a,b,e,dx,dy. repeat (split; [assumption|]). intros t i Ht Hi. exact (K t i Ht Hi).
 - exists sw. split; [now right|]. destruct (positifs _ _ _ _ _ _ _ _ G H' ltac:(lra) p') as [c [a [b [e [dx [dy [c0 [cs [He [ET K]]]]]]]]]]. exists c,a,b,e,dx,dy. repeat (split; [assumption|]). intros t i Ht Hi. pose proof (K t (sw i) Ht (sw_body i Hi)) as Q. cbn [x y vx vy ech12] in Q. rewrite (sw_sw i Hi) in Q. exact Q.
 - exists (fun i => i). split; [now left|]. destruct (positifs _ _ _ _ _ _ _ _ G G' ltac:(lra) ltac:(lra)) as [c [a [b [e [dx [dy [c0 [cs [He [ET K]]]]]]]]]]. exists c,a,b,e,dx,dy. repeat (split; [assumption|]). intros t i Ht Hi. pose proof (K t (sw i) Ht (sw_body i Hi)) as Q. cbn [x y vx vy ech12] in Q. rewrite (sw_sw i Hi) in Q. exact Q. Qed.
Lemma ke : contracte be Cbe 1 2 = true /\ centre be Cbe = true. Proof. pose proof boite_existe as H. now apply andb_true_iff in H. Qed.
Theorem il_existe : exists m A B T, eight_arc m A B T /\ dist m 1 3 T<>dist m 2 3 T.
Proof. exact (existe be Cbe 1 2 (proj1 ke) ltac:(vm_compute; reflexivity) ltac:(vm_compute; discriminate) (proj2 ke)). Qed.
Theorem z_existe : exists z a B T p q, douzieme z a B T p q.
Proof. exact (existe_z be Cbe 1 2 (proj1 ke) ltac:(vm_compute; reflexivity) ltac:(vm_compute; discriminate) (proj2 ke)). Qed.
