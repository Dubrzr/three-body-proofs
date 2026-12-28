(* In English: finitely many flights whose first state, seen backwards in time, and whose last state both satisfy the escape criterion of Evade14.v,
   give a solution defined for all time (globale_d): a body comes from infinity, the flights are followed, then a body goes away for ever. *)
(* Un nombre fini de vols dont l'etat de depart, vu a l'envers, et l'etat d'arrivee satisfont le critere d'evasion : un corps arrive de l'infini, les vols sont suivis, puis un corps s'en va. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10.
Require Import Evade14 Fini14. Import ListNotations. Open Scope R_scope.
Lemma envers w : sain w -> trv (rot (-1) 0 (pm 3 (S6 (RR w)))) = S6 w.
Proof. intros [a [b _]]. rewrite <- (ren_S6 w a b),pm3_ren',rot_rot. replace (-1*-1-0*0) with 1 by ring. replace (0*-1+-1*0) with 0 by ring. now rewrite rot_1,trv_trv. Qed.
Section Deux.
Variables (w:nat->v4)(ks:nat->nat)(TT:nat->R)(tm:R)(n:nat).
Hypotheses (t0m:0<tm)(HK:forall l, lt2 (ks l))(HT:forall l, tm<=TT l)(HV:forall l, (l<n)%nat -> vol tm (ks l) (w l) (w (S l)) (TT l))(n0:(0<n)%nat).
Hypotheses (Ca:crit (S6 (RR (w 0%nat))))(Cr:crit (S6 (w n))).
Notation tf := (tt6 TT).
Lemma h10 : 0<h1. Proof. unfold h1. lra. Qed.
Lemma tf0 l : 0<=tf l. Proof. induction l as [|l IH]. simpl. lra. change (tf (S l)) with (tf l+TT l). pose proof (HT l). lra. Qed.
Lemma tfm l m : (l<=m)%nat -> tf l<=tf m. Proof. induction 1 as [|m _ IH]. lra. change (tf (S m)) with (tf m+TT m). pose proof (HT m). lra. Qed.
Lemma avant T : 0<T -> exists b g, sol 1 b (-T) h1 /\ b 0 = S6 (w 0%nat) /\ forall t, -T<t<=0 -> b t = trv (rot (-1) 0 (pm 3 (g (-t)))) /\ parti (g (-t)) (6+11/10*(-t)).
Proof. intro T0. destruct (prolonge_tout _ h1 h10 Ca (crit_loc _ Ca) T) as [g [Sg G0]]. exists (fun t => trv (rot (-1) 0 (pm 3 (g (-t))))),g. split; [|split].
 - assert (S1: sol 1 (fun t => rot (-1) 0 (pm 3 (g t))) (-h1) T) by (apply sol_rot; [ring|]; now apply sol_pm). pose proof (sol_trv _ _ _ S1) as S2. rewrite Ropp_involutive in S2. eapply sol_inc; [| |exact S2]; lra.
 - rewrite Ropp_0,G0. apply envers. destruct (HV 0%nat n0) as [_ [Sw _]]. exact Sw.
 - intros t Ht. split. reflexivity. apply (parti_pour_toujours g h1 T h10 Sg). now rewrite G0. lra. Qed.
Lemma apres : exists f d c s, 0<d /\ c^2+s^2 = 1 /\ sol 1 f (-d) (tf n+d) /\ f 0 = S6 (w 0%nat) /\ (forall l, (l<=n)%nat -> exists c s, c^2+s^2 = 1 /\ f (tf l) = rot c s (Pm ks l (S6 (w l)))) /\ (forall l t, (l<n)%nat -> tf l<t<tf (S l) -> aire (f t)<>0) /\
 forall T, 0<T -> exists F g, sol 1 F (-d) (tf n+T) /\ (forall t, t<=tf n -> F t = f t) /\ (forall t, tf n<=t<tf n+T -> F t = rot c s (Pm ks n (g (t-tf n))) /\ parti (g (t-tf n)) (6+11/10*(t-tf n))).
Proof. destruct (recolle_f w ks TT tm n t0m HK HT HV n0 n (Nat.le_refl n)) as [f [d [d0 [Sf [F0 [FL NZ]]]]]]. destruct (FL n (Nat.le_refl n)) as [c [s [cs En]]]. pose proof h10 as h0.
 exists f,d,c,s. repeat (split; [assumption|]). intros T T0. destruct (prolonge_tout (S6 (w n)) h1 h0 Cr (crit_loc _ Cr) T) as [g [Sg G0]]. pose proof (tf0 n) as tn0. set (tn := tf n) in *.
 set (g' := fun t => rot c s (Pm ks n (g (t-tn)))). assert (Sg': sol 1 g' (tn-h1) (tn+T)). { apply sol_rot; auto. apply (Pm_solF ks n (fun t => g (t-tn))). pose proof (sol_dec 1 g _ _ tn Sg) as Q. eapply sol_inc; [| |exact Q]; lra. }
 set (r := Rmin d h1). assert (R0: 0<r /\ r<=d /\ r<=h1) by (unfold r; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]). assert (Et: g' tn = f tn) by (unfold g'; replace (tn-tn) with 0 by ring; now rewrite G0,En).
 exists (fun t => if Rle_dec t tn then f t else g' t),g. split; [|split].
 - apply (colle_sol 1 f g' tn (-d) (tn+T) r); try lra. eapply sol_inc; [| |exact Sf]; lra. eapply sol_inc; [| |exact Sg']; lra. now symmetry.
 - intros t Ht. destruct (Rle_dec t tn); [reflexivity|lra].
 - intros t Ht. split. destruct (Rle_dec t tn); [|reflexivity]. replace t with tn by lra. rewrite <- Et. reflexivity. apply (parti_pour_toujours g h1 T h0 Sg). now rewrite G0. lra. Qed.
Theorem globale_d : exists (G:R->etat) (c s:R), (forall A B, sol 1 G A B) /\ G 0 = S6 (w 0%nat) /\ (forall l, (l<=n)%nat -> exists c s, c^2+s^2 = 1 /\ G (tf l) = rot c s (Pm ks l (S6 (w l)))) /\ (forall l t, (l<n)%nat -> tf l<t<tf (S l) -> aire (G t)<>0) /\
 c^2+s^2 = 1 /\ (forall t, tf n<=t -> exists y, G t = rot c s (Pm ks n y) /\ parti y (6+11/10*(t-tf n))) /\ (forall t, t<=0 -> exists y, G t = trv (rot (-1) 0 (pm 3 y)) /\ parti y (6+11/10*(-t))).
Proof. destruct apres as [f [d [c [s [d0 [cs [Sf [F0 [FL [NZ LG]]]]]]]]]]. pose proof (tf0 n) as tn0. set (tn := tf n) in *. set (y0 := S6 (w 0%nat)) in *.
 assert (H: forall T, 0<T -> exists phi, sol 1 phi (-T) T /\ phi 0 = y0).
 { intros T T0. destruct (LG T T0) as [F [g [SF [Fa _]]]]. destruct (avant T T0) as [b [gb [Sb [B0 _]]]]. set (e := Rmin d h1). pose proof h10 as h0. assert (e0: 0<e /\ e<=d /\ e<=h1) by (unfold e; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
   exists (fun t => if Rle_dec t 0 then b t else F t). split. apply (colle_sol 1 b F 0 (-T) T e); try lra. eapply sol_inc; [| |exact Sb]; lra. eapply sol_inc; [| |exact SF]; lra. rewrite B0,Fa by lra. now rewrite F0. destruct (Rle_dec 0 0); [exact B0|lra]. }
 set (G := Gl y0). pose proof (Gl_sol y0 H) as SG. pose proof (Gl_0 y0 H) as GG. fold G in SG,GG.
 assert (UF: forall F A B, A<0<B -> sol 1 F A B -> F 0 = y0 -> forall t, A<t<B -> G t = F t). { intros F A B Hb SF E t Ht. apply (unicite G F A B 0); auto. congruence. }
 assert (Gf: forall t, 0<=t<=tn -> G t = f t) by (intros t Ht; apply (UF f (-d) (tn+d)); auto; lra).
 exists G,c,s. split. exact SG. split. exact GG.
 split. { intros l Hl. pose proof (tf0 l). pose proof (tfm l n Hl). rewrite Gf by (unfold tn; lra). now apply FL. }
 split. { intros l t Hl Ht. pose proof (tf0 l). pose proof (tfm (S l) n Hl). rewrite Gf by (unfold tn; lra). now apply (NZ l). }
 split. exact cs. split.
 - intros t Ht. destruct (LG (t-tn+1) ltac:(lra)) as [F [g [SF [Fa Fb]]]]. destruct (Fb t ltac:(lra)) as [e1 e2]. exists (g (t-tn)). split; auto. rewrite <- e1. apply (UF F (-d) (tn+(t-tn+1))); auto; try lra. rewrite Fa by lra. exact F0.
 - intros t Ht. destruct (avant (-t+1) ltac:(lra)) as [b [g [Sb [B0 Bt]]]]. destruct (Bt t ltac:(lra)) as [e1 e2]. exists (g (-t)). split; auto. rewrite <- e1. pose proof h10. apply (UF b (-(-t+1)) h1); auto; lra. Qed.
End Deux.
