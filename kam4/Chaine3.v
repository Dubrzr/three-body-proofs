(* La chaine des pas : le developpement d'ordre 3 de l'arrivee, le long de toute l'orbite. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pasn Pas3b Pas3ok. Import ListNotations. Open Scope R_scope.
Definition D0 : dirv := Dv [] 0%bigZ [] 0%bigZ [] 0%bigZ.
Lemma pas3l_ok N K2 s a s' X0 : forall L L', pas3l N K2 s a s' X0 L = Some L' -> length L' = length L /\ forall k, (k<length L)%nat -> pas3 N K2 s a s' X0 (nth k L D0) = Some (nth k L' D0).
Proof. induction L as [|D L IH]; intros L' H; cbn [pas3l] in H. injection H as <-. split; auto. intros k Hk. cbn in Hk. lia.
 destruct (pas3 N K2 s a s' X0 D) as [D'|] eqn:E; [|discriminate]. destruct (pas3l N K2 s a s' X0 L) as [M|] eqn:EL; [|discriminate]. injection H as <-. destruct (IH _ eq_refl) as [LL HL]. split. cbn. now rewrite LL. intros [|k] Hk; cbn [nth]; auto. apply HL. cbn in Hk. lia. Qed.
Lemma phys_g z T T' M r : 0<=T' -> phys z (T+T') M r -> phys z T M r. Proof. intros H P e He. destruct (P e He) as [A [B C]]. split; [|split]; intros t i Ht Hi; [apply A|apply B|apply C]; auto; lra. Qed.
Lemma phys_d z T T' M r : 0<=T -> phys z (T+T') M r -> phys (fun e t => z e (T+t)) T' M r.
Proof. intros H P e He. destruct (P e He) as [A [B C]]. split; [|split]; intros t i Ht Hi; [|apply B; auto; lra|apply C; auto; lra].
 pose proof (A (T+t) i ltac:(lra) Hi) as Q. replace (F (z e (T+t)) i) with (scal (1:R_AbsRing) (F (z e (T+t)) i:R_NormedModule)) by (unfold scal; cbn; unfold mult; cbn; ring).
 apply (is_derive_comp (V:=R_NormedModule) (fun t => z e t i) (fun t => T+t) t _ 1 Q). auto_derive; auto; ring. Qed.
Definition okC (s:etat2) (L:list dirv) (l:list BigZ.t) (s':etat2) (L':list dirv) := length L' = length L /\ forall x k X1 X2 X3, dedans s x -> (k<length L)%nat -> okD s (nth k L D0) X1 X2 X3 -> exists X1' X2' X3', okD s' (nth k L' D0) X1' X2' X3' /\ forall (z:R->R->vec) M r, 0<r -> phys z (duree l) M r -> (forall i, (i<8)%nat -> J3 (fun e => z e 0 i) (e8J x X1 X2 X3 i)) -> forall i, (i<8)%nat -> J3 (fun e => z e (duree l) i) (e8J (flot l x) X1' X2' X3' i).
Lemma duree_c a l : duree (a::l) = TT a+duree l. Proof. reflexivity. Qed.
Theorem chaine3_ok N0 N1 N K K2 l : forall s L s' L', wf s -> chaine3 N0 N1 N K K2 l s L = Some (s',L') -> wf s' /\ 0<=duree l /\ okC s L l s' L' /\ (l <> [] -> mene s s' l).
Proof. induction l as [|a l IH]; intros s L s' L' W H; cbn [chaine3] in H.
 - injection H as <- <-. split; auto. split. unfold duree; cbn. lra. split; [|intro n; now contradiction n]. split; auto. intros x k X1 X2 X3 Dx Hk O. exists X1,X2,X3. split; auto.
 - destruct (pas2n N0 N1 K s a) as [t|] eqn:E1; [|discriminate]. destruct (complet (boite s)) as [X0|] eqn:E2; [|discriminate]. destruct (pas3l N K2 s a t X0 L) as [M|] eqn:E3; [|discriminate]. destruct (pas2n_ok N0 N1 K s t a W E1) as [Wt [Ha [P1 [P2 P3]]]]. destruct (pas3l_ok _ _ _ _ _ _ _ _ E3) as [LM HM].
   destruct (IH _ _ _ _ Wt H) as [W' [d0 [[LL OC] MM]]]. pose proof (T0 a Ha) as [t1 _]. split; auto. rewrite duree_c. split. lra. split. split. now rewrite LL.
   + intros x k X1 X2 X3 Dx Hk O. destruct (pas3_ok N0 N1 N K K2 s t a X0 _ _ W E1 E2 (HM k Hk) x X1 X2 X3 Dx O) as [Y1 [Y2 [Y3 [O' J']]]]. destruct (P1 x Dx) as [_ [_ [_ [Dt _]]]]. destruct (OC (Phi a x) k Y1 Y2 Y3 Dt ltac:(lia) O') as [Z1 [Z2 [Z3 [O'' J'']]]].
     exists Z1,Z2,Z3. split; auto. intros z B r r0 Hz Hz0 i Hi. pose proof (J' z B r r0 (phys_g _ _ _ _ _ d0 Hz) Hz0) as Q1. apply (J'' (fun e t => z e (TT a+t)) B r r0 (phys_d _ _ _ _ _ (Rlt_le _ _ t1) Hz)); auto. intros j Hj. apply (J3_ext' (fun e => z e (TT a) j)). intro e. now rewrite Rplus_0_r. now apply Q1.
   + intros _. assert (M1: mene s t [a]). { assert (E: duree [a] = TT a) by (unfold duree; cbn; ring). unfold mene. rewrite E. split; [|split]; auto. } destruct l as [|b l]. cbn [chaine3] in H. injection H as <- _. exact M1. apply (mene_app s t s' [a] (b::l)); auto. apply MM. discriminate. Qed.
