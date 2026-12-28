(* Justesse des pentes en boules. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM PenteM.
Import ListNotations. Open Scope R_scope.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc).
Variable mu:ms. Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : presque mu cz.
Variables a b b1 : BigZ.t. Hypotheses (a0:(0<=zz a)%Z)(b0:(0<=zz b)%Z)(Eb:zz b1 = (zz b+1)%Z).
Notation hr := (hr a b).
Variables y y' d:etat. Notation F := (coef mu hr y). Notation F' := (coef mu hr y'). Notation K := (dcoef mu hr F F' d).
Variable J:jet. Variable N:nat. Hypotheses (RJ: R1 P Sc mu a b y N J)(RJ': R1 P Sc mu a b y' N J).
Notation W := (direct J).
Definition R2 n (L:djet) := (forall p c, Forall2 inb (Rv (K p c) (S n)) (dc L p c)) /\ (forall p, Forall2 inb (Rv (D2 F F' K p) n) (dg2 L p)) /\ (forall p, Forall2 inb (Rv (DC F F' K p) n) (dcu L p)) /\ (forall p, Forall2 inb (Rv (DP F F' K p) n) (dpr L p)).
Lemma dstep_ok n L k : (n<N)%nat -> zz k = Z.of_nat (S n) -> R2 n L -> R2 (S n) (dstep P Sc cz a b b1 W L k).
Proof. intros Nn Hk [HL [H2 [H3 H4]]].
 assert (c1: forall p c x X, Forall2 inb (Rv x (S n)) X -> inb (PS_mult (F p c) x n) (dot P Sc X (fc W p c))). { intros p c x X H. cbn [direct fc]. rewrite tab_ok,renv_ok. apply conv_ok with (S N); auto. apply RJ. }
 assert (c1': forall p c x X, Forall2 inb (Rv x (S n)) X -> inb (PS_mult (F' p c) x n) (dot P Sc X (fc W p c))). { intros p c x X H. cbn [direct fc]. rewrite tab_ok,renv_ok. apply conv_ok with (S N); auto. apply RJ'. }
 assert (c2: forall p x X, Forall2 inb (Rv x (S n)) X -> inb (PS_mult (g2 F' p) x n) (dot P Sc X (fg2 W p))). { intros p x X H. cbn [direct fg2]. rewrite tab3_ok,renv_ok. apply conv_ok with N; auto. apply RJ'. }
 assert (c3: forall p x X, Forall2 inb (Rv x (S n)) X -> inb (PS_mult (cub (F' p CG)) x n) (dot P Sc X (fcu W p))). { intros p x X H. cbn [direct fcu]. rewrite tab3_ok,renv_ok. apply conv_ok with N; auto. apply RJ'. }
 assert (c4: forall p x X, Forall2 inb (Rv x (S n)) X -> inb (PS_mult (pr F p) x n) (dot P Sc X (fpr W p))). { intros p x X H. cbn [direct fpr]. rewrite tab3_ok,renv_ok. apply conv_ok with N; auto. apply RJ. }
 cbv delta [dstep]; cbv beta.
 entre w2_. assert (E2: forall p, Forall2 inb (Rv (D2 F F' K p) (S n)) (w2_ p)). { intro p. unfold w2_. rewrite tab3_ok. apply cons_ok; auto. unfold D2. apply plus_ok; auto; first [apply c1,HL|apply c1',HL]. }
 entre wu_. assert (E3: forall p, Forall2 inb (Rv (DC F F' K p) (S n)) (wu_ p)). { intro p. unfold wu_. rewrite tab3_ok. apply cons_ok; auto. unfold DC. apply plus_ok; auto; first [apply c1,E2|apply c2,HL]. }
 entre wp_. assert (E4: forall p, Forall2 inb (Rv (DP F F' K p) (S n)) (wp_ p)). { intro p. unfold wp_. rewrite tab3_ok. apply cons_ok; auto. unfold DP. apply plus_ok; auto; apply plus_ok; auto; first [apply c1,HL|apply c1',HL]. }
 entre wx_. assert (E5: forall p, inb (DA F F' K p CX n) (wx_ p)). { intro p. unfold wx_. rewrite tab3_ok. unfold DA. apply plus_ok; auto; first [apply c1,E3|apply c3,HL]. }
 entre wy_. assert (E6: forall p, inb (DA F F' K p CY n) (wy_ p)). { intro p. unfold wy_. rewrite tab3_ok. unfold DA. apply plus_ok; auto; first [apply c1,E3|apply c3,HL]. }
 entre wg_. assert (E7: forall p, inb (DD F F' K p n) (wg_ p)). { intro p. unfold wg_. rewrite tab3_ok. unfold DD. apply plus_ok; auto; first [apply c4,E3|apply c3,E4]. }
 clearbody w2_ wu_ wp_ wx_ wy_ wg_. split; [|split; [|split]]; cbn [dc dg2 dcu dpr]; auto.
 intros p c. rewrite tab_ok. apply cons_ok; [|apply HL]. rewrite dcoef_S. unfold dnxt. destruct c.
 - apply lin1_ok; auto. apply (tete_ok P Sc (K p CU)). apply HL. - apply lin1_ok; auto. apply (tete_ok P Sc (K p CV)). apply HL. - now apply cmb_ok. - now apply cmb_ok. - now apply lin2_ok. Qed.
Lemma dloop_ok m : forall n L k, (n+m<=N)%nat -> zz k = Z.of_nat (S n) -> R2 n L -> R2 (n+m) (dloop P Sc cz a b b1 W m k L).
Proof. induction m as [|m IH]; intros n L k Nn Hk H; cbn [dloop]. now rewrite Nat.add_0_r. replace (n+S m)%nat with (S n+m)%nat by lia. apply IH. lia. rewrite BigZ.spec_succ,Hk. lia. apply dstep_ok; auto. lia. Qed.
Lemma djets_ok D : (forall p c, inb (d p c) (D p c)) -> R2 N (djets P Sc cz a b b1 W D N).
Proof. intro H. unfold djets. apply (dloop_ok N 0). lia. reflexivity. split; [|repeat split; intros; constructor]. intros p c. cbn [dc]. rewrite tab_ok. constructor; [apply H|constructor]. Qed.
End Ok.
