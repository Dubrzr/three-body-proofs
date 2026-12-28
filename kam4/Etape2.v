(* L'etape d'ordre 2, en gardant la trace des termes d'ordre 3. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Subst Subst2 Norm Mots Grando Etape. Import ListNotations. Open Scope C_scope.
Lemma pw_prod (f:list nat->C) (g:nat->C) Z : pw 3 (fun w => match w with [a;b;d] => g d*f [a;b] | _ => 0 end) Z = pw 2 f Z*(Z 0%nat*g 0%nat+Z 1%nat*g 1%nat+Z 2%nat*g 2%nat+Z 3%nat*g 3%nat).
Proof. cbn [pw]. rewrite !S4_c. ring. Qed.
Lemma x2_l c F Z : pw 3 (fun w => match w with [a;b;d] => S4c (fun k => c [a;k]*F k [b;d]) | _ => 0 end) Z = S4c (fun a => Z a*S4c (fun k => c [a;k]*pw 2 (F k) Z)).
Proof. change (pw 3 ?c Z) with (S4c (fun i => Z i*pw 2 (fun w => c (i::w)) Z)). apply S4_ext. intros a _. f_equal. rewrite <- pw_S4. apply (pw_ext 2); auto. intros w L _. destruct w as [|b [|d [|]]]; try discriminate. reflexivity. Qed.
Lemma x2_r c F Z : pw 3 (fun w => match w with [a;b;d] => S4c (fun i => c [i;d]*F i [a;b]) | _ => 0 end) Z = S4c (fun i => pw 2 (F i) Z*S4c (fun d => Z d*c [i;d])).
Proof. rewrite (pw_ext 3 _ (fun w => (fun w:list nat => match w with [a;b;d] => c [0%nat;d]*F 0%nat [a;b] | _ => 0 end:C) w+(fun w:list nat => match w with [a;b;d] => c [1%nat;d]*F 1%nat [a;b] | _ => 0 end:C) w+(fun w:list nat => match w with [a;b;d] => c [2%nat;d]*F 2%nat [a;b] | _ => 0 end:C) w+(fun w:list nat => match w with [a;b;d] => c [3%nat;d]*F 3%nat [a;b] | _ => 0 end:C) w) Z Z); auto.
 - rewrite !pw_plus. rewrite (pw_prod (F 0%nat) (fun d => c [0%nat;d])),(pw_prod (F 1%nat) (fun d => c [1%nat;d])),(pw_prod (F 2%nat) (fun d => c [2%nat;d])),(pw_prod (F 3%nat) (fun d => c [3%nat;d])). rewrite !S4_c. ring.
 - intros w L _. destruct w as [|a [|b [|d [|]]]]; try discriminate. now rewrite S4_c. Qed.
Lemma x2_ok c c' F Z : pw 3 (x2c c c' F) Z = S4c (fun a => Z a*S4c (fun k => c [a;k]*pw 2 (F k) Z))+S4c (fun i => pw 2 (F i) Z*S4c (fun d => Z d*c' [i;d])).
Proof. rewrite <- x2_l,<- x2_r,<- pw_plus. apply (pw_ext 3); auto. intros w L _. destruct w as [|a [|b [|d [|]]]]; try discriminate. reflexivity. Qed.
Lemma pw2_som c X Y : pw 2 c (fun i => X i+Y i) = pw 2 c X+(S4c (fun a => X a*S4c (fun k => c [a;k]*Y k))+S4c (fun i => Y i*S4c (fun d => X d*c [i;d])))+pw 2 c Y.
Proof. cbn [pw]. rewrite !S4_c. ring. Qed.
Section Pas2.
Variables (u:nat->C)(h d F G:nat->list nat->C)(P:vec->vec).
Hypotheses (cF:cjF F)(cG:cjF G).
Hypothesis HP : forall i, (i<4)%nat -> EQ 4 (fun X => zz (P X) i) (fun X => u i*zz X i+pw 2 (h i) (zz X)+pw 3 (d i) (zz X)).
Definition KK i w := u i*F i w+h i w.
Definition phi (X:vec) (i:nat) : C := pw 2 (F i) (zz X). Definition kap (X:vec) (i:nat) : C := pw 2 (KK i) (zz X).
Lemma phi2 i : OO 2 (fun X => phi X i). Proof. apply OO_pw. Qed. Lemma kap2 i : OO 2 (fun X => kap X i). Proof. apply OO_pw. Qed.
Lemma P22 c Z : (forall i, (i<4)%nat -> OO 2 (fun X => Z X i)) -> OO 4 (fun X => pw 2 c (Z X)).
Proof. intro H. destruct (O4 2 Z H) as [M [r [m0 [r0 Q]]]]. destruct (pw_borne 2 c) as [L [l0 HL]]. exists (L*M^2)%R,r. split. apply Rmult_le_pos; auto. now apply pow_le. split; auto. intros t X Ht B. eapply Rle_trans; [apply (HL (Z X) (M*t^2)%R)|]. apply Rmult_le_pos; auto. apply pow_le; lra. intros i Hi. exact (Q i Hi t X Ht B). right. ring. Qed.
Lemma mil2 i : (i<4)%nat -> EQ 4 (fun X => zz (P (Ph 2 F X)) i) (fun X => u i*zz X i+kap X i+pw 3 (fun w => d i w+x2c (h i) (h i) F w) (zz X)).
Proof. intro Hi. eapply EQ_trans; [exact (EQ_comp 4 _ _ (Ph 2 F) (HP i Hi) (doux_Ph 2 F ltac:(lia)))|]. cbv beta.
 apply EQ_trans with (fun X => u i*(zz X i+phi X i)+(pw 2 (h i) (zz X)+pw 3 (x2c (h i) (h i) F) (zz X))+pw 3 (d i) (zz X)).
 - apply EQ_plus; [apply EQ_plus|]. + apply (EQ_ext 4 (fun X => u i*zz (Ph 2 F X) i) (fun X => u i*zz (Ph 2 F X) i)); auto. intro X. now rewrite zz_Ph. apply EQ_refl.
   + apply EQ_sym. apply (EQ_ext 4 (fun X => pw 2 (h i) (zz X)+pw 3 (x2c (h i) (h i) F) (zz X)) (fun X => (pw 2 (h i) (zz X)+pw 3 (x2c (h i) (h i) F) (zz X))+pw 2 (h i) (phi X))); auto. 2: { apply EQ_0. apply P22. intros j _. apply phi2. }
     intro X. rewrite (pw_ext 2 (h i) (h i) (zz (Ph 2 F X)) (fun j => zz X j+phi X j)); auto. 2: { intros j Hj. now rewrite zz_Ph. } rewrite pw2_som,x2_ok. reflexivity.
   + apply (EQ_pwk 3 2); try lia. exact (zPh1 2 F (le_n _) cF). exact zO1. first [exact (zPh2 2 F cF)|exact (zPh2 2 F (le_n _) cF)].
 - apply (EQ_ext 4 (fun X => u i*zz X i+kap X i+pw 3 (fun w => d i w+x2c (h i) (h i) F w) (zz X)) (fun X => u i*zz X i+kap X i+pw 3 (fun w => d i w+x2c (h i) (h i) F w) (zz X))); [|auto|apply EQ_refl]. intro X. unfold kap,KK,phi. rewrite !pw_plus,pw_scal. ring. Qed.
Definition g1 i w := G i w*u (nth 0 w 0%nat). Definition g2 i w := G i w*u (nth 1 w 0%nat).
Theorem etape2 i : (i<4)%nat -> EQ 4 (fun X => zz (Ph 2 (fun i w => -G i w) (P (Ph 2 F X))) i)
  (fun X => u i*zz X i+pw 2 (fun w => h i w+u i*F i w-uwc u w*G i w) (zz X)+pw 3 (fun w => d i w+x2c (h i) (h i) F w-x2c (g1 i) (g2 i) KK w) (zz X)).
Proof. intro Hi. set (W := fun X i => u i*zz X i). assert (W1: O1 W) by (intros j Hj; apply OO_scal; now apply OO_zz).
 assert (M3: forall j, (j<4)%nat -> EQ 3 (fun X => zz (P (Ph 2 F X)) j) (fun X => W X j+kap X j)). { intros j Hj. eapply EQ_trans; [apply (EQ_le 4); [lia|exact (mil2 j Hj)]|]. apply EQ_sym. apply EQ_0. apply OO_pw. }
 assert (WK: O1 (fun X i => W X i+kap X i)) by (intros j Hj; apply OO_plus; [now apply W1|apply (OO_le 2); [lia|apply kap2]]). assert (Y1: O1 (fun X => zz (P (Ph 2 F X)))) by (intros j Hj; apply (EQ_OO 1 _ (fun X => W X j+kap X j)); [apply (EQ_le 3); [lia|now apply M3]|now apply WK]).
 apply (EQ_ext 4 (fun X => zz (P (Ph 2 F X)) i-pw 2 (G i) (zz (P (Ph 2 F X)))) (fun X => (u i*zz X i+kap X i+pw 3 (fun w => d i w+x2c (h i) (h i) F w) (zz X))-(pw 2 (fun w => uwc u w*G i w) (zz X)+pw 3 (x2c (g1 i) (g2 i) KK) (zz X)))).
 - intro X. rewrite zz_Ph; auto. rewrite (pw_ext' 2 (fun w => -G i w) (fun w => -(1)*G i w)) by (intros; ring). rewrite pw_scal. ring. exact (cGm G cG).
 - intro X. rewrite !pw_moins,!pw_plus. unfold kap,KK. rewrite !pw_plus. ring.
 - apply EQ_moins. now apply mil2. eapply EQ_trans; [apply (EQ_pwk 2 3 4 (G i) _ (fun X i => W X i+kap X i)); auto; lia|]. apply EQ_sym.
   apply (EQ_ext 4 (fun X => pw 2 (fun w => uwc u w*G i w) (zz X)+pw 3 (x2c (g1 i) (g2 i) KK) (zz X)) (fun X => (pw 2 (fun w => uwc u w*G i w) (zz X)+pw 3 (x2c (g1 i) (g2 i) KK) (zz X))+pw 2 (G i) (kap X))); auto. 2: { apply EQ_0. apply P22. intros j _. apply kap2. }
   intro X. rewrite pw2_som. unfold W. rewrite <- pw_rot. do 2 f_equal. rewrite x2_ok. unfold kap,g1,g2. cbn [nth]. rewrite !S4_c. ring. Qed.
End Pas2.
