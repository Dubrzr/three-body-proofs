(* Le sens physique : les solutions du systeme polynomial sont celles du petit astre attire par deux lourdes qui vont et viennent sur une droite. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 Controle ControleOk ControleOk2.
Import ListNotations. Open Scope R_scope.
Lemma liste9 (y:list R) : length y = 9%nat -> exists y0 y1 y2 y3 y4 y5 y6 y7 y8, y = [y0;y1;y2;y3;y4;y5;y6;y7;y8].
Proof. intro H. do 9 (destruct y as [|? y]; [discriminate|]). destruct y; [|discriminate]. do 9 eexists. reflexivity. Qed.
Section Eq.
Variables (I:bool) (w e a x y u v g h:R). Notation Y9 := [w;e;a;x;y;u;v;g;h]. Notation s := (if I then -2 else 2). Notation E1 := ((x-a)*(4*(a*e)*u-s*(w*e^2))+y*(4*(a*e)*v)). Notation E2 := ((x+a)*(4*(a*e)*u+s*(w*e^2))+y*(4*(a*e)*v)).
Lemma ch0 : champ (carte I) outs Y9 0 = 1. Proof. destruct I; cbv [champ carte outs C1 C2 nth run vo lc pow]; field. Qed.
Lemma ch1 : champ (carte I) outs Y9 1 = -2*w*e^2. Proof. destruct I; cbv [champ carte outs C1 C2 nth run vo lc pow]; field. Qed.
Lemma ch2 : champ (carte I) outs Y9 2 = s*w*e^2. Proof. destruct I; cbv [champ carte outs C1 C2 nth run vo lc pow]; field. Qed.
Lemma ch3 : champ (carte I) outs Y9 3 = 4*(a*e)*u. Proof. destruct I; cbv [champ carte outs C1 C2 nth run vo lc pow]; field. Qed.
Lemma ch4 : champ (carte I) outs Y9 4 = 4*(a*e)*v. Proof. destruct I; cbv [champ carte outs C1 C2 nth run vo lc pow]; field. Qed.
Lemma ch5 : champ (carte I) outs Y9 5 = -2*(a*e)*((x-a)*g^3+(x+a)*h^3). Proof. destruct I; cbv [champ carte outs C1 C2 nth run vo lc pow]; field. Qed.
Lemma ch6 : champ (carte I) outs Y9 6 = -2*(a*e)*(y*(g^3+h^3)). Proof. destruct I; cbv [champ carte outs C1 C2 nth run vo lc pow]; field. Qed.
Lemma ch7 : champ (carte I) outs Y9 7 = -g^3*E1. Proof. destruct I; cbv [champ carte outs C1 C2 nth run vo lc pow]; field. Qed.
Lemma ch8 : champ (carte I) outs Y9 8 = -h^3*E2. Proof. destruct I; cbv [champ carte outs C1 C2 nth run vo lc pow]; field. Qed.
End Eq.
(* equation lineaire : le signe et la nullite se conservent *)
Lemma lin (f k:R->R) A B : A<0<B -> (forall t, A<t<B -> is_derive f t (k t*f t)) -> (forall t, A<t<B -> continuous k t) -> forall t, A<t<B -> exists c, 0<c /\ f t = f 0*c.
Proof. intros H0 Hf Hk t Ht. set (F:=fun t => RInt k 0 t).
 assert (DF: forall s, A<s<B -> is_derive F s (k s)). { intros s Hs. apply (is_derive_RInt k F 0 s); [|now apply Hk]. set (d:=Rmin (s-A) (B-s)). assert (d0: 0<d) by (apply Rmin_pos; lra). exists (mkposreal d d0). intros z Hz. unfold ball in Hz. simpl in Hz. unfold AbsRing_ball,abs,minus,Hierarchy.plus,Hierarchy.opp in Hz. simpl in Hz. pose proof (Rmin_l (s-A) (B-s)). pose proof (Rmin_r (s-A) (B-s)). fold d in H,H1. apply Rabs_def2 in Hz.
   apply (@RInt_correct R_CompleteNormedModule). apply (@ex_RInt_continuous R_CompleteNormedModule). intros r Hr. apply Hk. revert Hr. unfold Rmin,Rmax. destruct (Rle_dec 0 z); intros; lra. }
 set (g:=fun s => f s*exp (-F s)). assert (Dg: forall s, A<s<B -> is_derive g s 0). { intros s Hs. unfold g. pose proof (Hf s Hs) as D1. pose proof (DF s Hs) as D2. auto_derive. split; [exists (k s*f s); exact D1|split; [exists (k s); exact D2|auto]]. rewrite (UD _ _ _ D1),(UD _ _ _ D2). ring. }
 assert (G: g t = g 0). { destruct (Req_dec t 0) as [->|N]; auto. destruct (MVT_gen g 0 t (fun _ => 0)) as [c [_ E]]. intros s Hs. apply Dg. revert Hs. unfold Rmin,Rmax. destruct (Rle_dec 0 t); intros; lra. intros s Hs. apply continuity_pt_filterlim. apply (@ex_derive_continuous R_AbsRing R_NormedModule). exists 0. apply Dg. revert Hs. unfold Rmin,Rmax. destruct (Rle_dec 0 t); intros; lra. lra. }
 exists (exp (F t-F 0)). split; [apply exp_pos|]. unfold g in G. replace (f t) with (f t*exp (-F t)*exp (F t)) by (rewrite Rmult_assoc,<- exp_plus,Rplus_opp_l,exp_0; ring). rewrite G. rewrite Rmult_assoc,<- exp_plus. f_equal. f_equal. ring. Qed.
Section Abs.
Variables (I:bool) (A B:R) (w e a x y u v g h:R->R). Hypothesis (H0:A<0<B). Notation s := (if I then -2 else 2).
Definition EE (sg:R) t := (x t+sg*a t)*(4*(a t*e t)*u t+sg*s*(w t*e t^2))+y t*(4*(a t*e t)*v t).
Definition systeme t := is_derive w t 1 /\ is_derive e t (-2*w t*e t^2) /\ is_derive a t (s*w t*e t^2) /\ is_derive x t (4*(a t*e t)*u t) /\ is_derive y t (4*(a t*e t)*v t) /\
 is_derive u t (-2*(a t*e t)*((x t-a t)*g t^3+(x t+a t)*h t^3)) /\ is_derive v t (-2*(a t*e t)*(y t*(g t^3+h t^3))) /\ is_derive g t (-g t^3*EE (-1) t) /\ is_derive h t (-h t^3*EE 1 t).
Hypothesis derivees : forall t, A<t<B -> systeme t.
Ltac der t Ht := destruct (derivees t Ht) as (Dw&De&Da&Dx&Dy&Du&Dv&Dg&Dh).
Ltac ex9 := repeat split; try (eexists; eassumption); auto.
Ltac cont := let r1 := fresh in let Hr1 := fresh in intros r1 Hr1; der r1 Hr1; apply (@ex_derive_continuous R_AbsRing R_NormedModule); auto_derive; ex9.
Ltac val := repeat match goal with H: is_derive _ _ _ |- _ => (try rewrite (UD _ _ _ H)); clear H end.
Variables (w0 X Y0:R). Hypotheses (Fw:w 0 = w0)(Fe:e 0 = ee w0)(Fa:a 0 = aa I w0)(Fx:x 0 = X)(Fy:y 0 = Y0)(Fg:g 0 = rr (X-aa I w0) Y0)(Fh:h 0 = rr (X+aa I w0) Y0). Hypotheses (P1:0<(X-aa I w0)^2+Y0^2)(P2:0<(X+aa I w0)^2+Y0^2).
Lemma inv_w t : A<t<B -> w t = w0+t.
Proof. intro Ht. destruct (lin (fun t => w t-(w0+t)) (fun _ => 0) A B H0) with (t:=t) as [c [_ E]]; auto.
 - intros r Hr. der r Hr. auto_derive. ex9. val. ring.
 - intros r _. apply continuous_const. - rewrite ?Fw,?Fe,?Fa,?Fx,?Fy,?Fg,?Fh in E. lra. Qed.
Lemma inv_e t : A<t<B -> e t = ee (w0+t).
Proof. intro Ht. destruct (lin (fun t => e t*(1+w t^2)-1) (fun t => -2*w t*e t) A B H0) with (t:=t) as [c [_ E]]; auto.
 - intros r Hr. der r Hr. auto_derive. ex9. val. ring.
 - cont. - rewrite ?Fw,?Fe,?Fa,?Fx,?Fy,?Fg,?Fh in E. unfold ee in E at 1. assert (0<1+w0^2) by (pose proof (pow2_ge_0 w0); lra). rewrite Rinv_l in E by lra. rewrite (inv_w t Ht) in E. unfold ee. assert (0<1+(w0+t)^2) by (pose proof (pow2_ge_0 (w0+t)); lra). apply Rmult_eq_reg_r with (1+(w0+t)^2); [|lra]. rewrite Rinv_l by lra. lra. Qed.
Lemma inv_a t : A<t<B -> a t = aa I (w0+t).
Proof. intro Ht. destruct (lin (fun t => a t-(if I then e t else 1-e t)) (fun _ => 0) A B H0) with (t:=t) as [c [_ E]]; auto.
 - intros r Hr. der r Hr. destruct I; auto_derive; ex9; val; ring.
 - intros r _. apply continuous_const. - rewrite ?Fw,?Fe,?Fa,?Fx,?Fy,?Fg,?Fh in E. rewrite (inv_e t Ht) in E. unfold aa in *. destruct I; lra. Qed.
Lemma racine G R2 : 0<G -> G^2*R2 = 1 -> 0<R2 /\ G = /sqrt R2.
Proof. intros HG E. assert (R0: 0<R2). { destruct (Rle_or_lt R2 0) as [N|N]; auto. pose proof (pow2_ge_0 G). nra. } split; auto. pose proof (sqrt_lt_R0 _ R0) as S0. pose proof (sqrt_sqrt _ (Rlt_le _ _ R0)) as S1. apply Rmult_eq_reg_r with (sqrt R2); [|lra]. rewrite Rinv_l by lra. assert ((G*sqrt R2)^2 = 1) by (replace ((G*sqrt R2)^2) with (G^2*(sqrt R2*sqrt R2)) by ring; rewrite S1; auto). assert (0<G*sqrt R2) by (now apply Rmult_lt_0_compat). nra. Qed.
Lemma inv_g t : A<t<B -> 0<(x t-aa I (w0+t))^2+y t^2 /\ g t = rr (x t-aa I (w0+t)) (y t).
Proof. intro Ht. assert (G: 0<g t). { destruct (lin g (fun t => -g t^2*EE (-1) t) A B H0) with (t:=t) as [c [C E]]; auto. intros r Hr. der r Hr. eapply is_derive_ext'; [|exact Dg]. ring. unfold EE. cont. rewrite E,?Fg,?Fh. apply Rmult_lt_0_compat; auto. unfold rr. apply Rinv_0_lt_compat,sqrt_lt_R0. exact P1. }
 destruct (lin (fun t => g t^2*((x t-a t)^2+y t^2)-1) (fun t => -2*g t^2*EE (-1) t) A B H0) with (t:=t) as [c [_ E]]; auto.
 - intros r Hr. der r Hr. unfold EE in *. auto_derive. ex9. val. ring.
 - unfold EE. cont. - rewrite ?Fw,?Fe,?Fa,?Fx,?Fy,?Fg,?Fh in E. unfold rr in E. rewrite pow_inv,pow2_sqrt,Rinv_l in E by lra. rewrite <- (inv_a t Ht). apply racine; auto. lra. Qed.
Lemma inv_h t : A<t<B -> 0<(x t+aa I (w0+t))^2+y t^2 /\ h t = rr (x t+aa I (w0+t)) (y t).
Proof. intro Ht. assert (G: 0<h t). { destruct (lin h (fun t => -h t^2*EE 1 t) A B H0) with (t:=t) as [c [C E]]; auto. intros r Hr. der r Hr. eapply is_derive_ext'; [|exact Dh]. ring. unfold EE. cont. rewrite E,?Fg,?Fh. apply Rmult_lt_0_compat; auto. unfold rr. apply Rinv_0_lt_compat,sqrt_lt_R0. exact P2. }
 destruct (lin (fun t => h t^2*((x t+a t)^2+y t^2)-1) (fun t => -2*h t^2*EE 1 t) A B H0) with (t:=t) as [c [_ E]]; auto.
 - intros r Hr. der r Hr. unfold EE in *. auto_derive. ex9. val. ring.
 - unfold EE. cont. - rewrite ?Fw,?Fe,?Fa,?Fx,?Fy,?Fg,?Fh in E. unfold rr in E. rewrite pow_inv,pow2_sqrt,Rinv_l in E by lra. rewrite <- (inv_a t Ht). apply racine; auto. lra. Qed.
End Abs.
Section Phys.
Variables (I:bool) (f:R->list R) (A B:R). Hypotheses (H0:A<0<B)(L:forall t, length (f t) = 9%nat)(S:sol (carte I) outs f A B).
Notation cp i := (fun t => nth i (f t) 0).
Lemma sys_f t : A<t<B -> systeme I (cp 0%nat) (cp 1%nat) (cp 2%nat) (cp 3%nat) (cp 4%nat) (cp 5%nat) (cp 6%nat) (cp 7%nat) (cp 8%nat) t.
Proof. intro Ht. pose proof (fun i Hi => S t Ht i Hi) as D. rewrite L9 in D. destruct (liste9 (f t) (L t)) as (y0&y1&y2&y3&y4&y5&y6&y7&y8&E). rewrite E in D. unfold systeme,EE. rewrite E. cbn [nth].
 pose proof (D 0%nat ltac:(lia)) as D0. pose proof (D 1%nat ltac:(lia)) as D1. pose proof (D 2%nat ltac:(lia)) as D2. pose proof (D 3%nat ltac:(lia)) as D3. pose proof (D 4%nat ltac:(lia)) as D4. pose proof (D 5%nat ltac:(lia)) as D5. pose proof (D 6%nat ltac:(lia)) as D6. pose proof (D 7%nat ltac:(lia)) as D7. pose proof (D 8%nat ltac:(lia)) as D8.
 rewrite ch0 in D0. rewrite ch1 in D1. rewrite ch2 in D2. rewrite ch3 in D3. rewrite ch4 in D4. rewrite ch5 in D5. rewrite ch6 in D6. rewrite ch7 in D7. rewrite ch8 in D8. split; [exact D0|]. split; [exact D1|]. split; [exact D2|]. split; [exact D3|]. split; [exact D4|]. split; [exact D5|]. split; [exact D6|]. split.
 - eapply is_derive_ext'; [|exact D7]. destruct I; ring. - eapply is_derive_ext'; [|exact D8]. destruct I; ring. Qed.
(* l'etat a neuf nombres est toujours celui que donnent la position et la vitesse *)
Variables (w0 X Y0 U V:R). Hypothesis (F0:f 0 = etatv I w0 X Y0 U V). Hypotheses (P1:0<(X-aa I w0)^2+Y0^2)(P2:0<(X+aa I w0)^2+Y0^2).
Theorem etat_vrai t : A<t<B -> f t = etatv I (w0+t) (nth 3 (f t) 0) (nth 4 (f t) 0) (nth 5 (f t) 0) (nth 6 (f t) 0) /\ 0<(nth 3 (f t) 0-aa I (w0+t))^2+nth 4 (f t) 0^2 /\ 0<(nth 3 (f t) 0+aa I (w0+t))^2+nth 4 (f t) 0^2.
Proof. intro Ht. assert (N: forall i, nth i (f 0) 0 = nth i (etatv I w0 X Y0 U V) 0) by (intro i; now rewrite F0).
 pose proof (inv_w I A B _ _ _ _ _ _ _ _ _ H0 sys_f w0 (N 0%nat) t Ht) as E0. pose proof (inv_e I A B _ _ _ _ _ _ _ _ _ H0 sys_f w0 (N 0%nat) (N 1%nat) t Ht) as E1. pose proof (inv_a I A B _ _ _ _ _ _ _ _ _ H0 sys_f w0 X Y0 (N 0%nat) (N 1%nat) (N 2%nat) (N 7%nat) (N 8%nat) P1 P2 t Ht) as E2.
 destruct (inv_g I A B _ _ _ _ _ _ _ _ _ H0 sys_f w0 X Y0 (N 0%nat) (N 1%nat) (N 2%nat) (N 3%nat) (N 4%nat) (N 7%nat) (N 8%nat) P1 P2 t Ht) as [Q1 E7]. destruct (inv_h I A B _ _ _ _ _ _ _ _ _ H0 sys_f w0 X Y0 (N 0%nat) (N 1%nat) (N 2%nat) (N 3%nat) (N 4%nat) (N 7%nat) (N 8%nat) P1 P2 t Ht) as [Q2 E8].
 split; [|split; assumption]. unfold etatv. cbv beta in *. rewrite <- E7,<- E8,<- E1,<- E2,<- E0. destruct (liste9 (f t) (L t)) as (y0&y1&y2&y3&y4&y5&y6&y7&y8&E). now rewrite E. Qed.
End Phys.
