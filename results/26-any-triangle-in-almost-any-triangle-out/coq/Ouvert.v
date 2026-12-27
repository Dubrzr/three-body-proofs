(* La condition Bon est ouverte : si elle est vraie pour un depart, elle l'est pour tous les departs voisins de meme energie. *)
From Coq Require Import Reals Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep Milieu Paire Dense. Import ListNotations. Open Scope R_scope.
Lemma ct_pos g z : ct g z -> 0<g z -> exists r, 0<r /\ forall z', (forall i, (i<4)%nat -> Rabs (z' i-z i)<=r) -> 0<g z'.
Proof. intros C H. destruct (C (g z/2) ltac:(lra)) as [r [r0 Hr]]. exists r. split; auto. intros z' Hz. specialize (Hr z' Hz). apply ab_ in Hr. lra. Qed.
Lemma ct_nn (l:list ((nat->R)->R)) z : (forall g, In g l -> ct g z /\ g z<>0) -> exists r, 0<r /\ forall z', (forall i, (i<4)%nat -> Rabs (z' i-z i)<=r) -> forall g, In g l -> g z'<>0.
Proof. induction l as [|g l IH]; intro H. exists 1. split. lra. intros z' _ g Hg. destruct Hg.
 destruct IH as [r1 [R1 H1]]. intros g' Hg'. apply H. now right. destruct (H g (or_introl eq_refl)) as [C N]. apply Rabs_pos_lt in N. destruct (C (Rabs (g z)/2) ltac:(lra)) as [r2 [R2 H2]]. exists (Rmin r1 r2). split. now apply Rmin_glb_lt. pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2).
 intros z' Hz g' [<-|Hg']. - assert (Q: Rabs (g z'-g z)<=Rabs (g z)/2) by (apply H2; intros i Hi; specialize (Hz i Hi); lra). intro Z. rewrite Z in Q. replace (0-g z) with (-g z) in Q by ring. rewrite Rabs_Ropp in Q. lra.
 - apply H1; auto. intros i Hi. specialize (Hz i Hi). lra. Qed.
Section Ou.
Variables m0 m1 m2 E q1 q2 y1 y2 : R. Hypotheses (M0 : 0<m0) (M1 : 0<m1) (M2 : 0<m2).
Notation MM := (m0+m1+m2). Notation X := (q1^2+q2^2). Hypothesis (HX : 0<X).
Variable c : nat->R. Hypothesis Hc : 0<c 0%nat^2+c 1%nat^2.
Section Fo.
Variable sg : R.
Definition Dz (z:nat->R) := (m1^2*(y1^2+y2^2)+m2^2*X-(m0+m1)^2*(z 0%nat^2+z 1%nat^2))/(2*m1*m2). Definition RA z := X*(y1^2+y2^2)-Dz z^2. Definition Gz z := sg*sqrt (RA z).
Definition Wf z := (Dz z*q1-Gz z*q2)/X. Definition Wg z := (Dz z*q2+Gz z*q1)/X. Definition p1z z := (m1*Wf z-m2*q1)/(m0+m1). Definition p2z z := (m1*Wg z-m2*q2)/(m0+m1).
Definition Kz z := (z 0%nat*p1z z+z 1%nat*p2z z)/(z 0%nat^2+z 1%nat^2). Definition Sz z := (z 0%nat*p2z z-z 1%nat*p1z z)/(z 0%nat^2+z 1%nat^2).
Definition z1z z := Kz z*z 2%nat-Sz z*z 3%nat. Definition z2z z := Sz z*z 2%nat+Kz z*z 3%nat.
Lemma ct_ca a f z : ct f z -> ct (fun z => a*f z) z. Proof. intro F. apply (ct_mult (fun _ => a) f); auto. apply ct_c. Qed.
Lemma ct_ac a f z : ct f z -> ct (fun z => f z*a) z. Proof. intro F. apply (ct_mult f (fun _ => a)); auto. apply ct_c. Qed.
Lemma ct_ou : ct RA c /\ ct Wf c /\ ct Wg c /\ ct p1z c /\ ct p2z c /\ ct z1z c /\ ct z2z c.
Proof. assert (Z: forall i, (i<4)%nat -> ct (fun z => z i) c) by (intros; now apply ct_p). assert (N: ct (fun z => z 0%nat^2+z 1%nat^2) c) by (apply ct_plus; apply (ct_sq (fun z => z _)); apply Z; lia).
 assert (D: ct Dz c) by (unfold Dz,Rdiv; apply ct_ac; apply ct_minus; [apply ct_c|now apply ct_ca]). assert (Ra: ct RA c) by (unfold RA; apply ct_minus; [apply ct_c|now apply ct_sq]). assert (Gg: ct Gz c) by (unfold Gz; apply ct_ca; now apply ct_sqrt).
 assert (F: ct Wf c) by (unfold Wf,Rdiv; apply ct_ac; apply ct_minus; now apply ct_ac). assert (G: ct Wg c) by (unfold Wg,Rdiv; apply ct_ac; apply ct_plus; now apply ct_ac).
 assert (P1: ct p1z c) by (unfold p1z,Rdiv; apply ct_ac; apply ct_minus; [now apply ct_ca|apply ct_c]). assert (P2: ct p2z c) by (unfold p2z,Rdiv; apply ct_ac; apply ct_minus; [now apply ct_ca|apply ct_c]).
 assert (K: ct Kz c). { unfold Kz. apply (ct_div (fun z => z 0%nat*p1z z+z 1%nat*p2z z) (fun z => z 0%nat^2+z 1%nat^2)); auto. lra. apply ct_plus; apply (ct_mult (fun z => z _)); auto; apply Z; lia. }
 assert (S: ct Sz c). { unfold Sz. apply (ct_div (fun z => z 0%nat*p2z z-z 1%nat*p1z z) (fun z => z 0%nat^2+z 1%nat^2)); auto. lra. apply ct_minus; apply (ct_mult (fun z => z _)); auto; apply Z; lia. }
 split; auto. split; auto. split; auto. split; auto. split; auto. split; [unfold z1z; apply ct_minus|unfold z2z; apply ct_plus]; apply ct_mult; auto; apply Z; lia. Qed.
Definition sept := [(fun z => cx (Wf z) (Wg z) q1 q2);(fun z => cx (Wf z) (Wg z) y1 y2);(fun z => cx (MM*q1+m0*Wf z) (MM*q2+m0*Wg z) (MM*q1+m0*y1) (MM*q2+m0*y2));(fun z => cx (MM*q1+m0*Wf z) (MM*q2+m0*Wg z) (MM*q1-m1*y1) (MM*q2-m1*y2));
 (fun z => cx (MM*q1+m0*Wf z) (MM*q2+m0*Wg z) (z1z z) (z2z z));(fun z => cx (Wf z) (Wg z) (MM*p1z z+m2*z1z z) (MM*p2z z+m2*z2z z));(fun z => cx (Wf z) (Wg z) (MM*p1z z-m1*z1z z) (MM*p2z z-m1*z2z z))].
Lemma ct_sept g : In g sept -> ct g c.
Proof. destruct ct_ou as [_ [F [G [P1 [P2 [Z1 Z2]]]]]]. assert (Pl: forall a b f, ct f c -> ct (fun z => a+b*f z) c) by (intros a b f Hf; apply ct_plus; [apply ct_c|now apply ct_ca]). assert (T: forall a b f g, ct f c -> ct g c -> ct (fun z => a*f z+b*g z) c) by (intros a b f g' Hf Hg; apply ct_plus; now apply ct_ca). assert (T': forall a b f g, ct f c -> ct g c -> ct (fun z => a*f z-b*g z) c) by (intros a b f g' Hf Hg; apply ct_minus; now apply ct_ca).
 intro H. unfold sept in H. cbn [In] in H. destruct H as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; unfold cx; apply ct_minus; apply ct_mult; auto; try apply ct_c. Qed.
End Fo.
Theorem ouvert_ : Bon m0 m1 m2 q1 q2 y1 y2 (c 0%nat) (c 1%nat) (c 2%nat) (c 3%nat) -> exists d, 0<d /\ forall b1 b2 e1 e2, Rabs (b1-c 0%nat)<=d -> Rabs (b2-c 1%nat)<=d -> Rabs (e1-c 2%nat)<=d -> Rabs (e2-c 3%nat)<=d -> Bon m0 m1 m2 q1 q2 y1 y2 b1 b2 e1 e2.
Proof. intros [W1 [W2 [k [s [Hk H]]]]]. cbv zeta in H. destruct H as [HW [[Ep1 Ep2] [[C1 [C2 [C3 C4]]] [C5 [C6 C7]]]]].
 set (c0 := cx W1 W2 q1 q2) in *. set (sg := if Rle_dec 0 c0 then -1 else 1). assert (sg2_: sg*sg = 1) by (unfold sg; destruct (Rle_dec 0 c0); ring). assert (Sg: sg*sqrt (c0^2) = -c0). { unfold sg. rewrite <- (Rsqr_pow2 c0),sqrt_Rsqr_abs. destruct (Rle_dec 0 c0); [rewrite Rabs_right|rewrite Rabs_left]; lra. }
 assert (nb: ((m1*W1-m2*q1)/(m0+m1))^2+((m1*W2-m2*q2)/(m0+m1))^2 = c 0%nat^2+c 1%nat^2) by (rewrite Ep1,Ep2; transitivity ((k^2+s^2)*(c 0%nat^2+c 1%nat^2)); [ring|rewrite Hk; ring]).
 assert (dW: W1*q1+W2*q2 = Dz c) by (unfold Dz; rewrite <- nb,<- HW; field; repeat split; lra).
 assert (RAc: RA c = c0^2). { unfold RA. rewrite <- dW,<- HW. unfold c0,cx. ring. } assert (c02: 0<c0^2) by nra.
 assert (Gc: Gz sg c = -c0) by (unfold Gz; now rewrite RAc). assert (F: Wf sg c = W1) by (unfold Wf; rewrite Gc,<- dW; unfold c0,cx; field; lra). assert (G: Wg sg c = W2) by (unfold Wg; rewrite Gc,<- dW; unfold c0,cx; field; lra).
 assert (P1: p1z sg c = (m1*W1-m2*q1)/(m0+m1)) by (unfold p1z; now rewrite F). assert (P2: p2z sg c = (m1*W2-m2*q2)/(m0+m1)) by (unfold p2z; now rewrite G).
 assert (K: Kz sg c = k) by (unfold Kz; rewrite P1,P2,Ep1,Ep2; field; lra). assert (S: Sz sg c = s) by (unfold Sz; rewrite P1,P2,Ep1,Ep2; field; lra).
 assert (Z1: z1z sg c = k*c 2%nat-s*c 3%nat) by (unfold z1z; now rewrite K,S). assert (Z2: z2z sg c = s*c 2%nat+k*c 3%nat) by (unfold z2z; now rewrite K,S).
 destruct (ct_ou sg) as [CR _]. destruct (ct_pos RA c CR) as [r1 [r10 H1]]. now rewrite RAc. destruct (ct_pos (fun z => z 0%nat^2+z 1%nat^2) c) as [r2 [r20 H2]]; auto. { apply ct_plus; apply (ct_sq (fun z => z _)); apply ct_p; lia. }
 destruct (ct_nn (sept sg) c) as [r3 [r30 H3]]. { intros g Hg. split. now apply (ct_sept sg). unfold sept in Hg. cbn [In] in Hg. destruct Hg as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; rewrite ?F,?G,?P1,?P2,?Z1,?Z2; assumption. }
 set (d := Rmin r1 (Rmin r2 r3)). assert (Hd: 0<d /\ d<=r1 /\ d<=r2 /\ d<=r3). { unfold d. pose proof (Rmin_l r1 (Rmin r2 r3)). pose proof (Rmin_r r1 (Rmin r2 r3)). pose proof (Rmin_l r2 r3). pose proof (Rmin_r r2 r3). split. repeat apply Rmin_glb_lt; auto. lra. } destruct Hd as [d0_ [d1 [d2 d3]]]. clearbody d.
 exists d. split; auto. intros b1 b2 e1 e2 B1 B2 B3 B4. set (z := fun i:nat => match i with 0%nat => b1 | 1%nat => b2 | 2%nat => e1 | _ => e2 end). assert (Hz: forall i, (i<4)%nat -> Rabs (z i-c i)<=d) by (intros i Hi; do 4 (destruct i as [|i]; [assumption|]); lia).
 assert (R0: 0<RA z) by (apply H1; intros i Hi; specialize (Hz i Hi); lra). assert (Y0: 0<b1^2+b2^2) by (apply (H2 z); intros i Hi; specialize (Hz i Hi); lra). assert (N := H3 z ltac:(intros i Hi; specialize (Hz i Hi); lra)).
 assert (GG: Gz sg z*Gz sg z = RA z). { unfold Gz. replace (sg*sqrt (RA z)*(sg*sqrt (RA z))) with (sg*sg*(sqrt (RA z)*sqrt (RA z))) by ring. rewrite sg2_,sqrt_sqrt; lra. }
 assert (nW: Wf sg z^2+Wg sg z^2 = y1^2+y2^2). { unfold Wf,Wg. transitivity ((Dz z^2+Gz sg z*Gz sg z)/X). field. lra. rewrite GG. unfold RA. field. lra. } assert (qW: Wf sg z*q1+Wg sg z*q2 = Dz z) by (unfold Wf,Wg; field; lra).
 assert (nP: p1z sg z^2+p2z sg z^2 = b1^2+b2^2). { unfold p1z,p2z. transitivity ((m1^2*(Wf sg z^2+Wg sg z^2)+m2^2*X-2*m1*m2*(Wf sg z*q1+Wg sg z*q2))/(m0+m1)^2). field. lra. rewrite nW,qW. unfold Dz. cbn [z]. field. repeat split; lra. }
 destruct (rot_ b1 b2 (p1z sg z) (p2z sg z) Y0 nP) as [Q1 [Q2 Q3]].
 exists (Wf sg z),(Wg sg z),(Kz sg z),(Sz sg z). cbv zeta. fold (p1z sg z) (p2z sg z). split. exact Q1. split. exact nW. split. split; [exact Q2|exact Q3].
 change (Kz sg z*e1-Sz sg z*e2) with (z1z sg z). change (Sz sg z*e1+Kz sg z*e2) with (z2z sg z). split; [split; [|split; [|split]]|split; [|split]].
 - exact (N _ (or_introl eq_refl)). - exact (N _ (or_intror (or_introl eq_refl))). - exact (N _ (or_intror (or_intror (or_introl eq_refl)))). - exact (N _ (or_intror (or_intror (or_intror (or_introl eq_refl))))).
 - exact (N _ (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))). - exact (N _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))). - exact (N _ (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))))). Qed.
End Ou.
