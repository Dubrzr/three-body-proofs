(* Des coordonnees relatives aux trois corps, et retour. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Local Outils Fuite Fuite2 Fuite3. Require Statement19. Import ListNotations. Open Scope R_scope.
Module St := Statement19.
(* ---- le mouvement retourne dans le temps ---- *)
Definition trv (x:vec) : vec := fun i => match i with 4 => -x 4 | 5 => -x 5 | 6 => -x 6 | 7 => -x 7 | _ => x i end%nat.
Definition sgv (i:nat) (z:R) := match i with 4|5|6|7 => z | _ => -z end%nat.
Lemma F_trv x i : (i<11)%nat -> F (trv x) i = sgv i (F x i).
Proof. intro H. cas i 11%nat; try lia; cbn [F sgv]; unfold Fa_,Fb_,facR,s3,s2,s1,X1,Y1,U1,V1,G3,G2,G1,q3,q2,q1; cbn [trv]; ring. Qed.
Lemma drev (f:R->R) t l : is_derive f (-t) l -> is_derive (fun t => f (-t)) t (-l).
Proof. intro H. evar_last. apply (is_derive_comp f (fun t => -t)). exact H. auto_derive. exact I. reflexivity. match goal with |- scal ?a ?b = ?c => change (a*b = c) end. ring. Qed.
Lemma dtrv (f:R->vec) (g:vec) t : (forall i, (i<11)%nat -> is_derive (fun t => f t i) (-t) (g i)) -> forall i, (i<11)%nat -> is_derive (fun t => trv (f (-t)) i) t (sgv i (g i)).
Proof. intros H i Hi. cas i 11%nat; try lia; cbn [trv sgv]; try (apply (drev (fun t => f t _)); apply H; lia); (eapply dval; [apply (dopp (fun t => f (-t) _)); apply (drev (fun t => f t _)); apply H; lia|ring]). Qed.
Lemma solB_trv f A B : solB f A B -> solB (fun t => trv (f (-t))) (-B) (-A).
Proof. intros H t Ht i Hi. rewrite F_trv by auto. apply (dtrv f (F (f (-t))) t); auto. intros j Hj. apply H; auto. lra. Qed.
Definition repos (x:vec) := x 4%nat = 0 /\ x 5%nat = 0 /\ x 6%nat = 0 /\ x 7%nat = 0.
Lemma trv_repos x : repos x -> eq11 (trv x) x. Proof. intros [a [b [c d]]] i Hi. cas i 11%nat; try lia; cbn [trv]; rewrite ?a,?b,?c,?d; ring. Qed.
(* une solution partie de l'arret, connue pour t >= 0, connue pour tout t *)
Lemma miroir (f:R->vec) T : 0<T -> repos (f 0) -> (forall t, 0<=t<T -> forall i, (i<11)%nat -> is_derive (fun t => f t i) t (F (f t) i)) -> solB (fun t => if Rle_dec t 0 then trv (f (-t)) else f t) (-T) T.
Proof. intros T0 R0_ H t Ht i Hi. assert (E0_: eq11 (trv (f (-0))) (f 0)) by (rewrite Ropp_0; now apply trv_repos).
 assert (D: forall s, 0<=-s<T -> is_derive (fun t => trv (f (-t)) i) s (F (trv (f (-s))) i)). { intros s Hs. rewrite F_trv by auto. apply (dtrv f (F (f (-s))) s); auto. }
 destruct (Rtotal_order t 0) as [L|[L|L]].
 - destruct (Rle_dec t 0) as [_|n]; [|lra]. apply (is_derive_ext_loc (fun t => trv (f (-t)) i)); [|apply D; lra]. exists (mkposreal (-t) ltac:(lra)). intros z Hz. apply Rabs_lt_between' in Hz. simpl in Hz. destruct (Rle_dec z 0); auto. lra.
 - subst t. destruct (Rle_dec 0 0) as [_|n]; [|lra]. apply (is_derive_ext (fun t => if Rle_dec t 0 then trv (f (-t)) i else f t i)). intro z. destruct (Rle_dec z 0); reflexivity. apply (colle (fun t => trv (f (-t)) i) (fun t => f t i) 0). now apply E0_. apply D; lra. rewrite (F_ext _ _ i E0_). apply H; auto. lra.
 - destruct (Rle_dec t 0) as [n|_]; [lra|]. apply (is_derive_ext_loc (fun t => f t i)); [|apply H; auto; lra]. exists (mkposreal t L). intros z Hz. apply Rabs_lt_between' in Hz. simpl in Hz. destruct (Rle_dec z 0); auto. lra. Qed.
(* ---- des coordonnees relatives aux trois corps ---- *)
Definition li (a b:R)(i j:nat)(Q:R->vec)(t:R) := a*Q t i+b*Q t j.
Definition co (i j:nat)(Q:R->vec)(a:St.body) := match a with St.Three => li (5/12) (-1/3) i j Q | St.Four => li (5/12) (2/3) i j Q | St.Five => li (-7/12) (-1/3) i j Q end.
Definition mv (Q:R->vec) : St.motion := St.Motion (co 0 2 Q) (co 1 3 Q) (co 4 6 Q) (co 5 7 Q).
Lemma racg g X Y : bonp g (X*X+Y*Y) -> sqrt (X^2+Y^2) = /g /\ g<>0.
Proof. intro B. destruct (bonp_u _ _ B) as [R0_ E]. split. replace (X^2+Y^2) with (X*X+Y*Y) by ring. rewrite E,Rinv_inv. reflexivity. destruct B. lra. Qed.
Section V.
Variables (Q:R->vec)(t:R). Hypothesis B : bonG (Q t).
Lemma dis : (St.dist (mv Q) St.Three St.Four t = /Q t 9%nat /\ St.dist (mv Q) St.Four St.Three t = /Q t 9%nat /\ Q t 9%nat<>0) /\ (St.dist (mv Q) St.Three St.Five t = /Q t 8%nat /\ St.dist (mv Q) St.Five St.Three t = /Q t 8%nat /\ Q t 8%nat<>0) /\ (St.dist (mv Q) St.Four St.Five t = /Q t 10%nat /\ St.dist (mv Q) St.Five St.Four t = /Q t 10%nat /\ Q t 10%nat<>0).
Proof. destruct B as [b3 [b2 b1]]. unfold r3,r2,r1,X1,Y1 in *. destruct (racg _ _ _ b3) as [e3 n3]. destruct (racg _ _ _ b2) as [e2 n2]. destruct (racg _ _ _ b1) as [e1 n1]. unfold St.dist. cbn [St.x St.y mv co]. unfold li.
 repeat split; auto; first [rewrite <- e3|rewrite <- e2|rewrite <- e1]; f_equal; field. Qed.
Hypothesis D : forall i, (i<11)%nat -> is_derive (fun t => Q t i) t (F (Q t) i).
Lemma dli a b i j : (i<11)%nat -> (j<11)%nat -> is_derive (li a b i j Q) t (a*F (Q t) i+b*F (Q t) j).
Proof. intros H K. unfold li. apply (dadd (fun t => a*Q t i) (fun t => b*Q t j)); apply dsca; auto. Qed.
Theorem newton_mv : St.newton (mv Q) t.
Proof. destruct dis as [[a1 [a2 a3]] [[b1 [b2 b3]] [c1 [c2 c3]]]]. split.
 - intros [| |] [| |] N; try congruence; rewrite ?a1,?a2,?b1,?b2,?c1,?c2; now apply Rinv_neq_0_compat.
 - intros [| |]; (split; [|split; [|split]]); cbn [St.x St.y St.vx St.vy mv co]; (eapply dval; [apply dli; lia|]); unfold St.force,St.pull; rewrite ?a1,?a2,?b1,?b2,?c1,?c2; cbn [St.x St.y St.vx St.vy mv co St.mass F]; unfold Fa_,Fb_,facR,G3,G2,G1,q3,q2,q1,X1,Y1,li; field; auto. Qed.
End V.
