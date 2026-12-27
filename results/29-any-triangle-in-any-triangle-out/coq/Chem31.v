(* Un chemin de positions sans collision se releve, a partir de n'importe quel relevement de son depart. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Relie31. Open Scope R_scope.
Lemma s_cont (f:R->vec) e t : (forall i, (i<4)%nat -> continuous (fun t => f t i) t) -> continuous (fun t => s1 e (f t)) t /\ continuous (fun t => s2 e (f t)) t.
Proof. intro C. destruct e as [|[|e]]; cbn [s1 s2]; split; try (apply C; lia); [apply (ctn (fun t => f t 0%nat) (fun t => f t 2%nat))|apply (ctn (fun t => f t 1%nat) (fun t => f t 3%nat))]; apply C; lia. Qed.
Theorem chemin_rel (f:R->vec) x a b : a<b -> (forall i, (i<4)%nat -> forall t, continuous (fun t => f t i) t) -> (forall e, (e<3)%nat -> forall t, a<=t<=b -> 0<ns e (f t)) -> relS x -> ext4 x (f a) ->
 exists g:R->vec, (forall t i, (i<4)%nat -> g t i = f t i) /\ (forall t, a<=t<=b -> relS (g t)) /\ (forall t, a<=t<=b -> cw4 g t) /\ (forall t, forall i, (i<10)%nat -> continuous (fun t => g t i) t) /\ exS (g a) x.
Proof. intros Hab C4 Hn [Rx Sx] E4.
 assert (Rac: forall e, (e<3)%nat -> exists p q:R->R, (forall t, continuous p t) /\ (forall t, continuous q t) /\ p a = l1 e x /\ q a = l2 e x /\ forall t, a<=t<=b -> p t^2-q t^2 = s1 e (f t) /\ 2*p t*q t = s2 e (f t)).
 { intros e He. destruct (Rx e He) as [a1 [a2 a3]]. destruct (s_ext e _ _ E4) as [e1 [e2 _]].
   destruct (rac_cont (fun t => s1 e (f t)) (fun t => s2 e (f t)) a b (l1 e x) (l2 e x)) as [p [q [Cp [Cq [P0 [Q0 H]]]]]]; auto.
   - intro t. apply (s_cont f e t). intros; now apply C4.
   - intro t. apply (s_cont f e t). intros; now apply C4.
   - intros t Ht. pose proof (Hn e He t Ht) as N. rewrite <- ns2. now apply Rmult_lt_0_compat.
   - now rewrite a1,e1.
   - now rewrite a2,e2.
   - exists p,q. auto. }
 destruct (Rac 0%nat ltac:(lia)) as [p0 [q0 [Cp0 [Cq0 [P0 [Q0 H0]]]]]]. destruct (Rac 1%nat ltac:(lia)) as [p1 [q1 [Cp1 [Cq1 [P1 [Q1 H1]]]]]]. destruct (Rac 2%nat ltac:(lia)) as [p2 [q2 [Cp2 [Cq2 [P2 [Q2 H2]]]]]]. clear Rac.
 set (F := fun t:R => (fun i => match i with 4%nat => p0 t | 5%nat => q0 t | 6%nat => p1 t | 7%nat => q1 t | 8%nat => p2 t | 9%nat => q2 t | _ => f t i end):vec).
 assert (F4: forall t, ext4 (F t) (f t)) by (intros t i Hi; do 4 (destruct i as [|i]; [reflexivity|]); lia).
 assert (Rf: forall t, a<=t<=b -> rel (F t)).
 { intros t Ht e He. destruct (s_ext e _ _ (F4 t)) as [-> [-> ->]]. assert (E: l1 e (F t)^2-l2 e (F t)^2 = s1 e (f t) /\ 2*l1 e (F t)*l2 e (F t) = s2 e (f t)). { destruct e as [|[|[|e]]]; [apply H0|apply H1|apply H2|lia]; auto. } destruct E as [E1 E2]. auto. }
 assert (Cf: forall i, (i<10)%nat -> forall t, continuous (fun t => F t i) t).
 { intros i Hi t. do 4 (destruct i as [|i]; [apply (C4 _); lia|]). destruct i as [|i]; [apply Cp0|]. destruct i as [|i]; [apply Cq0|]. destruct i as [|i]; [apply Cp1|]. destruct i as [|i]; [apply Cq1|]. destruct i as [|i]; [apply Cp2|]. destruct i as [|i]; [apply Cq2|]. lia. }
 assert (E0: ext10 x (F a)). { intros i Hi. do 4 (destruct i as [|i]; [apply E4; lia|]). do 6 (destruct i as [|i]; [now symmetry|]). lia. }
 destruct (relev F a b x Hab Rf (fun i Hi t _ => Cf i Hi t) Sx E0) as [p [q [r [s [G0 [G1 G2]]]]]]. set (g := fun t => pw (F t) (p t) (q t) (r t) (s t)) in *. change (exS (g a) x) in G0. change (forall t, a<=t<=b -> relS (g t)) in G1.
 assert (Eg: forall t, ext10 (g t) (F t)) by (intro t; apply pw_10).
 exists g. split; [|split; [exact G1|split; [exact G2|split; [|exact G0]]]].
 - intros t i Hi. rewrite (Eg t i) by lia. now apply F4.
 - intros t i Hi. apply (continuous_ext (fun t => F t i)). intro u. symmetry. now apply Eg. now apply Cf. Qed.
