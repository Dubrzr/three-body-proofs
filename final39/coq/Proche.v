(* Pres d'un tore presque invariant, muni de reperes et d'une torsion : un mouvement qui part de l'arret et retrouve l'arret apres N tours.
   Toutes les etapes sont cherchees en meme temps, par le theoreme de Poincare-Miranda en dimension 2+4N. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List FunctionalExtensionality. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Subst Four Div Div2 Ordre Etat. Require Miranda. Open Scope R_scope.
Notation cube := Miranda.cube.
Definition b2 (x:R*R) (r:R) := Rabs (fst x)<=r /\ Rabs (snd x)<=r.
Definition pls (x y:R*R) : R*R := (fst x+fst y,snd x+snd y).
Definition lip1 (g:R*R->R) := exists M, 0<=M /\ (forall x, Rabs (g x)<=M) /\ forall x y, Rabs (g x-g y)<=M*(Rabs (fst x-fst y)+Rabs (snd x-snd y)).
Lemma ab_mul a b x y : Rabs a<=x -> Rabs b<=y -> Rabs (a*b)<=x*y. Proof. intros. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. Qed.
Lemma ab_pl a b x y : Rabs a<=x -> Rabs b<=y -> Rabs (a+b)<=x+y. Proof. intros. eapply Rle_trans. apply Rabs_triang. lra. Qed.
Lemma ab_mi a b x y : Rabs a<=x -> Rabs b<=y -> Rabs (a-b)<=x+y. Proof. intros. unfold Rminus. apply ab_pl; auto. now rewrite Rabs_Ropp. Qed.
(* fonctions bornees et lipschitziennes sur le cube *)
Section O.
Variable n:nat. Hypothesis n0 : (0<n)%nat.
Definition okf (g:(nat->R)->R) := exists M, 0<=M /\ (forall z, cube n z -> Rabs (g z)<=M) /\ forall z y d, cube n z -> cube n y -> (forall i, (i<n)%nat -> Rabs (z i-y i)<=d) -> Rabs (g z-g y)<=M*d.
Lemma dpos (z y:nat->R) d : (forall i, (i<n)%nat -> Rabs (z i-y i)<=d) -> 0<=d. Proof. intro H. eapply Rle_trans; [|apply (H 0%nat n0)]. apply Rabs_pos. Qed.
Lemma ok_ext f g : (forall z, f z = g z) -> okf f -> okf g. Proof. intros E [M [m0 [H K]]]. exists M. split; auto. split. intros z Hz. rewrite <- E. auto. intros. rewrite <- !E. auto. Qed.
Lemma ok_c c : okf (fun _ => c). Proof. exists (Rabs c). split. apply Rabs_pos. split. intros; lra. intros z y d _ _ H. apply dpos in H. rewrite Rminus_eq_0,Rabs_R0. apply Rmult_le_pos; auto using Rabs_pos. Qed.
Lemma ok_x i : (i<n)%nat -> okf (fun z => z i). Proof. intro Hi. exists 1. split. lra. split. intros z Hz. specialize (Hz i Hi). rewrite Rabs_right; lra. intros z y d _ _ H. rewrite Rmult_1_l. auto. Qed.
Lemma ok_p f g : okf f -> okf g -> okf (fun z => f z+g z).
Proof. intros [M [m0 [H K]]] [M' [m0' [H' K']]]. exists (M+M'). split. lra. split. intros. apply ab_pl; auto. intros z y d Hz Hy Hd. replace (f z+g z-(f y+g y)) with ((f z-f y)+(g z-g y)) by ring. rewrite Rmult_plus_distr_r. apply ab_pl; auto. Qed.
Lemma ok_m f g : okf f -> okf g -> okf (fun z => f z*g z).
Proof. intros [M [m0 [H K]]] [M' [m0' [H' K']]]. exists (M*M'+M*M'+M*M'). assert (0<=M*M') by now apply Rmult_le_pos. split. lra. split. intros z Hz. apply Rle_trans with (M*M'); [|lra]. apply ab_mul; auto.
 intros z y d Hz Hy Hd. pose proof (dpos _ _ _ Hd). replace (f z*g z-f y*g y) with (f z*(g z-g y)+(f z-f y)*g y) by ring. apply Rle_trans with (M*(M'*d)+M*d*M'). apply ab_pl; apply ab_mul; auto. assert (0<=M*M'*d) by now apply Rmult_le_pos. lra. Qed.
Lemma ok_s f c : okf f -> okf (fun z => c*f z). Proof. intro H. apply (ok_m (fun _ => c)); auto. apply ok_c. Qed.
Lemma ok_n f g : okf f -> okf g -> okf (fun z => f z-g z). Proof. intros H K. apply (ok_ext (fun z => f z+(-1)*g z)). intro; ring. apply ok_p; auto. now apply ok_s. Qed.
Lemma ok_l g (x:(nat->R)->R*R) : lip1 g -> okf (fun z => fst (x z)) -> okf (fun z => snd (x z)) -> okf (fun z => g (x z)).
Proof. intros [M [m0 [B L]]] [Nge1 [n1 [_ K1]]] [N2 [n2 [_ K2]]]. exists (M*(Nge1+N2)+M). assert (0<=M*(Nge1+N2)) by (apply Rmult_le_pos; lra). split. lra. split. intros z Hz. eapply Rle_trans. apply B. lra.
 intros z y d Hz Hy Hd. pose proof (dpos _ _ _ Hd). eapply Rle_trans. apply L. specialize (K1 z y d Hz Hy Hd). specialize (K2 z y d Hz Hy Hd). cbv beta in K1,K2. apply Rle_trans with (M*((Nge1+N2)*d)). apply Rmult_le_compat_l; auto. lra. assert (0<=M*d) by now apply Rmult_le_pos. rewrite Rmult_plus_distr_r. lra. Qed.
End O.
Section P.
Variables (Pf:vec->nat->R)(k0 k1:nat->R*R->R)(u1 n0 n1:nat->nat->R*R->R)(q:nat->nat->R*R->R)(t ti:nat->nat->R)(w:R*R)(C er ka0 A:R).
Definition psi (x J:R*R) : vec := fun i => if (i<?4)%nat then k0 i x+(n0 i 0%nat x*fst J+n0 i 1%nat x*snd J) else 0.
Definition tj (c:nat) (J:R*R) := t c 0%nat*fst J+t c 1%nat*snd J.
Definition lin (j:nat) (x D J:R*R) := k1 j x+(u1 j 0%nat x*fst D+u1 j 1%nat x*snd D)+(n1 j 0%nat x*fst J+n1 j 1%nat x*snd J).
Hypotheses (C1:1<=C)(e0:0<=er)(kp:0<ka0).
Hypothesis E1 : forall x D J ka j, (j<4)%nat -> 0<=ka<=ka0 -> b2 D ka -> b2 J ka -> Rabs (Pf (psi (pls x D) J) j-lin j x (pls D (tj 0 J,tj 1 J)) J)<=C*(ka*ka)+er.
Hypothesis P0 : forall i x, (i<4)%nat -> k0 i (neg x) = sig i*k0 i x.
Hypothesis P0n : forall i c x, (i<4)%nat -> (c<2)%nat -> n0 i c (neg x) = sig i*n0 i c x.
Hypothesis P1 : forall i x, (i<4)%nat -> k1 i (ref w x) = sig i*k1 i x.
Hypothesis P1n : forall i c x, (i<4)%nat -> (c<2)%nat -> n1 i c (ref w x) = sig i*n1 i c x.
Hypothesis P1u : forall i c x, (i<4)%nat -> (c<2)%nat -> u1 i c (ref w x) = -sig i*u1 i c x.
Hypothesis Bq : forall h i x, (h<4)%nat -> (i<4)%nat -> Rabs (q h i x)<=C.
Hypothesis Bt : forall c c', (c<2)%nat -> (c'<2)%nat -> Rabs (t c c')<=C /\ Rabs (ti c c')<=C.
Hypothesis EQ : forall i j x, (i<4)%nat -> (j<4)%nat -> Rabs (dl i j-(u1 i 0%nat x*q 0%nat j x+u1 i 1%nat x*q 1%nat j x+(n1 i 0%nat x*q 2%nat j x+n1 i 1%nat x*q 3%nat j x)))<=er.
Hypothesis ET : forall c c', (c<2)%nat -> (c'<2)%nat -> Rabs (dl c c'-(t c 0%nat*ti 0%nat c'+t c 1%nat*ti 1%nat c'))<=er.
Hypotheses (L0:forall i, (i<4)%nat -> lip1 (k0 i))(L0n:forall i c, (i<4)%nat -> (c<2)%nat -> lip1 (n0 i c))(Lq:forall h i, (h<4)%nat -> (i<4)%nat -> lip1 (q h i)).
Hypothesis BA : forall x J i, b2 J ka0 -> Rabs (psi x J i)<=A.
Hypothesis LP : forall j, (j<4)%nat -> exists M, 0<=M /\ forall X Y d, (forall i, Rabs (X i)<=A) -> (forall i, Rabs (Y i)<=A) -> (forall i, Rabs (X i-Y i)<=d) -> Rabs (Pf X j-Pf Y j)<=M*d.
Section N.
Variables (N:nat)(p2:R*R)(et:R). Hypothesis HN : (1<=N)%nat.
Notation n := (2+4*N)%nat.
Definition U := et/INR N. Definition ka := 20*(C*C)*U. Definition V := 6*C*(ka*ka).
Hypotheses (Het:0<et)(Het2:153600*(C*C*C*C*C*C*C)*et<=1)(Hka:ka<=ka0)(He1:er<=1/16)(He2:er<=C*(ka*ka))(Hp:b2 (INR N*fst w-fst p2,INR N*snd w-snd p2) et).
Definition uu (z:nat->R) c := U*(2*z c-1). Definition vv (z:nat->R) (j i:nat) := V*(2*z (2+(4*j+i))%nat-1).
Definition Jdep z : R*R := (ti 0%nat 0%nat*uu z 0%nat+ti 0%nat 1%nat*uu z 1%nat,ti 1%nat 0%nat*uu z 0%nat+ti 1%nat 1%nat*uu z 1%nat).
Definition Wf (v:nat->R) (h:nat) (x:R*R) := q h 0%nat x*v 0%nat+q h 1%nat x*v 1%nat+(q h 2%nat x*v 2%nat+q h 3%nat x*v 3%nat).
Definition nJ (v:nat->R) (s:(R*R)*(R*R)) : R*R := pls (snd s) (Wf v 2 (ref w (fst s)),Wf v 3 (ref w (fst s))).
Definition nD (v:nat->R) (s:(R*R)*(R*R)) : R*R := (Wf v 0 (ref w (fst s))-tj 0 (pls (snd s) (nJ v s)),Wf v 1 (ref w (fst s))-tj 1 (pls (snd s) (nJ v s))).
Definition nx (v:nat->R) (s:(R*R)*(R*R)) : (R*R)*(R*R) := (neg (pls (ref w (fst s)) (nD v s)),nJ v s).
Fixpoint st (z:nat->R) (j:nat) : (R*R)*(R*R) := match j with O => ((0,0),Jdep z) | S j => nx (vv z j) (st z j) end.
Lemma Nge1 : 1<=INR N. Proof. apply (le_INR 1). exact HN. Qed.
Lemma Upos : 0<U /\ INR N*U = et /\ U<=et. Proof. pose proof Nge1. unfold U. split. apply Rdiv_lt_0_compat; lra. split. field. lra. apply Rmult_le_reg_r with (INR N). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. rewrite Rmult_1_r. rewrite <- (Rmult_1_r et) at 1. apply Rmult_le_compat_l; lra. Qed.
Lemma Cge2 : 1<=C*C /\ 1<=C*C*C*C*C /\ C*C*C*C*C<=C*C*C*C*C*C /\ C*C*C*C*C*C<=C*C*C*C*C*C*C.
Proof. assert (a2: 1<=C*C) by nra. assert (a3: 1<=C*C*C) by nra. assert (a4: 1<=C*C*C*C) by nra. assert (a5: 1<=C*C*C*C*C) by nra. assert (a6: 1<=C*C*C*C*C*C) by nra. repeat split; auto; nra. Qed.
Lemma Vpos : V = 2400*(C*C*C*C*C)*(U*U) /\ 0<V. Proof. pose proof Upos as [u0 _]. pose proof Cge2 as [_ [c5 _]]. assert (E: V = 2400*(C*C*C*C*C)*(U*U)) by (unfold V,ka; ring). split; auto. rewrite E. apply Rmult_lt_0_compat. lra. now apply Rmult_lt_0_compat. Qed.
(* V N^2 = 2400 C^5 et^2 *)
Lemma VNsq : V*INR N*INR N = 2400*(C*C*C*C*C)*(et*et) /\ V*INR N<=V*INR N*INR N /\ V<=V*INR N.
Proof. pose proof Vpos as [E v0]. pose proof Upos as [u0 [uN _]]. pose proof Nge1. split. rewrite E. rewrite <- uN. ring. assert (V*1<=V*INR N) by (apply Rmult_le_compat_l; lra). split; [|lra]. rewrite <- (Rmult_1_r (V*INR N)) at 1. apply Rmult_le_compat_l; lra. Qed.
Lemma sm1 : 16*(C*C)*(V*INR N*INR N)<=et/4 /\ 4*C*(V*INR N*INR N)<=et/16.
Proof. pose proof VNsq as [E _]. pose proof Cge2 as [_ [c5 [c6 c7]]]. rewrite E. set (c := C*C*C*C*C*C*C) in *. split.
 - replace (16*(C*C)*(2400*(C*C*C*C*C)*(et*et))) with (153600*c*et*et/4) by (unfold c; field). assert (153600*c*et*et<=1*et) by (apply Rmult_le_compat_r; lra). lra.
 - replace (4*C*(2400*(C*C*C*C*C)*(et*et))) with (9600*(C*C*C*C*C*C)*et*et) by ring. apply Rle_trans with (9600*c*et*et). apply Rmult_le_compat_r. lra. apply Rmult_le_compat_r. lra. lra. assert (153600*c*et*et<=1*et) by (apply Rmult_le_compat_r; lra). lra. Qed.
Lemma sm2 : 4*C*(V*INR N)<=2*(C*U).
Proof. pose proof Vpos as [E v0]. pose proof Upos as [u0 [uN _]]. pose proof Cge2 as [_ [c5 [c6 c7]]]. replace (V*INR N) with (2400*(C*C*C*C*C)*et*U) by (rewrite E,<- uN; ring). assert (2400*(C*C*C*C*C)*et<=1/2). { apply Rle_trans with (2400*(C*C*C*C*C*C*C)*et). apply Rmult_le_compat_r; lra. lra. } assert (2400*(C*C*C*C*C)*et*U<=1/2*U) by (apply Rmult_le_compat_r; lra). nra. Qed.
Lemma ka1 : 4*(C*U)<=ka /\ 4*C*V+16*(C*C)*U<=ka /\ 0<ka.
Proof. pose proof Upos as [u0 _]. pose proof Vpos as [_ v0]. pose proof sm2 as s2. pose proof VNsq as [_ [_ v1]]. pose proof Cge2 as [c2 _]. unfold ka. assert (a: C*U<=C*C*U) by (apply Rmult_le_compat_r; nra). assert (0<C*C*U) by (apply Rmult_lt_0_compat; lra). assert (4*C*V<=4*C*(V*INR N)) by (apply Rmult_le_compat_l; lra). repeat split; lra. Qed.
Section Z.
Variable z:nat->R. Hypothesis Hz : cube n z.
Lemma z1 i : (i<n)%nat -> Rabs (2*z i-1)<=1. Proof. intro Hi. specialize (Hz i Hi). apply Rabs_le. lra. Qed.
Lemma uu_b c : (c<2)%nat -> Rabs (uu z c)<=U. Proof. intro Hc. unfold uu. pose proof Upos as [u0 _]. rewrite Rabs_mult,(Rabs_right U) by lra. rewrite <- (Rmult_1_r U) at 2. apply Rmult_le_compat_l. lra. apply z1. lia. Qed.
Lemma vv_b j i : (j<N)%nat -> (i<4)%nat -> Rabs (vv z j i)<=V. Proof. intros Hj Hi. unfold vv. pose proof Vpos as [_ u0]. rewrite Rabs_mult,(Rabs_right V) by lra. rewrite <- (Rmult_1_r V) at 2. apply Rmult_le_compat_l. lra. apply z1. lia. Qed.
Lemma J0_b : b2 (Jdep z) (2*(C*U)).
Proof. pose proof (uu_b 0 ltac:(lia)) as a0. pose proof (uu_b 1 ltac:(lia)) as a1. replace (2*(C*U)) with (C*U+C*U) by ring. split; unfold Jdep; cbn [fst snd]; apply ab_pl; apply ab_mul; auto; apply Bt; lia. Qed.
Lemma tJ0 c : (c<2)%nat -> Rabs (tj c (Jdep z)-uu z c)<=2*(er*U).
Proof. intro Hc. pose proof (uu_b 0 ltac:(lia)) as a0. pose proof (uu_b 1 ltac:(lia)) as a1. replace (tj c (Jdep z)-uu z c) with (-((dl c 0-(t c 0%nat*ti 0%nat 0%nat+t c 1%nat*ti 1%nat 0%nat))*uu z 0%nat+(dl c 1-(t c 0%nat*ti 0%nat 1%nat+t c 1%nat*ti 1%nat 1%nat))*uu z 1%nat)).
 rewrite Rabs_Ropp. replace (2*(er*U)) with (er*U+er*U) by ring. apply ab_pl; apply ab_mul; auto; apply ET; lia. unfold tj,Jdep. cbn [fst snd]. destruct c as [|[|c]]; try lia; unfold dl; cbn [Nat.eqb]; ring. Qed.
Lemma Wf_b v h x : (h<4)%nat -> (forall i, (i<4)%nat -> Rabs (v i)<=V) -> Rabs (Wf v h x)<=4*C*V.
Proof. intros Hh Hv. replace (4*C*V) with (C*V+C*V+(C*V+C*V)) by ring. unfold Wf. apply ab_pl; apply ab_pl; apply ab_mul; try apply Bq; auto; apply Hv; lia. Qed.
Lemma tj_b c J r : (c<2)%nat -> b2 J r -> Rabs (tj c J)<=2*(C*r).
Proof. intros Hc [a b]. replace (2*(C*r)) with (C*r+C*r) by ring. unfold tj. apply ab_pl; apply ab_mul; auto; apply Bt; lia. Qed.
Definition th j := fst (st z j). Definition JJ j := snd (st z j).
Lemma Jd j : (j<=N)%nat -> b2 (fst (JJ j)-fst (Jdep z),snd (JJ j)-snd (Jdep z)) (4*C*V*INR j).
Proof. induction j as [|j IH]; intro Hj. unfold JJ. cbn [st snd fst INR]. split; cbn [fst snd]; rewrite Rminus_eq_0,Rabs_R0; lra.
 destruct (IH ltac:(lia)) as [a b]. unfold JJ in *. cbn [st]. unfold nx,nJ,pls. cbn [fst snd] in *. rewrite S_INR,Rmult_plus_distr_l,Rmult_1_r. split; cbn [fst snd].
 - replace (fst (snd (st z j))+Wf (vv z j) 2 (ref w (fst (st z j)))-fst (Jdep z)) with ((fst (snd (st z j))-fst (Jdep z))+Wf (vv z j) 2 (ref w (fst (st z j)))) by ring. apply ab_pl; auto. apply Wf_b. lia. intros. apply vv_b; lia.
 - replace (snd (snd (st z j))+Wf (vv z j) 3 (ref w (fst (st z j)))-snd (Jdep z)) with ((snd (snd (st z j))-snd (Jdep z))+Wf (vv z j) 3 (ref w (fst (st z j)))) by ring. apply ab_pl; auto. apply Wf_b. lia. intros. apply vv_b; lia. Qed.
Lemma cvj j : (j<=N)%nat -> 4*C*V*INR j<=4*C*(V*INR N). Proof. intro Hj. apply le_INR in Hj. pose proof Vpos as [_ v0]. rewrite Rmult_assoc. apply Rmult_le_compat_l. lra. apply Rmult_le_compat_l; lra. Qed.
Lemma J_b j : (j<=N)%nat -> b2 (JJ j) (4*(C*U)).
Proof. intro Hj. destruct (Jd j Hj) as [a b]. destruct J0_b as [a' b']. pose proof (cvj j Hj). pose proof sm2. cbn [fst snd] in a,b. split.
 replace (fst (JJ j)) with ((fst (JJ j)-fst (Jdep z))+fst (Jdep z)) by ring. eapply Rle_trans. apply (ab_pl _ _ _ _ a a'). lra. replace (snd (JJ j)) with ((snd (JJ j)-snd (Jdep z))+snd (Jdep z)) by ring. eapply Rle_trans. apply (ab_pl _ _ _ _ b b'). lra. Qed.
Definition DD_ j := nD (vv z j) (st z j).
Lemma JS j : JJ (S j) = nJ (vv z j) (st z j). Proof. reflexivity. Qed.
Lemma thS j : neg (th (S j)) = pls (ref w (th j)) (DD_ j). Proof. unfold th,DD_. cbn [st]. unfold nx. cbn [fst]. unfold neg. cbn [fst snd]. rewrite !Ropp_involutive. unfold pls. reflexivity. Qed.
Lemma b2_pl x y r s : b2 x r -> b2 y s -> b2 (pls x y) (r+s). Proof. intros [a b] [a' b']. split; unfold pls; cbn [fst snd]; now apply ab_pl. Qed.
Lemma D_b j : (j<N)%nat -> b2 (DD_ j) ka.
Proof. intro Hj. pose proof ka1 as [_ [k1' _]]. pose proof (J_b j ltac:(lia)) as a. pose proof (J_b (S j) ltac:(lia)) as b. rewrite JS in b. pose proof (b2_pl _ _ _ _ a b) as c. assert (E: 2*(C*(4*(C*U)+4*(C*U))) = 16*(C*C)*U) by ring.
 assert (G: forall h m, (h<4)%nat -> (m<2)%nat -> Rabs (Wf (vv z j) h (ref w (th j))-tj m (pls (JJ j) (nJ (vv z j) (st z j))))<=ka). { intros h m Hh Hm. eapply Rle_trans. apply ab_mi. apply Wf_b; [exact Hh|]. intros; apply vv_b; lia. apply (tj_b m _ _ Hm c). lra. }
 split; unfold DD_,nD; cbn [fst snd]; apply G; lia. Qed.
Definition e1 := 4*(er*U)+16*(C*C)*(V*INR N)+4*C*V.
Definition pc (c:nat) (x:R*R) := match c with O => fst x | _ => snd x end.
Lemma tp c x y : tj c (pls x y) = tj c x+tj c y. Proof. unfold tj,pls. cbn [fst snd]. ring. Qed.
Lemma tjd j c : (c<2)%nat -> (j<=N)%nat -> Rabs (tj c (JJ j)-tj c (Jdep z))<=8*(C*C)*(V*INR N).
Proof. intros Hc Hj. replace (tj c (JJ j)-tj c (Jdep z)) with (tj c (fst (JJ j)-fst (Jdep z),snd (JJ j)-snd (Jdep z))) by (unfold tj; cbn [fst snd]; ring). eapply Rle_trans. apply (tj_b _ _ _ Hc (Jd j Hj)). pose proof (cvj j Hj). replace (8*(C*C)*(V*INR N)) with (2*(C*(4*C*(V*INR N)))) by ring. apply Rmult_le_compat_l. lra. apply Rmult_le_compat_l; lra. Qed.
Lemma th_1 j c : (c<2)%nat -> (j<N)%nat -> Rabs (pc c (th (S j))-pc c (th j)-(pc c w+2*uu z c))<=e1.
Proof. intros Hc Hj. assert (E: pc c (th (S j))-pc c (th j)-(pc c w+2*uu z c) = ((tj c (Jdep z)-uu z c)+(tj c (Jdep z)-uu z c))+((tj c (JJ j)-tj c (Jdep z))+(tj c (JJ (S j))-tj c (Jdep z)))-Wf (vv z j) c (ref w (th j))).
 { rewrite JS. unfold th,JJ. cbn [st]. unfold nx,nD. rewrite !tp. destruct c as [|[|c]]; try lia; cbn [pc fst snd]; unfold neg,pls,ref; cbn [fst snd]; ring. }
 rewrite E. unfold e1. replace (4*(er*U)+16*(C*C)*(V*INR N)+4*C*V) with ((2*(er*U)+2*(er*U))+(8*(C*C)*(V*INR N)+8*(C*C)*(V*INR N))+4*C*V) by ring. apply ab_mi. apply ab_pl. apply ab_pl; now apply tJ0. apply ab_pl; apply tjd; auto; lia. apply Wf_b. lia. intros. apply vv_b; lia. Qed.
Lemma th_n c j : (c<2)%nat -> (j<=N)%nat -> Rabs (pc c (th j)-INR j*(pc c w+2*uu z c))<=INR j*e1.
Proof. intro Hc. induction j as [|j IH]; intro Hj. unfold th. cbn [st fst INR]. destruct c as [|[|c]]; try lia; cbn [pc fst snd]; rewrite !Rmult_0_l,Rminus_0_r,Rabs_R0; lra.
 rewrite S_INR. replace (pc c (th (S j))-(INR j+1)*(pc c w+2*uu z c)) with ((pc c (th j)-INR j*(pc c w+2*uu z c))+(pc c (th (S j))-pc c (th j)-(pc c w+2*uu z c))) by ring. rewrite Rmult_plus_distr_r,Rmult_1_l. apply ab_pl. apply IH; lia. apply th_1; auto. Qed.
Lemma Ne1 : INR N*e1<et. Proof. pose proof Upos as [u0 [uN _]]. pose proof sm1 as [s1 s2]. pose proof VNsq as [_ [v1 _]]. unfold e1. replace (INR N*(4*(er*U)+16*(C*C)*(V*INR N)+4*C*V)) with (4*er*(INR N*U)+16*(C*C)*(V*INR N*INR N)+4*C*(V*INR N)) by ring. rewrite uN. assert (4*C*(V*INR N)<=4*C*(V*INR N*INR N)) by (apply Rmult_le_compat_l; lra). assert (4*er*et<=4*(1/16)*et) by (apply Rmult_le_compat_r; lra). lra. Qed.
(* les equations *)
Definition Ec (c:nat) := pc c (th N)-pc c p2.
Definition Ev (j i:nat) := Pf (psi (neg (th (S j))) (JJ (S j))) i-sig i*Pf (psi (th j) (JJ j)) i.
Lemma Ec_s c : (c<2)%nat -> Rabs (Ec c-2*(et*(2*z c-1)))<2*et.
Proof. intro Hc. pose proof (th_n c N Hc (le_n _)) as H. pose proof Ne1 as K. pose proof Upos as [_ [uN _]]. replace (Ec c-2*(et*(2*z c-1))) with ((pc c (th N)-INR N*(pc c w+2*uu z c))+(INR N*pc c w-pc c p2)). 2:{ unfold Ec,uu. rewrite <- uN. ring. } assert (Rabs (INR N*pc c w-pc c p2)<=et) by (destruct Hp; destruct c as [|[|c]]; try lia; cbn [pc]; auto). eapply Rle_lt_trans. apply Rabs_triang. lra. Qed.
Lemma sgb i : Rabs (sig i) = 1. Proof. unfold sig. destruct (i<?2)%nat; unfold Rabs; destruct (Rcase_abs _); lra. Qed.
Lemma Ev_s j i : (j<N)%nat -> (i<4)%nat -> Rabs (Ev j i-vv z j i)<V.
Proof. intros Hj Hi. pose proof ka1 as [k1' [_ k2']]. pose proof Vpos as [_ v0]. assert (Ja: forall m, (m<=N)%nat -> b2 (JJ m) ka) by (intros m Hm; destruct (J_b m Hm); split; lra).
 pose proof (E1 (ref w (th j)) (DD_ j) (JJ (S j)) ka i Hi ltac:(lra) (D_b j Hj) (Ja (S j) ltac:(lia))) as a. assert (Z0: b2 (0,0) ka) by (split; cbn [fst snd]; rewrite Rabs_R0; lra). pose proof (E1 (th j) (0,0) (JJ j) ka i Hi ltac:(lra) Z0 (Ja j ltac:(lia))) as b. rewrite <- thS in a. replace (pls (th j) (0,0)) with (th j) in b by (unfold pls; cbn [fst snd]; rewrite !Rplus_0_r; now destruct (th j)).
 set (x := ref w (th j)) in *. set (W := fun h => Wf (vv z j) h x). set (B := C*(ka*ka)+er) in *.
 assert (R1_: lin i x (pls (DD_ j) (tj 0 (JJ (S j)),tj 1 (JJ (S j)))) (JJ (S j))-sig i*lin i (th j) (pls (0,0) (tj 0 (JJ j),tj 1 (JJ j))) (JJ j) = (u1 i 0%nat x*W 0%nat+u1 i 1%nat x*W 1%nat)+(n1 i 0%nat x*W 2%nat+n1 i 1%nat x*W 3%nat)).
 { assert (ik: k1 i x = sig i*k1 i (th j)) by now apply P1. assert (in_: forall c, (c<2)%nat -> n1 i c x = sig i*n1 i c (th j)) by (intros; now apply P1n). assert (iu: forall c, (c<2)%nat -> u1 i c x = -sig i*u1 i c (th j)) by (intros; now apply P1u).
   assert (is: sig i*sig i = 1) by apply sig2. unfold lin. rewrite JS. unfold DD_,nD. rewrite !tp. fold (JJ j) (th j) x. rewrite <- (JS j). unfold pls. cbn [fst snd]. replace (JJ (S j)) with (pls (JJ j) (W 2%nat,W 3%nat)) at 5 6 by reflexivity. unfold pls. cbn [fst snd]. rewrite ik,!in_,!iu by lia. unfold W. ring. }
 assert (R2_: Rabs ((u1 i 0%nat x*W 0%nat+u1 i 1%nat x*W 1%nat)+(n1 i 0%nat x*W 2%nat+n1 i 1%nat x*W 3%nat)-vv z j i)<=4*(er*V)).
 { set (E := fun k => dl i k-(u1 i 0%nat x*q 0%nat k x+u1 i 1%nat x*q 1%nat k x+(n1 i 0%nat x*q 2%nat k x+n1 i 1%nat x*q 3%nat k x))). set (v := vv z j).
   replace ((u1 i 0%nat x*W 0%nat+u1 i 1%nat x*W 1%nat)+(n1 i 0%nat x*W 2%nat+n1 i 1%nat x*W 3%nat)-v i) with (-(E 0%nat*v 0%nat+E 1%nat*v 1%nat+(E 2%nat*v 2%nat+E 3%nat*v 3%nat))).
   rewrite Rabs_Ropp. replace (4*(er*V)) with (er*V+er*V+(er*V+er*V)) by ring. apply ab_pl; apply ab_pl; apply ab_mul; try (apply EQ; lia); apply vv_b; lia.
   unfold E,W,Wf. fold v. destruct i as [|[|[|[|i]]]]; try lia; unfold dl; cbn [Nat.eqb]; ring. }
 assert (R3_: Rabs (Ev j i-(lin i x (pls (DD_ j) (tj 0 (JJ (S j)),tj 1 (JJ (S j)))) (JJ (S j))-sig i*lin i (th j) (pls (0,0) (tj 0 (JJ j),tj 1 (JJ j))) (JJ j)))<=B+B).
 { unfold Ev. set (X := Pf (psi (neg (th (S j))) (JJ (S j))) i) in *. set (Y := Pf (psi (th j) (JJ j)) i) in *. set (X' := lin i x _ _) in *. set (Y' := lin i (th j) _ _) in *. replace (X-sig i*Y-(X'-sig i*Y')) with ((X-X')-sig i*(Y-Y')) by ring. apply ab_mi; auto. rewrite Rabs_mult,sgb,Rmult_1_l. exact b. }
 rewrite R1_ in R3_. replace (Ev j i-vv z j i) with ((Ev j i-((u1 i 0%nat x*W 0%nat+u1 i 1%nat x*W 1%nat)+(n1 i 0%nat x*W 2%nat+n1 i 1%nat x*W 3%nat)))+((u1 i 0%nat x*W 0%nat+u1 i 1%nat x*W 1%nat)+(n1 i 0%nat x*W 2%nat+n1 i 1%nat x*W 3%nat)-vv z j i)) by ring.
 eapply Rle_lt_trans. apply (ab_pl _ _ _ _ R3_ R2_). assert (4*(er*V)<=V/4). { assert (er*V<=1/16*V) by (apply Rmult_le_compat_r; lra). lra. } assert (B<=2*(C*(ka*ka))) by (unfold B; lra). assert (6*(C*(ka*ka)) = V) by (unfold V; ring). lra. Qed.
End Z.
Lemma np : (0<n)%nat. Proof. lia. Qed.
Notation ok := (okf n).
Lemma ok_uu c : (c<2)%nat -> ok (fun z => uu z c). Proof. intro Hc. unfold uu. apply (ok_s n np). apply (ok_n n np). apply (ok_s n np). apply ok_x; lia. apply (ok_c n np). Qed.
Lemma ok_vv j i : (j<N)%nat -> (i<4)%nat -> ok (fun z => vv z j i). Proof. intros Hj Hi. unfold vv. apply (ok_s n np). apply (ok_n n np). apply (ok_s n np). apply ok_x; lia. apply (ok_c n np). Qed.
Lemma ok_tj c (J:(nat->R)->R*R) : ok (fun z => fst (J z)) -> ok (fun z => snd (J z)) -> ok (fun z => tj c (J z)). Proof. intros H K. unfold tj. apply (ok_p n); now apply (ok_s n np). Qed.
Lemma ok_W h j (x:(nat->R)->R*R) : (h<4)%nat -> (j<N)%nat -> ok (fun z => fst (x z)) -> ok (fun z => snd (x z)) -> ok (fun z => Wf (vv z j) h (x z)).
Proof. intros Hh Hj H K. unfold Wf. assert (G: forall i, (i<4)%nat -> ok (fun z => q h i (x z)*vv z j i)). { intros i Hi. apply (ok_m n np). apply (ok_l n np (q h i) x); auto. now apply ok_vv. } apply (ok_p n (fun z => q h 0%nat (x z)*vv z j 0+q h 1%nat (x z)*vv z j 1) (fun z => q h 2%nat (x z)*vv z j 2+q h 3%nat (x z)*vv z j 3)); apply (ok_p n); apply G; lia. Qed.
Definition ok4 (s:(nat->R)->(R*R)*(R*R)) := (ok (fun z => fst (fst (s z))) /\ ok (fun z => snd (fst (s z)))) /\ (ok (fun z => fst (snd (s z))) /\ ok (fun z => snd (snd (s z)))).
Lemma ok_o f : ok f -> ok (fun z => -f z). Proof. intro H. apply (ok_ext n (fun z => 0-f z)). intro; ring. apply (ok_n n np); auto. apply (ok_c n np). Qed.
Lemma ok_ref (x:(nat->R)->R*R) : ok (fun z => fst (x z)) -> ok (fun z => snd (x z)) -> ok (fun z => fst (ref w (x z))) /\ ok (fun z => snd (ref w (x z))).
Proof. intros H K. unfold ref. cbn [fst snd]. split; apply (ok_n n np); try apply (ok_c n np); now apply ok_o. Qed.
Lemma ok_st j : (j<=N)%nat -> ok4 (fun z => st z j).
Proof. induction j as [|j IH]; intro Hj.
 - unfold ok4. cbn [st fst snd]. unfold Jdep. cbn [fst snd]. split; split; try apply (ok_c n np); apply (ok_p n); apply (ok_s n np); apply ok_uu; lia.
 - destruct (IH ltac:(lia)) as [[a b] [c d]]. destruct (ok_ref (fun z => fst (st z j)) a b) as [a' b']. assert (W: forall h, (h<4)%nat -> ok (fun z => Wf (vv z j) h (ref w (fst (st z j))))) by (intros h Hh; apply ok_W; auto; lia).
   assert (c': ok (fun z => fst (nJ (vv z j) (st z j)))) by (unfold nJ,pls; cbn [fst snd]; apply (ok_p n); auto; apply W; lia). assert (d': ok (fun z => snd (nJ (vv z j) (st z j)))) by (unfold nJ,pls; cbn [fst snd]; apply (ok_p n); auto; apply W; lia).
   assert (T: forall m, ok (fun z => tj m (pls (snd (st z j)) (nJ (vv z j) (st z j))))) by (intro m; apply ok_tj; unfold pls; cbn [fst snd]; now apply (ok_p n)).
   assert (E: forall h m, (h<4)%nat -> ok (fun z => Wf (vv z j) h (ref w (fst (st z j)))-tj m (pls (snd (st z j)) (nJ (vv z j) (st z j))))) by (intros; apply (ok_n n np); auto).
   unfold ok4. cbn [st]. unfold nx. cbn [fst snd]. split; [|now split]. unfold neg,pls at 1 3,nD. cbn [fst snd]. split; apply ok_o; apply (ok_p n); auto; apply E; lia. Qed.
Lemma ok_psi (x J:(nat->R)->R*R) i : ok (fun z => fst (x z)) -> ok (fun z => snd (x z)) -> ok (fun z => fst (J z)) -> ok (fun z => snd (J z)) -> ok (fun z => psi (x z) (J z) i).
Proof. intros a b c d. unfold psi. destruct (i<?4)%nat eqn:E; [|apply (ok_c n np)]. apply Nat.ltb_lt in E. apply (ok_p n). apply (ok_l n np (k0 i) x); auto. apply (ok_p n); apply (ok_m n np); auto. apply (ok_l n np (n0 i 0%nat) x); auto. apply (ok_l n np (n0 i 1%nat) x); auto. Qed.
Lemma ok_P (X:(nat->R)->vec) j : (j<4)%nat -> (forall i, ok (fun z => X z i)) -> (forall z i, (4<=i)%nat -> X z i = 0) -> (forall z i, cube n z -> Rabs (X z i)<=A) -> ok (fun z => Pf (X z) j).
Proof. intros Hj H Z0 B. destruct (LP j Hj) as [M [m0 HM]]. assert (G: exists K, 0<=K /\ forall i z y d, cube n z -> cube n y -> (forall k, (k<n)%nat -> Rabs (z k-y k)<=d) -> Rabs (X z i-X y i)<=K*d).
 { destruct (H 0%nat) as [M0 [z0 [_ L0_]]]. destruct (H 1%nat) as [M1 [z1' [_ L1_]]]. destruct (H 2%nat) as [M2 [z2 [_ L2_]]]. destruct (H 3%nat) as [M3 [z3 [_ L3_]]]. exists (M0+M1+M2+M3). split. lra. intros i z y d Hz Hy Hd. pose proof (dpos n np _ _ _ Hd) as d0.
   assert (0<=M0*d /\ 0<=M1*d /\ 0<=M2*d /\ 0<=M3*d) by (repeat split; now apply Rmult_le_pos). rewrite !Rmult_plus_distr_r. destruct i as [|[|[|[|i]]]]. specialize (L0_ z y d Hz Hy Hd). lra. specialize (L1_ z y d Hz Hy Hd). lra. specialize (L2_ z y d Hz Hy Hd). lra. specialize (L3_ z y d Hz Hy Hd). lra. rewrite !Z0 by lia. rewrite Rminus_eq_0,Rabs_R0. lra. }
 destruct G as [K [K0 HK]]. set (c := Rabs (Pf (fun _ => 0) j)). assert (c0: 0<=c) by apply Rabs_pos.
 exists (c+M*Rabs A+M*K). assert (0<=M*Rabs A) by (apply Rmult_le_pos; auto using Rabs_pos). assert (0<=M*K) by now apply Rmult_le_pos. split. lra. split.
 - intros z Hz. pose proof (Rle_abs A). assert (a0: 0<=A). { eapply Rle_trans; [|apply (B z 0%nat Hz)]. apply Rabs_pos. } assert (h1: forall i:nat, Rabs ((fun _:nat => 0) i)<=A) by (intro; cbv beta; rewrite Rabs_R0; lra). assert (h2: forall i, Rabs (X z i-(fun _:nat => 0) i)<=A) by (intro; cbv beta; rewrite Rminus_0_r; auto). pose proof (HM (X z) (fun _ => 0) A (fun i => B z i Hz) h1 h2) as h. assert (M*A<=M*Rabs A) by (apply Rmult_le_compat_l; auto).
   replace (Pf (X z) j) with ((Pf (X z) j-Pf (fun _ => 0) j)+Pf (fun _ => 0) j) by ring. eapply Rle_trans. apply Rabs_triang. fold c. lra.
 - intros z y d Hz Hy Hd. pose proof (dpos n np _ _ _ Hd) as d0. eapply Rle_trans. apply (HM (X z) (X y) (K*d)); auto. replace (M*(K*d)) with (M*K*d) by ring. apply Rmult_le_compat_r; auto. lra. Qed.
Definition F (z:nat->R) (i:nat) := if (i<?2)%nat then Ec z i else Ev z ((i-2)/4) ((i-2) mod 4).
Lemma idx i : (2<=i<n)%nat -> ((i-2)/4<N)%nat /\ ((i-2) mod 4<4)%nat /\ i = (2+(4*((i-2)/4)+(i-2) mod 4))%nat.
Proof. intro H. pose proof (Nat.div_mod (i-2) 4 ltac:(lia)) as D. pose proof (Nat.mod_upper_bound (i-2) 4 ltac:(lia)) as M. repeat split; auto; lia. Qed.
Lemma ok_F i : (i<n)%nat -> ok (fun z => F z i).
Proof. intro Hi. unfold F. destruct (i<?2)%nat eqn:E.
 - destruct (ok_st N (le_n _)) as [[a b] _]. unfold Ec,th. apply (ok_n n np); [|apply (ok_c n np)]. destruct i; cbn [pc]; auto.
 - apply Nat.ltb_ge in E. destruct (idx i ltac:(lia)) as [h1 [h2 _]]. set (j := ((i-2)/4)%nat) in *. set (r := ((i-2) mod 4)%nat) in *. destruct (ok_st (S j) ltac:(lia)) as [[a b] [c d]]. destruct (ok_st j ltac:(lia)) as [[a' b'] [c' d']].
   assert (Kb: forall z m, cube n z -> (m<=N)%nat -> b2 (JJ z m) ka0). { intros z m Hz Hm. pose proof ka1 as [k1' _]. destruct (J_b z Hz m Hm). split; lra. }
   unfold Ev. apply (ok_n n np); [|apply (ok_s n np)]; apply ok_P; auto.
   + intro k. apply (ok_psi (fun z => neg (th z (S j))) (fun z => JJ z (S j))); auto; unfold neg,th; cbn [fst snd]; now apply ok_o. + intros z k Hk. unfold psi. now rewrite (proj2 (Nat.ltb_ge k 4) Hk).
   + intro k. now apply (ok_psi (fun z => th z j) (fun z => JJ z j)). + intros z k Hk. unfold psi. now rewrite (proj2 (Nat.ltb_ge k 4) Hk). + intros z k Hz. apply BA. apply Kb; auto; lia. Qed.
Lemma unif m : (m<=n)%nat -> exists M, 0<=M /\ forall i z y d, (i<m)%nat -> cube n z -> cube n y -> (forall k, (k<n)%nat -> Rabs (z k-y k)<=d) -> Rabs (F z i-F y i)<=M*d.
Proof. induction m as [|m IH]; intro Hm. exists 0. split. lra. intros; lia. destruct (IH ltac:(lia)) as [M [m0 H]]. destruct (ok_F m ltac:(lia)) as [M' [m0' [_ H']]]. exists (M+M'). split. lra. intros i z y d Hi Hz Hy Hd. pose proof (dpos n np _ _ _ Hd) as d0. assert (0<=M*d) by now apply Rmult_le_pos. assert (0<=M'*d) by now apply Rmult_le_pos. rewrite Rmult_plus_distr_r.
 destruct (Nat.eq_dec i m) as [->|Ne]. specialize (H' z y d Hz Hy Hd). lra. specialize (H i z y d ltac:(lia) Hz Hy Hd). lra. Qed.
Theorem proche : exists (a J:nat->R*R), a 0%nat = (0,0) /\ a N = p2 /\ (forall j, (j<=N)%nat -> b2 (J j) (4*(C*U))) /\ forall j i, (j<N)%nat -> (i<4)%nat -> Pf (psi (neg (a (S j))) (J (S j))) i = sig i*Pf (psi (a j) (J j)) i.
Proof. destruct (Miranda.miranda n F) as [z [Hz Hf]].
 - intros x Hx eta He. destruct (unif n (le_n _)) as [M [m0 HM]]. exists (eta/(M+1)). split. apply Rdiv_lt_0_compat; lra. intros y Hy Hd i Hi. eapply Rle_trans. apply (HM i y x _ Hi Hy Hx Hd). replace (M*(eta/(M+1))) with (eta*(M/(M+1))) by (field; lra). rewrite <- (Rmult_1_r eta) at 2. apply Rmult_le_compat_l. lra. apply Rmult_le_reg_r with (M+1). lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra.
 - intros x Hx i Hi. unfold F. destruct (i<?2)%nat eqn:E.
   + apply Nat.ltb_lt in E. pose proof (Ec_s x Hx i E) as h. apply Rabs_lt_between in h. split; intro K; rewrite K in h; lra.
   + apply Nat.ltb_ge in E. destruct (idx i ltac:(lia)) as [h1 [h2 h3]]. pose proof (Ev_s x Hx _ _ h1 h2) as h. unfold vv in h at 1. rewrite <- h3 in h. apply Rabs_lt_between in h. split; intro K; rewrite K in h; lra.
 - exists (th z),(JJ z). split. reflexivity. split; [|split].
   + pose proof (Hf 0%nat ltac:(lia)) as h0. pose proof (Hf 1%nat ltac:(lia)) as h1. unfold F,Ec in h0,h1. cbn [Nat.ltb Nat.leb pc] in h0,h1. destruct (th z N) as [a b]. destruct p2 as [a' b']. cbn [fst snd] in h0,h1. f_equal; lra.
   + intros j Hj. now apply J_b.
   + intros j i Hj Hi. pose proof (Hf (2+(4*j+i))%nat ltac:(lia)) as h. unfold F in h. replace (2+(4*j+i)<?2)%nat with false in h by (symmetry; apply Nat.ltb_ge; lia). replace (2+(4*j+i)-2)%nat with (i+j*4)%nat in h by lia. rewrite Nat.div_add,Nat.mod_add in h by lia. rewrite (Nat.div_small i 4),(Nat.mod_small i 4) in h by lia. cbn [Nat.add] in h. unfold Ev in h. lra. Qed.
End N.
End P.
Print Assumptions proche.
