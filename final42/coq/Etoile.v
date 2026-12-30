(* Une etoile dans le champ des deux soleils qui rebondissent : l'equation en E, ses symetries, l'unicite des solutions. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import LienOk.
Open Scope R_scope.
Definition aE (E:R) := (1+cos E)/2.
Definition champ (E:R) (s:nat->R) (r:nat) : R := let a := aE E in match r with
 | 0%nat => 2*a*s 2%nat | 1%nat => 2*a*s 3%nat
 | 2%nat => -a*((s 0%nat-a)*rr (s 0%nat-a) (s 1%nat)^3+(s 0%nat+a)*rr (s 0%nat+a) (s 1%nat)^3)
 | _ => -a*(s 1%nat*(rr (s 0%nat-a) (s 1%nat)^3+rr (s 0%nat+a) (s 1%nat)^3)) end.
Definition libre (E:R) (s:nat->R) := 0<(s 0%nat-aE E)^2+(s 1%nat)^2 /\ 0<(s 0%nat+aE E)^2+(s 1%nat)^2.
Definition vrai (q:R->nat->R) (E:R) := libre E (q E) /\ forall r, (r<4)%nat -> is_derive (fun s => q s r) E (champ E (q E) r).
Definition etoile (q:R->nat->R) := forall E, vrai q E.
Definition un (x:R) := x = 1 \/ x = -1.
Lemma champ_ext E s s' : (forall r, (r<4)%nat -> s r = s' r) -> forall r, (r<4)%nat -> champ E s r = champ E s' r.
Proof. intros H r Hr. unfold champ. rewrite !(H 0%nat),!(H 1%nat),!(H 2%nat),!(H 3%nat) by lia. reflexivity. Qed.
Lemma rr_n x y x' y' : x'^2 = x^2 -> y'^2 = y^2 -> rr x y = rr x' y'. Proof. intros A B. unfold rr. now rewrite A,B. Qed.
Lemma aE_c E E' : cos E' = cos E -> aE E' = aE E. Proof. intro H. unfold aE. now rewrite H. Qed.
Definition sgn (sx sy sg:R) (r:nat) := match r with 0%nat => sx | 1%nat => sy | 2%nat => sx*sg | _ => sy*sg end.
Definition tourne (sx sy sg tau:R) (q:R->nat->R) (E:R) (r:nat) := sgn sx sy sg r*q (sg*E+tau) r.
Lemma sym_vrai sx sy sg tau q E : un sx -> un sy -> un sg -> cos (sg*E+tau) = cos E -> vrai q (sg*E+tau) -> vrai (tourne sx sy sg tau q) E.
Proof. intros HX HY HG HC [[L1 L2] D]. pose proof (aE_c _ _ HC) as A. rewrite A in L1,L2. split.
 - unfold libre,tourne,sgn. set (a:=aE E) in *. set (s:=q (sg*E+tau)) in *. destruct HX as [-> | ->],HY as [-> | ->]; split; nra.
 - intros r Hr. pose proof (D r Hr) as Dr. unfold tourne at 1.
   assert (K: is_derive (fun s => sgn sx sy sg r*q (sg*s+tau) r) E (sgn sx sy sg r*(sg*champ (sg*E+tau) (q (sg*E+tau)) r))).
   { apply is_derive_scal. apply (is_derive_comp (fun s => q s r) (fun s => sg*s+tau)); [exact Dr|]. auto_derive; auto; ring. }
   replace (champ E (tourne sx sy sg tau q E) r) with (sgn sx sy sg r*(sg*champ (sg*E+tau) (q (sg*E+tau)) r)); [exact K|]. clear K Dr D.
   assert (S2: sg*sg = 1) by (destruct HG as [-> | ->]; ring). unfold champ,tourne. rewrite A. cbv zeta. set (a:=aE E). set (s:=q (sg*E+tau)). cbn [sgn].
   assert (Y2: (sy*s 1%nat)^2 = (s 1%nat)^2) by (destruct HY as [-> | ->]; ring).
   destruct r as [|[|[|[|r]]]]; [cbn [sgn]; ring|cbn [sgn]; ring| | |lia]; cbn [sgn].
   + destruct HX as [-> | ->].
     * rewrite (rr_n (1*s 0%nat-a) (sy*s 1%nat) (s 0%nat-a) (s 1%nat)),(rr_n (1*s 0%nat+a) (sy*s 1%nat) (s 0%nat+a) (s 1%nat)) by (try (symmetry; exact Y2); ring). transitivity ((sg*sg)*(- a*((s 0%nat-a)*rr (s 0%nat-a) (s 1%nat)^3+(s 0%nat+a)*rr (s 0%nat+a) (s 1%nat)^3))). ring. rewrite S2. ring.
     * rewrite (rr_n (-1*s 0%nat-a) (sy*s 1%nat) (s 0%nat+a) (s 1%nat)),(rr_n (-1*s 0%nat+a) (sy*s 1%nat) (s 0%nat-a) (s 1%nat)) by (try (symmetry; exact Y2); ring). transitivity ((sg*sg)*(a*((s 0%nat-a)*rr (s 0%nat-a) (s 1%nat)^3+(s 0%nat+a)*rr (s 0%nat+a) (s 1%nat)^3))). ring. rewrite S2. ring.
   + destruct HX as [-> | ->].
     * rewrite (rr_n (1*s 0%nat-a) (sy*s 1%nat) (s 0%nat-a) (s 1%nat)),(rr_n (1*s 0%nat+a) (sy*s 1%nat) (s 0%nat+a) (s 1%nat)) by (try (symmetry; exact Y2); ring). transitivity ((sg*sg)*(sy*(- a*(s 1%nat*(rr (s 0%nat-a) (s 1%nat)^3+rr (s 0%nat+a) (s 1%nat)^3))))). ring. rewrite S2. ring.
     * rewrite (rr_n (-1*s 0%nat-a) (sy*s 1%nat) (s 0%nat+a) (s 1%nat)),(rr_n (-1*s 0%nat+a) (sy*s 1%nat) (s 0%nat-a) (s 1%nat)) by (try (symmetry; exact Y2); ring). transitivity ((sg*sg)*(sy*(- a*(s 1%nat*(rr (s 0%nat-a) (s 1%nat)^3+rr (s 0%nat+a) (s 1%nat)^3))))). ring. rewrite S2. ring.
Qed.
Theorem etoile_sym sx sy sg tau q : un sx -> un sy -> un sg -> (forall E, cos (sg*E+tau) = cos E) -> etoile q -> etoile (tourne sx sy sg tau q).
Proof. intros HX HY HG HC H E. apply sym_vrai; auto. Qed.
(* unicite *)
Lemma majf (g:R->R) a b : a<=b -> (forall t, a<=t<=b -> continuous g t) -> exists M, 0<=M /\ forall t, a<=t<=b -> Rabs (g t)<=M.
Proof. intros L C. destruct (continuity_ab_maj (fun t => Rabs (g t)) a b L) as [m [H1 _]].
 - intros t Ht. apply continuity_pt_filterlim. apply (continuous_comp g Rabs). now apply C. apply continuous_Rabs.
 - exists (Rabs (g m)). split. apply Rabs_pos. exact H1. Qed.
Lemma mono_neg (h dh:R->R) a b : a<=b -> (forall t, a<=t<=b -> is_derive h t (dh t)) -> (forall t, a<=t<=b -> dh t<=0) -> h b<=h a.
Proof. intros L D N. destruct (Rle_lt_or_eq_dec _ _ L) as [L'|<-]; [|lra]. destruct (MVT_gen h a b dh) as [c [C1 C2]].
 - intros x Hx. rewrite Rmin_left,Rmax_right in Hx by lra. apply D. lra.
 - intros x Hx. rewrite Rmin_left,Rmax_right in Hx by lra. apply continuity_pt_filterlim. apply (ex_derive_continuous h). exists (dh x). apply D. lra.
 - rewrite Rmin_left,Rmax_right in C1 by lra. pose proof (N c C1). nra. Qed.
Lemma norme x y : 0<x^2+y^2 -> 0<rr x y /\ rr x y*sqrt (x^2+y^2) = 1 /\ Rabs x<=sqrt (x^2+y^2) /\ Rabs y<=sqrt (x^2+y^2) /\ sqrt (x^2+y^2)*sqrt (x^2+y^2) = x^2+y^2.
Proof. intro H. pose proof (sqrt_lt_R0 _ H) as S. unfold rr. repeat split. now apply Rinv_0_lt_compat. field. lra.
 rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. nra. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. nra. apply sqrt_sqrt. lra. Qed.
Lemma mink x y x' y' : 0<x^2+y^2 -> 0<x'^2+y'^2 -> sqrt (x^2+y^2)<=sqrt (x'^2+y'^2)+(Rabs (x-x')+Rabs (y-y')).
Proof. intros H H'. destruct (norme _ _ H') as (_&_&A&B&C). set (s:=sqrt (x'^2+y'^2)) in *. pose proof (Rabs_pos (x-x')) as P1. pose proof (Rabs_pos (y-y')) as P2. pose proof (Rabs_pos x') as P3. pose proof (Rabs_pos y') as P4.
 rewrite <- (sqrt_square (s+(Rabs (x-x')+Rabs (y-y')))) by lra. apply sqrt_le_1_alt. set (u:=Rabs (x-x')) in *. set (v:=Rabs (y-y')) in *.
 assert (X: x^2<=(Rabs x'+u)^2). { rewrite <- (pow2_abs x). apply pow_incr. split. apply Rabs_pos. replace x with (x'+(x-x')) at 1 by ring. apply Rabs_triang. }
 assert (Y: y^2<=(Rabs y'+v)^2). { rewrite <- (pow2_abs y). apply pow_incr. split. apply Rabs_pos. replace y with (y'+(y-y')) at 1 by ring. apply Rabs_triang. }
 pose proof (pow2_abs x') as Q1. pose proof (pow2_abs y') as Q2. assert (Rabs x'*u<=s*u) by (apply Rmult_le_compat_r; auto). assert (Rabs y'*v<=s*v) by (apply Rmult_le_compat_r; auto). assert (0<=u*v) by (apply Rmult_le_pos; auto). nra. Qed.
Lemma ecart_rr x y x' y' M : 0<x^2+y^2 -> 0<x'^2+y'^2 -> rr x y<=M -> rr x' y'<=M -> Rabs (rr x y-rr x' y')<=M^2*(Rabs (x-x')+Rabs (y-y')).
Proof. intros H H' B B'. destruct (norme _ _ H) as (G1&G2&_). destruct (norme _ _ H') as (G1'&G2'&_). pose proof (mink _ _ _ _ H H') as K1. pose proof (mink _ _ _ _ H' H) as K2. rewrite (Rabs_minus_sym x' x),(Rabs_minus_sym y' y) in K2.
 set (d:=Rabs (x-x')+Rabs (y-y')) in *. set (g:=rr x y) in *. set (g':=rr x' y') in *. set (s:=sqrt (x^2+y^2)) in *. set (s':=sqrt (x'^2+y'^2)) in *.
 replace (g-g') with (g*g'*(s'-s)) by (replace (g*g'*(s'-s)) with (g*(g'*s')-g'*(g*s)) by ring; rewrite G2,G2'; ring). rewrite Rabs_mult,(Rabs_pos_eq (g*g')) by (apply Rmult_le_pos; lra). apply Rmult_le_compat. apply Rmult_le_pos; lra. apply Rabs_pos. replace (M^2) with (M*M) by ring. apply Rmult_le_compat; lra. apply Rabs_le. lra. Qed.
Lemma cube g g' M n : 0<g<=M -> 0<g'<=M -> Rabs (g-g')<=M^2*n -> Rabs (g^3-g'^3)<=3*M^4*n.
Proof. intros A B H. replace (g^3-g'^3) with ((g-g')*(g^2+g*g'+g'^2)) by ring. rewrite Rabs_mult. replace (3*M^4*n) with ((M^2*n)*(3*M^2)) by ring. apply Rmult_le_compat; auto; try apply Rabs_pos. rewrite Rabs_pos_eq by nra. nra. Qed.
Lemma terme z z' g g' M n : 1<=M -> 0<=n -> 0<g<=M -> 0<g'<=M -> Rabs (g-g')<=M^2*n -> Rabs (z-z')<=n -> Rabs z'<=2*M -> Rabs (z*g^3-z'*g'^3)<=7*M^5*n.
Proof. intros HM Hn A B H K L. pose proof (cube _ _ _ _ A B H) as C. replace (z*g^3-z'*g'^3) with ((z-z')*g^3+z'*(g^3-g'^3)) by ring. eapply Rle_trans. apply Rabs_triang. rewrite !Rabs_mult. assert (G3: 0<=g^3<=M^3) by (split; [apply pow_le; lra|apply pow_incr; lra]). rewrite (Rabs_pos_eq (g^3)) by lra.
 assert (T1: Rabs (z-z')*g^3<=n*M^3) by (apply Rmult_le_compat; try lra; apply Rabs_pos). assert (T2: Rabs z'*Rabs (g^3-g'^3)<=(2*M)*(3*M^4*n)) by (apply Rmult_le_compat; try lra; apply Rabs_pos).
 assert (P: M^3<=M^5) by (apply Rle_pow; [exact HM|lia]). assert (n*M^3<=n*M^5) by (apply Rmult_le_compat_l; auto). replace ((2*M)*(3*M^4*n)) with (6*(n*M^5)) in T2 by ring. replace (7*M^5*n) with (7*(n*M^5)) by ring. lra. Qed.
Lemma aE_b E : 0<=aE E<=1. Proof. unfold aE. pose proof (COS_bound E). lra. Qed.
Definition ec (s s':nat->R) := Rabs (s 0%nat-s' 0%nat)+Rabs (s 1%nat-s' 1%nat)+Rabs (s 2%nat-s' 2%nat)+Rabs (s 3%nat-s' 3%nat).
Lemma champ_lip E s s' M r : 1<=M -> (r<4)%nat -> libre E s -> libre E s' -> (forall r, (r<4)%nat -> Rabs (s' r)<=M) ->
 rr (s 0%nat-aE E) (s 1%nat)<=M -> rr (s 0%nat+aE E) (s 1%nat)<=M -> rr (s' 0%nat-aE E) (s' 1%nat)<=M -> rr (s' 0%nat+aE E) (s' 1%nat)<=M -> Rabs (champ E s r-champ E s' r)<=14*M^5*ec s s'.
Proof. intros HM Hr [L1 L2] [L1' L2'] B G1 G2 G1' G2'. pose proof (aE_b E) as A. set (a:=aE E) in *. set (n:=ec s s').
 pose proof (Rabs_pos (s 0%nat-s' 0%nat)) as N0. pose proof (Rabs_pos (s 1%nat-s' 1%nat)) as N1. pose proof (Rabs_pos (s 2%nat-s' 2%nat)) as N2. pose proof (Rabs_pos (s 3%nat-s' 3%nat)) as N3. assert (Nn: 0<=n) by (unfold n,ec; lra).
 assert (M5: 1<=M^5) by (apply pow_R1_Rle; exact HM). assert (Mn: n<=M^5*n) by (rewrite <- (Rmult_1_l n) at 1; apply Rmult_le_compat_r; auto).
 assert (K1: Rabs (rr (s 0%nat-a) (s 1%nat)-rr (s' 0%nat-a) (s' 1%nat))<=M^2*n). { eapply Rle_trans. apply ecart_rr; eauto. apply Rmult_le_compat_l. apply pow_le; lra. replace (s 0%nat-a-(s' 0%nat-a)) with (s 0%nat-s' 0%nat) by ring. unfold n,ec. lra. }
 assert (K2: Rabs (rr (s 0%nat+a) (s 1%nat)-rr (s' 0%nat+a) (s' 1%nat))<=M^2*n). { eapply Rle_trans. apply ecart_rr; eauto. apply Rmult_le_compat_l. apply pow_le; lra. replace (s 0%nat+a-(s' 0%nat+a)) with (s 0%nat-s' 0%nat) by ring. unfold n,ec. lra. }
 destruct (norme _ _ L1) as (P1&_). destruct (norme _ _ L2) as (P2&_). destruct (norme _ _ L1') as (P1'&_). destruct (norme _ _ L2') as (P2'&_).
 assert (Z: forall x, Rabs x<=n -> Rabs (2*a*x)<=14*M^5*n). { intros x Hx. rewrite Rabs_mult,(Rabs_pos_eq (2*a)) by lra. pose proof (Rabs_pos x). nra. }
 assert (W: forall u v, Rabs u<=7*M^5*n -> Rabs v<=7*M^5*n -> Rabs (-a*(u+v))<=14*M^5*n). { intros u v Hu Hv. rewrite Rabs_mult,Rabs_Ropp,(Rabs_pos_eq a) by lra. pose proof (Rabs_triang u v). pose proof (Rabs_pos (u+v)). nra. }
 pose proof (B 0%nat ltac:(lia)) as B0. pose proof (B 1%nat ltac:(lia)) as B1. unfold champ. fold a. cbv zeta. destruct r as [|[|[|[|r]]]]; [| | | |lia].
 - replace (2*a*s 2%nat-2*a*s' 2%nat) with (2*a*(s 2%nat-s' 2%nat)) by ring. apply Z. unfold n,ec. lra.
 - replace (2*a*s 3%nat-2*a*s' 3%nat) with (2*a*(s 3%nat-s' 3%nat)) by ring. apply Z. unfold n,ec. lra.
 - match goal with |- Rabs (- a*(?u+?v)- - a*(?u'+?v'))<=_ => replace (- a*(u+v)- - a*(u'+v')) with (- a*((u-u')+(v-v'))) by ring end. apply W; apply terme; auto.
   replace (s 0%nat-a-(s' 0%nat-a)) with (s 0%nat-s' 0%nat) by ring. unfold n,ec. lra. eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp,(Rabs_pos_eq a) by lra. lra.
   replace (s 0%nat+a-(s' 0%nat+a)) with (s 0%nat-s' 0%nat) by ring. unfold n,ec. lra. eapply Rle_trans. apply Rabs_triang. rewrite (Rabs_pos_eq a) by lra. lra.
 - match goal with |- Rabs (- a*(?y*(?u+?v))- - a*(?y'*(?u'+?v')))<=_ => replace (- a*(y*(u+v))- - a*(y'*(u'+v'))) with (- a*((y*u-y'*u')+(y*v-y'*v'))) by ring end. apply W; apply terme; auto; try (unfold n,ec; lra); lra. Qed.
