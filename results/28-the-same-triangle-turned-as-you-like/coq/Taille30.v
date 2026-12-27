(* La taille du triangle le long du mouvement : R = 2 Kq(f), P = -Dq(f,v) ; convexite, inegalites ; toutes les briques de l'argument contre le choc triple. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Euler30 Flot30 Conv30 Etat30 Rot30 Donnee30. Open Scope R_scope.
Lemma dln (f:R->R) t l : is_derive f t l -> 0<f t -> is_derive (fun t => ln (f t)) t (l/f t).
Proof. intros D P. evar_last. apply (is_derive_comp ln f). apply is_derive_Reals. now apply derivable_pt_lim_ln. exact D. reflexivity. Qed.
Lemma dsq (f:R->R) t l : is_derive f t l -> 0<f t -> is_derive (fun t => sqrt (f t)) t (l/(2*sqrt (f t))). Proof. intros D P. now apply is_derive_sqrt. Qed.
Lemma dat (f:R->R) t l : is_derive f t l -> is_derive (fun t => atan (f t)) t (l/(1+f t^2)).
Proof. intros D. evar_last. apply (is_derive_comp atan f). apply is_derive_Reals. apply derivable_pt_lim_atan. exact D. unfold scal; simpl; unfold mult; simpl. unfold Rsqr. eqR. field. nra. Qed.
Lemma dpr (f g:R->R) t a b : is_derive f t a -> is_derive g t b -> is_derive (fun t => f t*g t) t (a*g t+f t*b). Proof. intros. apply (is_derive_mult f g); auto. intros; apply Rmult_comm. Qed.
Lemma dso (f g:R->R) t a b : is_derive f t a -> is_derive g t b -> is_derive (fun t => f t+g t) t (a+b). Proof. intros. now apply (is_derive_plus (V:=R_NormedModule)). Qed.
Lemma dmo (f g:R->R) t a b : is_derive f t a -> is_derive g t b -> is_derive (fun t => f t-g t) t (a-b). Proof. intros. now apply (is_derive_minus (V:=R_NormedModule)). Qed.
Lemma dsc (k:R) (f:R->R) t a : is_derive f t a -> is_derive (fun t => k*f t) t (k*a). Proof. intros. now apply (is_derive_scal f). Qed.
Lemma mono_d (f f':R->R) a b : a<=b -> (forall t, a<=t<=b -> is_derive f t (f' t)) -> (forall t, a<=t<=b -> 0<=f' t) -> f a<=f b. Proof. intros H D P. assert (0*(b-a)<=f b-f a) by (apply (accb f f'); auto). lra. Qed.
Lemma pm3 a b : 0<a -> 0<b -> 0<2*a*b. Proof. intros. apply Rmult_lt_0_compat; lra. Qed.
Lemma pm3' a b : 0<=a -> 0<=b -> 0<=2*a*b. Proof. intros. apply Rmult_le_pos; lra. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation atteint := (atteint m1 m2 m3). Notation mv := (mv m1 m2 m3). Notation Uu := (Uu m1 m2 m3). Notation Dl := (Dl m1 m2 m3).
Lemma Dq_pol x y : Dq x y = Kq (fun i => x i+y i)-Kq x-Kq y. Proof. rewrite (Kq_lin m1 m2 m3 M1 M2 M3 x y 1 (fun i => x i+y i)) by (intros; ring). ring. Qed.
Lemma dDq (x y:R->vec) x' y' t : (forall i, (i<4)%nat -> is_derive (fun t => x t i) t (x' i)) -> (forall i, (i<4)%nat -> is_derive (fun t => y t i) t (y' i)) -> is_derive (fun t => Dq (x t) (y t)) t (Dq x' (y t)+Dq (x t) y').
Proof. intros Dx Dy. apply (is_derive_ext (fun t => Kq (fun i => x t i+y t i)-Kq (x t)-Kq (y t))). intro s. symmetry. apply Dq_pol. evar_last. apply dmo. apply dmo. apply (dK_ m1 m2 m3 M1 M2 M3 (fun t i => x t i+y t i) (fun i => x' i+y' i)). intros i Hi. apply dso; auto. apply (dK_ m1 m2 m3 M1 M2 M3 x x' t Dx). apply (dK_ m1 m2 m3 M1 M2 M3 y y' t Dy).
 eqR. unfold Base30.Dq,tr. cbn [s1 s2]. field. pose proof (Ms0 m1 m2 m3 M1 M2 M3). lra. Qed.
Lemma cs_Dq x y : Dq x y^2<=4*Kq x*Kq y.
Proof. pose proof (Kq0 m1 m2 m3 M1 M2 M3) as K0. assert (Q: forall s, 0<=Kq x+s*Dq x y+s^2*Kq y) by (intro s; rewrite <- (Kq_lin m1 m2 m3 M1 M2 M3 x y s (fun i => x i+s*y i)) by reflexivity; apply K0). pose proof (K0 x) as a0. pose proof (K0 y) as b0. set (a := Kq x) in *. set (b := Kq y) in *. set (d := Dq x y) in *.
 destruct (Req_dec b 0) as [E|E]. - rewrite E in *. assert (d = 0). { destruct (Req_dec d 0); auto. exfalso. pose proof (Q (-(a+1)/d)) as q. replace (a+-(a+1)/d*d+(-(a+1)/d)^2*0) with (-1) in q by (field; auto). lra. } rewrite H. lra.
 - assert (0<b) by lra. pose proof (Q (-d/(2*b))) as q. replace (a+-d/(2*b)*d+(-d/(2*b))^2*b) with (a-d^2/(4*b)) in q by (field; lra). apply (Rmult_le_reg_r (/(4*b))). apply Rinv_0_lt_compat; lra. replace (4*a*b*/(4*b)) with a by (field; lra). unfold Rdiv in q. lra. Qed.
Definition Rr (x:vec) := 2*Kq x. Definition Pp (x:vec) := -Dq x (vt x). Definition Kk (x:vec) := Kq (vt x).
Definition u0 := mu 0/sqrt (Ms/mu 0).
Lemma u00 : 0<u0. Proof. pose proof (mu0 m1 m2 m3 M1 M2 M3 0). pose proof (Ms0 m1 m2 m3 M1 M2 M3). apply Rdiv_lt_0_compat; auto. apply sqrt_lt_R0. now apply Rdiv_lt_0_compat. Qed.
Lemma Rr0 x : rel x -> 0<Rr x. Proof. intro H. unfold Rr. pose proof (h0 m1 m2 m3 M1 M2 M3 x H). lra. Qed.
Lemma U_R x : rel x -> u0<=Uu x*sqrt (Rr x).
Proof. intro H. pose proof (mu0 m1 m2 m3 M1 M2 M3) as mp. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. pose proof (Rr0 x H) as r0. pose proof (rel_n x H) as n0. pose proof (n0 0%nat ltac:(lia)) as n00. set (q := sqrt (Ms/mu 0)). assert (q0: 0<q) by (apply sqrt_lt_R0; now apply Rdiv_lt_0_compat). set (r := sqrt (Rr x)). assert (rp: 0<r) by now apply sqrt_lt_R0.
 assert (N: ns 0 x<=q*r). { unfold q,r. rewrite <- sqrt_mult_alt by (apply Rlt_le; now apply Rdiv_lt_0_compat). rewrite <- (sqrt_pow2 (ns 0 x)) by lra. apply sqrt_le_1_alt. pose proof (Kq_n m1 m2 m3 M1 M2 M3 0 x ltac:(lia)) as K. unfold Rr. replace (Ms/mu 0*(2*Kq x)) with (2*Ms/mu 0*Kq x) by (field; apply Rgt_not_eq,mp). exact K. }
 assert (U: mu 0*/ns 0 x<=Uu x). { apply (tr_un (fun e => mu e*/ns e x) 0). intros e He. apply Rmult_le_pos. apply Rlt_le,mp. apply Rlt_le,Rinv_0_lt_compat. now apply n0. lia. }
 apply Rle_trans with (mu 0*/ns 0 x*r); [|apply Rmult_le_compat_r; lra]. unfold u0. fold q. apply (Rmult_le_reg_r (q*ns 0 x)). now apply Rmult_lt_0_compat. replace (mu 0/q*(q*ns 0 x)) with (mu 0*ns 0 x) by (field; lra). replace (mu 0*/ns 0 x*r*(q*ns 0 x)) with (mu 0*(q*r)) by (field; lra). apply Rmult_le_compat_l; auto. apply Rlt_le,mp. Qed.
Section M.
Variables (z1:vec) (Th n dl:R) (f:R->vec) (A B T:R) (S:R->R). Hypotheses (R1 : rel z1) (Hn : 1<=n) (Hd : 0<dl<=1) (H : Mi m1 m2 m3 z1 Th n dl f A B T S).
Notation h := (Kq z1).
Lemma hp : 0<h. Proof. now apply h0. Qed.
Lemma mvf : mv dl f A B. Proof. apply H. Qed.
Lemma ABT : A<0 /\ 0<T<B. Proof. now apply (Mi_AB m1 m2 m3 z1 Th n dl f A B T S). Qed.
Lemma relf t : A<t<B -> rel (f t). Proof. now apply (Mi_rel m1 m2 m3 z1 Th n dl f A B T S). Qed.
Lemma D0 t : A<t<B -> 0<=Dl dl (f t).
Proof. intro Ht. apply tr_pos. intros e He. pose proof (rel_n _ (relf t Ht) e He). apply Rmult_le_pos. apply Rlt_le,mu0; auto. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. now apply pow_lt. Qed.
Lemma U0 t : A<t<B -> 0<Uu (f t). Proof. intro Ht. pose proof (U_R _ (relf t Ht)) as U. pose proof u00. pose proof (sqrt_pos (Rr (f t))). apply Rnot_le_lt. intro N. assert (Uu (f t)*sqrt (Rr (f t))<=0) by (apply Rmult_le_0_r; auto). lra. Qed.
Lemma eK t : A<t<B -> Kk (f t) = Uu (f t)+Dl dl (f t)+h. Proof. intro Ht. unfold Kk. destruct H as [_ [_ [_ [_ [E _]]]]]. rewrite (E t Ht),W_UD. reflexivity. Qed.
Lemma dRr t : A<t<B -> is_derive (fun t => Rr (f t)) t (-(2*Pp (f t))).
Proof. intro Ht. unfold Rr,Pp. evar_last. apply dsc. apply (dK_ m1 m2 m3 M1 M2 M3 f (vt (f t))). intros i Hi. now apply (mv_x m1 m2 m3 dl f A B mvf). ring. Qed.
Lemma dPp t : A<t<B -> is_derive (fun t => Pp (f t)) t (-(Uu (f t)+2*h)).
Proof. intro Ht. unfold Pp. evar_last. apply (is_derive_opp (fun t => Dq (f t) (vt (f t)))). apply (dDq f (fun t => vt (f t)) (vt (f t)) (acc m1 m2 m3 dl (f t)) t). intros i Hi. now apply (mv_x m1 m2 m3 dl f A B mvf). intros i Hi. now apply (mv_v m1 m2 m3 dl f A B mvf). unfold opp; simpl. eqR. rewrite Dq_xx by auto. rewrite (Dq_sy m1 m2 m3 M1 M2 M3 (f t)),Dacc by auto.
 pose proof (eK t Ht) as E. unfold Kk in E. rewrite E. assert (Q: dW m1 m2 m3 dl (f t) (f t) = -(Uu (f t)+2*Dl dl (f t))). { unfold Base30.dW,Donnee30.Uu,Donnee30.Dl,tr. pose proof (rel_n _ (relf t Ht)) as N. assert (P: forall e, (e<3)%nat -> phi dl (ns e (f t))*(s1 e (f t)*s1 e (f t)+s2 e (f t)*s2 e (f t)) = /ns e (f t)+2*(dl*/ns e (f t)^2)). { intros e He. pose proof (N e He) as n0. replace (s1 e (f t)*s1 e (f t)+s2 e (f t)*s2 e (f t)) with (ns e (f t)*ns e (f t)) by (rewrite ns2; ring). unfold phi. field. lra. } rewrite !P by lia. ring. } rewrite Q. ring. Qed.
Lemma dSs t : A<t<B -> is_derive S t (2*Kk (f t)). Proof. intro Ht. destruct H as [_ [_ [_ [_ [_ [D _]]]]]]. now apply D. Qed.
Lemma csP t : Pp (f t)^2<=2*Kk (f t)*Rr (f t). Proof. unfold Pp,Kk,Rr. pose proof (cs_Dq (f t) (vt (f t))). replace ((-Dq (f t) (vt (f t)))^2) with (Dq (f t) (vt (f t))^2) by ring. lra. Qed.
Lemma R_debut : Rr (f 0) = n^2*(2*h). Proof. destruct H as [_ [_ [E0 _]]]. unfold Rr. rewrite (Kq_ext m1 m2 m3 _ _ (ext10_4 _ _ E0)),Kq_ech by auto. ring. Qed.
Lemma R_fin : Rr (f T) = n^2*(2*h). Proof. destruct H as [_ [_ [_ [E1 _]]]]. unfold Rr. rewrite (Kq_ext m1 m2 m3 _ _ (ext10_4 _ _ E1)),Kq_rot,Kq_ech by auto. ring. Qed.
Lemma K_debut : Kk (f 0)<=W 1 (ech n z1)+h. Proof. pose proof ABT as AB. destruct H as [_ [_ [E0 [_ [E _]]]]]. unfold Kk. rewrite E by lra. rewrite (W_ext m1 m2 m3 dl _ _ (ext10_4 _ _ E0)). apply Rplus_le_compat_r. apply W_mono; auto; try lra. apply rel_n,ech_rel; auto. lra. Qed.
(* avant l'instant ts ou P s'annule *)
Section D.
Variables (ts:R) (E:R->R) (ep:R). Hypotheses (Hts : 0<ts<T) (Pts : Pp (f ts) = 0) (DE : forall t, 0<=t<=T -> is_derive E t (Dl dl (f t))) (Eep : E T-E 0<=ep).
Lemma rg t : 0<=t<=T -> A<t<B. Proof. pose proof ABT. lra. Qed.
Lemma E_mono a b : 0<=a<=b -> b<=T -> 0<=E b-E a<=ep.
Proof. intros Ha Hb. assert (Q: forall x y, 0<=x<=y -> y<=T -> E x<=E y). { intros x y Hx Hy. apply (mono_d E (fun t => Dl dl (f t))). lra. intros; apply DE; lra. intros; apply D0,rg; lra. } pose proof (Q a b Ha Hb). pose proof (Q 0 a ltac:(lra) ltac:(lra)). pose proof (Q b T ltac:(lra) ltac:(lra)). lra. Qed.
Lemma P_bas t : 0<=t<=ts -> 2*h*(ts-t)<=Pp (f t).
Proof. intro Ht. pose proof (Outil26.acc (fun t => Pp (f t)) (fun t => -(Uu (f t)+2*h)) t ts (-(2*h)) ltac:(lra)) as Q. cbv beta in Q. rewrite Pts in Q. assert (0-Pp (f t)<=-(2*h)*(ts-t)); [|lra]. apply Q. intros s Hs; cbv beta. apply dPp,rg. lra. intros s Hs; cbv beta. pose proof (U0 s (rg s ltac:(lra))). lra. Qed.
Lemma P_pos t : 0<=t<ts -> 0<Pp (f t). Proof. intro Ht. pose proof (P_bas t ltac:(lra)). pose proof hp. assert (0<2*h*(ts-t)) by (apply pm3; lra). lra. Qed.
Lemma P_dec a b : 0<=a<=b -> b<=T -> Pp (f b)<=Pp (f a).
Proof. intros Ha Hb. pose proof hp. assert (Pp (f b)-Pp (f a)<=0*(b-a)); [|lra]. apply (Outil26.acc (fun t => Pp (f t)) (fun t => -(Uu (f t)+2*h))). lra. intros s Hs; cbv beta. apply dPp,rg. lra. intros s Hs; cbv beta. pose proof (U0 s (rg s ltac:(lra))). lra. Qed.
Lemma R_dec a b : 0<=a<=b -> b<=ts -> Rr (f b)<=Rr (f a).
Proof. intros Ha Hb. pose proof hp. assert (Rr (f b)-Rr (f a)<=0*(b-a)); [|lra]. apply (Outil26.acc (fun t => Rr (f t)) (fun t => -(2*Pp (f t)))). lra. intros s Hs; cbv beta. apply dRr,rg. lra. intros s Hs; cbv beta. pose proof (P_bas s ltac:(lra)). assert (0<=2*h*(ts-s)) by (apply pm3'; lra). lra. Qed.
Definition Cc t := S ts-S t.
Lemma C_dec a b : 0<=a<=b -> b<=T -> 2*h*(b-a)<=Cc a-Cc b.
Proof. intros Ha Hb. unfold Cc. assert (2*h*(b-a)<=S b-S a); [|lra]. apply (accb S (fun t => 2*Kk (f t))). lra. intros; apply dSs,rg; lra. intros s Hs; cbv beta. rewrite eK by (apply rg; lra). pose proof (U0 s (rg s ltac:(lra))). pose proof (D0 s (rg s ltac:(lra))). lra. Qed.
Lemma C_pos t : 0<=t<ts -> 0<Cc t. Proof. intro Ht. pose proof (C_dec t ts ltac:(lra) ltac:(lra)) as Q. unfold Cc at 2 in Q. pose proof hp. assert (0<2*h*(ts-t)) by (apply pm3; lra). lra. Qed.
Lemma P2_bas t : 0<=t<=ts -> 2*u0*(sqrt (Rr (f t))-sqrt (Rr (f ts)))<=Pp (f t)^2.
Proof. intro Ht. pose proof u00 as uu. pose proof hp as hp_. assert (Q: (Pp (f ts)*Pp (f ts)-2*u0*sqrt (Rr (f ts)))-(Pp (f t)*Pp (f t)-2*u0*sqrt (Rr (f t)))<=0*(ts-t)).
 { apply (Outil26.acc (fun t => Pp (f t)*Pp (f t)-2*u0*sqrt (Rr (f t))) (fun t => (-(Uu (f t)+2*h)*Pp (f t)+Pp (f t)*-(Uu (f t)+2*h))-2*u0*(-(2*Pp (f t))/(2*sqrt (Rr (f t)))))). lra.
   - intros s Hs; cbv beta. pose proof (rg s ltac:(lra)) as rs. apply dmo. apply dpr; now apply dPp. apply dsc. apply dsq. now apply dRr. now apply Rr0,relf.
   - intros s Hs; cbv beta. pose proof (rg s ltac:(lra)) as rs. pose proof (P_bas s ltac:(lra)) as p0. assert (p1: 0<=Pp (f s)) by (assert (0<=2*h*(ts-s)) by (apply pm3'; lra); lra). pose proof (sqrt_lt_R0 _ (Rr0 _ (relf s rs))) as r0. pose proof (U_R _ (relf s rs)) as ur. set (r := sqrt (Rr (f s))) in *. set (p := Pp (f s)) in *. set (u := Uu (f s)) in *.
     replace (-(u+2*h)*p+p*-(u+2*h)-2*u0*(-(2*p)/(2*r))) with (-(4*h*p)-2*p*(u*r-u0)/r) by (field; lra). assert (0<=2*h*p) by (apply pm3'; lra). assert (0<=2*p*(u*r-u0)/r) by (apply Rmult_le_pos; [apply pm3'; lra|apply Rlt_le,Rinv_0_lt_compat; lra]). lra. }
 rewrite Pts in Q. simpl. lra. Qed.
Lemma C_P t : 0<=t<=ts -> Cc t<=2*Pp (f t)+2*ep.
Proof. intro Ht. pose proof hp as hp_. assert (Q: 0*(ts-t)<=(Cc ts-2*Pp (f ts)+2*E ts)-(Cc t-2*Pp (f t)+2*E t)).
 { apply (accb (fun t => Cc t-2*Pp (f t)+2*E t) (fun t => (0-2*Kk (f t))-2*-(Uu (f t)+2*h)+2*Dl dl (f t))). lra.
   - intros s Hs; cbv beta. pose proof (rg s ltac:(lra)) as rs. apply dso. apply dmo. unfold Cc. apply dmo. apply dcst. now apply dSs. apply dsc. now apply dPp. apply dsc. apply DE. lra.
   - intros s Hs; cbv beta. rewrite eK by (apply rg; lra). lra. }
 rewrite Pts in Q. unfold Cc at 1 in Q. pose proof (E_mono t ts ltac:(lra) ltac:(lra)). lra. Qed.
(* P <= kappa C tant que le triangle est assez petit *)
Lemma P_C et ta : 0<=et -> 0<=ta<=ts -> (forall t, ta<=t<=ts -> h<=et*Uu (f t)) -> forall t, ta<=t<=ts -> Pp (f t)<=(1+et)/2*Cc t.
Proof. intros e0 Ha Hu t Ht. pose proof hp as hp_. assert (Q: 0*(ts-t)<=(Pp (f ts)-(1+et)/2*Cc ts)-(Pp (f t)-(1+et)/2*Cc t)).
 { apply (accb (fun t => Pp (f t)-(1+et)/2*Cc t) (fun t => -(Uu (f t)+2*h)-(1+et)/2*(0-2*Kk (f t)))). lra.
   - intros s Hs; cbv beta. pose proof (rg s ltac:(lra)) as rs. apply dmo. now apply dPp. apply dsc. unfold Cc. apply dmo. apply dcst. now apply dSs.
   - intros s Hs; cbv beta. rewrite eK by (apply rg; lra). pose proof (Hu s ltac:(lra)). pose proof (D0 s (rg s ltac:(lra))). assert (0<=et*Dl dl (f s)) by now apply Rmult_le_pos. assert (0<=et*h) by (apply Rmult_le_pos; lra). lra. }
 rewrite Pts in Q. unfold Cc at 1 in Q. lra. Qed.
Definition La t := ln (Pp (f t))-/4*ln (Rr (f t)).
Lemma dLa t : 0<=t<ts -> is_derive La t (-(Uu (f t)+2*h)/Pp (f t)-/4*(-(2*Pp (f t))/Rr (f t))).
Proof. intro Ht. pose proof (rg t ltac:(lra)) as rt. unfold La. apply dmo. apply dln. now apply dPp. now apply P_pos. apply dsc. apply dln. now apply dRr. now apply Rr0,relf. Qed.
(* le crochet : (2K - P^2/R)/P <= -2 La' + 2 D/P *)
Lemma cro t : 0<=t<ts -> 0<=(2*Kk (f t)-Pp (f t)^2/Rr (f t))/Pp (f t)<=-(2*(-(Uu (f t)+2*h)/Pp (f t)-/4*(-(2*Pp (f t))/Rr (f t))))+2*(Dl dl (f t)/Pp (f t)).
Proof. intro Ht. pose proof (rg t ltac:(lra)) as rt. pose proof (P_pos t Ht) as p0. pose proof (Rr0 _ (relf t rt)) as r0. pose proof (csP t) as c. pose proof (eK t rt) as e. pose proof hp as hp_. set (p := Pp (f t)) in *. set (r := Rr (f t)) in *. set (k := Kk (f t)) in *. set (u := Uu (f t)) in *. set (d := Dl dl (f t)) in *. split.
 - apply Rmult_le_pos; [|now apply Rlt_le,Rinv_0_lt_compat]. assert (p^2/r<=2*k); [|lra]. apply (Rmult_le_reg_r r); auto. replace (p^2/r*r) with (p^2) by (field; lra). exact c.
 - rewrite e. assert (Q: -(2*(-(u+2*h)/p-/4*(-(2*p)/r)))+2*(d/p)-(2*(u+d+h)-p^2/r)/p = 2*h/p) by (field; lra). assert (0<2*h/p) by (apply Rdiv_lt_0_compat; lra). lra. Qed.
End D.
End M.
End C.
