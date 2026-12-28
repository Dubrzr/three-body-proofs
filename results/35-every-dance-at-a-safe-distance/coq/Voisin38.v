(* Resultat XXXV. Un vol sans arret reste loin de l'arret et loin de toute collision, et c'est vrai avec les memes marges pour tous les vols qui partent d'un etat voisin. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10 Proche38.
Import ListNotations. Open Scope R_scope.
(* ---- l'etat au depart depend continument de ses quatre coordonnees ---- *)
Definition Fv (w:v4) (P:v4->Prop) : Prop := exists e, 0<e /\ forall w1:v4, (forall i, Rabs (w1 i-w i)<e) -> P w1.
Global Instance Fv_f w : Filter (Fv w).
Proof. constructor. - exists 1. split. lra. auto.
 - intros P Q [a [a0 Ha]] [b [b0 Hb]]. exists (Rmin a b). split. now apply Rmin_pos. intros w1 H. split. apply Ha. intro i. eapply Rlt_le_trans. apply H. apply Rmin_l. apply Hb. intro i. eapply Rlt_le_trans. apply H. apply Rmin_r.
 - intros P Q H [a [a0 Ha]]. exists a. split; auto. Qed.
Section L.
Variable w:v4.
Notation lim f a := (filterlim f (Fv w) (locally (a:R))).
Lemma l_pr i : lim (fun u:v4 => u i) (w i).
Proof. intros P [d Hd]. exists d. split. apply d. intros w1 H. apply Hd. apply H. Qed.
Lemma l_c a : lim (fun _ => a) a. Proof. apply filterlim_const. Qed.
Lemma l_comp f a (h:R->R) : lim f a -> continuous h a -> lim (fun u => h (f u)) (h a). Proof. intros H K. eapply filterlim_comp. exact H. exact K. Qed.
Lemma l_plus f g a b : lim f a -> lim g b -> lim (fun u => f u+g u) (a+b). Proof. intros H K. apply (filterlim_comp_2 (G:=locally a) (H:=locally b)); auto. apply (filterlim_plus (V:=R_NormedModule)). Qed.
Lemma l_mult f g a b : lim f a -> lim g b -> lim (fun u => f u*g u) (a*b). Proof. intros H K. apply (filterlim_comp_2 (G:=locally a) (H:=locally b)); auto. apply (filterlim_mult (K:=R_AbsRing)). Qed.
Lemma l_opp f a : lim f a -> lim (fun u => -f u) (-a). Proof. intro H. apply (l_comp f a Ropp H). apply (ex_derive_continuous Ropp). auto_derive. exact I. Qed.
Lemma l_minus f g a b : lim f a -> lim g b -> lim (fun u => f u-g u) (a-b). Proof. intros H K. apply l_plus; auto. now apply l_opp. Qed.
Lemma l_inv f a : a<>0 -> lim f a -> lim (fun u => /f u) (/a). Proof. intros N H. apply (l_comp f a Rinv H). apply (ex_derive_continuous Rinv). auto_derive. exact N. Qed.
Lemma l_sqrt f a : lim f a -> lim (fun u => sqrt (f u)) (sqrt a). Proof. intro H. apply (l_comp f a sqrt H). apply continuous_sqrt. Qed.
Hypothesis S : sain w.
Lemma nz : w K1<>0 /\ w K2<>0 /\ /w K1+/w K2<>0 /\ dD (/w K1) (/w K2)<>0.
Proof. destruct S as [a [b _]]. pose proof (Rinv_0_lt_compat _ a). pose proof (Rinv_0_lt_compat _ b). pose proof (dD0 _ _ H H0). repeat split; lra. Qed.
Ltac li := cbv beta; lazymatch goal with
 | |- filterlim (fun u => u ?i) _ _ => apply (l_pr i)
 | |- filterlim (fun u => @?f u+ @?g u) _ (locally (?a+?b)) => apply (l_plus f g a b); [li|li]
 | |- filterlim (fun u => @?f u- @?g u) _ (locally (?a-?b)) => apply (l_minus f g a b); [li|li]
 | |- filterlim (fun u => @?f u* @?g u) _ (locally (?a*?b)) => apply (l_mult f g a b); [li|li]
 | |- filterlim (fun u => - @?f u) _ (locally (-?a)) => apply (l_opp f a); li
 | |- filterlim (fun u => / @?f u) _ (locally (/?a)) => first [apply (l_c (/a))|apply (l_inv f a); [first [exact (proj1 nz)|exact (proj1 (proj2 nz))|exact (proj1 (proj2 (proj2 nz)))|exact (proj2 (proj2 (proj2 nz)))]|li]]
 | |- filterlim (fun u => sqrt (@?f u)) _ (locally (sqrt ?a)) => apply (l_sqrt f a); li
 | |- filterlim (fun u => ?c) _ _ => apply (l_c c) end.
Lemma l_dD : lim (fun u => /dD (/u K1) (/u K2)) (/dD (/w K1) (/w K2)).
Proof. apply (l_inv (fun u => dD (/u K1) (/u K2))). apply nz. unfold dD. li. Qed.
Lemma l_nu : lim nu6 (nu6 w).
Proof. unfold nu6,g12,ra,rb,Rdiv. li. Qed.
Lemma l_cc : lim cc (cc w).
Proof. unfold cc. apply (l_sqrt gam). unfold gam. apply (l_mult nu6 (fun u => /dD (/u K1) (/u K2))). apply l_nu. apply l_dD. Qed.
Lemma S6_c p o : lim (fun u => S6 u p o) (S6 w p o).
Proof. pose proof l_cc as C. destruct p,o; cbn [S6]; unfold g12,ra,rb; try li.
 - apply (l_mult cc (fun u => /u K1+(/u K2+/u K2))); auto. li.
 - apply (l_minus (fun u => cc u*(/u K1+/u K1+/u K2)) (fun u => cc u*(/u K1+(/u K2+/u K2)))); [apply (l_mult cc (fun u => /u K1+/u K1+/u K2))|apply (l_mult cc (fun u => /u K1+(/u K2+/u K2)))]; auto; li.
 - apply (l_mult cc (fun u => /u K1+/u K1+/u K2)); auto. li. Qed.
Lemma S6_proche e : 0<e -> exists d, 0<d /\ forall w1, (forall i, Rabs (w1 i-w i)<d) -> forall p o, Rabs (S6 w1 p o-S6 w p o)<e.
Proof. intro He. assert (H: forall p o, Fv w (fun u => Rabs (S6 u p o-S6 w p o)<e)) by (intros p o; apply (S6_c p o (fun y => Rabs (y-S6 w p o)<e)); exists (mkposreal e He); intros y Hy; exact Hy).
 assert (G: Fv w (fun u => forall p o, Rabs (S6 u p o-S6 w p o)<e)). { apply (filter_imp (fun u => (((Rabs (S6 u A3 CX-S6 w A3 CX)<e /\ Rabs (S6 u A3 CY-S6 w A3 CY)<e) /\ (Rabs (S6 u A3 CU-S6 w A3 CU)<e /\ Rabs (S6 u A3 CV-S6 w A3 CV)<e /\ Rabs (S6 u A3 CG-S6 w A3 CG)<e))) /\
   (((Rabs (S6 u A2 CX-S6 w A2 CX)<e /\ Rabs (S6 u A2 CY-S6 w A2 CY)<e) /\ (Rabs (S6 u A2 CU-S6 w A2 CU)<e /\ Rabs (S6 u A2 CV-S6 w A2 CV)<e /\ Rabs (S6 u A2 CG-S6 w A2 CG)<e))) /\
   (((Rabs (S6 u A1 CX-S6 w A1 CX)<e /\ Rabs (S6 u A1 CY-S6 w A1 CY)<e) /\ (Rabs (S6 u A1 CU-S6 w A1 CU)<e /\ Rabs (S6 u A1 CV-S6 w A1 CV)<e /\ Rabs (S6 u A1 CG-S6 w A1 CG)<e))))).
   intros u Q [| |] [| | | |]; tauto. repeat apply filter_and; apply H. }
 destruct G as [d [d0 Hd]]. exists d. auto. Qed.
End L.
(* ---- energie cinetique ---- *)
Definition Cin (y:etat) := (y A3 CU^2+y A3 CV^2+(y A2 CU^2+y A2 CV^2)+(y A1 CU^2+y A1 CV^2))/6.
Lemma Cin0 y : 0<=Cin y. Proof. unfold Cin. pose proof (pow2_ge_0 (y A3 CU)). pose proof (pow2_ge_0 (y A3 CV)). pose proof (pow2_ge_0 (y A2 CU)). pose proof (pow2_ge_0 (y A2 CV)). pose proof (pow2_ge_0 (y A1 CU)). pose proof (pow2_ge_0 (y A1 CV)). lra. Qed.
Lemma sq0 x : x^2<=0 -> x = 0. Proof. intro H. pose proof (pow2_ge_0 x). assert (E: x*x = 0) by nra. apply Rmult_integral in E. tauto. Qed.
Lemma Cin_nul y : Cin y<=0 -> nul y.
Proof. unfold Cin. intro H. pose proof (pow2_ge_0 (y A3 CU)). pose proof (pow2_ge_0 (y A3 CV)). pose proof (pow2_ge_0 (y A2 CU)). pose proof (pow2_ge_0 (y A2 CV)). pose proof (pow2_ge_0 (y A1 CU)). pose proof (pow2_ge_0 (y A1 CV)). intros [| |]; split; apply sq0; lra. Qed.
Definition sur (k C:R) (y:etat) := k<=Cin y /\ forall p c, Rabs (y p c)<=C.
Lemma carre_d x y C e : Rabs x<=C -> Rabs (y-x)<=e -> e<=1 -> 0<=C -> Rabs (y^2-x^2)<=e*(2*C+1).
Proof. intros Hx Hy He HC. replace (y^2-x^2) with ((y-x)*((y-x)+2*x)) by ring. rewrite Rabs_mult. assert (0<=e) by (eapply Rle_trans; [apply Rabs_pos|exact Hy]). apply Rmult_le_compat; auto using Rabs_pos. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult,(Rabs_right 2) by lra. lra. Qed.
Lemma prod_d a b a' b' C e : Rabs a<=C -> Rabs b<=C -> Rabs (a'-a)<=e -> Rabs (b'-b)<=e -> e<=1 -> 0<=C -> Rabs (a'*b'-a*b)<=e*(2*C+1).
Proof. intros Ha Hb Da Db He HC. assert (e0: 0<=e) by (eapply Rle_trans; [apply Rabs_pos|exact Da]). replace (a'*b'-a*b) with ((a'-a)*(b'-b)+(a'-a)*b+a*(b'-b)) by ring. eapply Rle_trans; [apply Rabs_triang|]. eapply Rle_trans; [apply Rplus_le_compat_r,Rabs_triang|]. rewrite !Rabs_mult.
 assert (Rabs (a'-a)*Rabs (b'-b)<=e*1) by (apply Rmult_le_compat; auto using Rabs_pos; lra). assert (Rabs (a'-a)*Rabs b<=e*C) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs a*Rabs (b'-b)<=C*e) by (apply Rmult_le_compat; auto using Rabs_pos). lra. Qed.
Lemma Cin_d y y' C e : (forall p c, Rabs (y p c)<=C) -> (forall p c, Rabs (y' p c-y p c)<=e) -> e<=1 -> 0<=C -> Rabs (Cin y'-Cin y)<=e*(2*C+1).
Proof. intros H D He HC. pose proof (fun p c => carre_d (y p c) (y' p c) C e (H p c) (D p c) He HC) as Q. unfold Cin. pose proof (Q A3 CU) as q1. pose proof (Q A3 CV) as q2. pose proof (Q A2 CU) as q3. pose proof (Q A2 CV) as q4. pose proof (Q A1 CU) as q5. pose proof (Q A1 CV) as q6. apply Rabs_le_between in q1,q2,q3,q4,q5,q6. apply Rabs_le. split; lra. Qed.
Lemma aire_d y y' C e : (forall p c, Rabs (y p c)<=C) -> (forall p c, Rabs (y' p c-y p c)<=e) -> e<=1 -> 0<=C -> Rabs (aire y'-aire y)<=2*(e*(2*C+1)).
Proof. intros H D He HC. unfold aire. pose proof (prod_d (y A3 CX) (y A2 CY) (y' A3 CX) (y' A2 CY) C e ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) He HC) as q1. pose proof (prod_d (y A3 CY) (y A2 CX) (y' A3 CY) (y' A2 CX) C e ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) He HC) as q2. apply Rabs_le_between in q1,q2. apply Rabs_le. split; lra. Qed.
