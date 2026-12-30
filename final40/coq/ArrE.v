(* Lecture d'un etat dans la carte SE : a = i racine(3) alpha, b = i racine(3) beta, puis b a*, b' a*, a a*. Dernier pas a temps libre. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Code6 Depart6 Vol6 Fam6 Lien6 Norm6 Forme6 Unic6 DepE.
Import ListNotations. Open Scope R_scope.
(* a1 a2 b1 b2 ; t : positions ou vitesses *)
Definition cX (t:bool) := if t then CU else CX. Definition cY (t:bool) := if t then CV else CY.
Definition LL (y:etat) (t:bool) (i:i4) : R := match i with
 | K1 => (y A2 (cX t)+y A3 (cX t)/2)-hs*y A3 (cY t) | K2 => (y A2 (cY t)+y A3 (cY t)/2)+hs*y A3 (cX t)
 | K3 => -(y A2 (cX t)+y A3 (cX t)/2)-hs*y A3 (cY t) | K4 => -(y A2 (cY t)+y A3 (cY t)/2)+hs*y A3 (cX t) end.
Definition bil (i:i5) (A B:bool->i4->R) : R := match i with
 | F1 => A false K1*B false K3+A false K2*B false K4 | F2 => A false K1*B false K4-A false K2*B false K3
 | F3 => A false K1*B true K3+A false K2*B true K4 | F4 => A false K1*B true K4-A false K2*B true K3
 | F5 => A false K1*B false K1+A false K2*B false K2 end.
Definition vrad (y:etat) := LL y false K1*LL y true K1+LL y false K2*LL y true K2.
Definition nat3 (b:bool) (y:etat) : etat := if b then pm 3 y else y.
Section Q.
Variables q1 q2 : BigZ.t.
Definition qf (i:i5) := match i with F3|F4 => q2 | _ => q1 end.
Definition arrE (b:bool) (y:etat) (i:i5) : R := IZR (zz (qf i))*bil i (LL (nat3 b y)) (LL (nat3 b y))/3-match i with F5 => 1 | _ => 0 end.
Definition darrE (b:bool) (y y' D:etat) (i:i5) : R := IZR (zz (qf i))*(bil i (LL (nat3 b D)) (LL (nat3 b y))+bil i (LL (nat3 b y')) (LL (nat3 b D)))/3.
Lemma LL_lin b y y' D1 D2 t1 t2 : (forall p c, y p c-y' p c = D1 p c*t1+D2 p c*t2) -> forall t i, LL (nat3 b y) t i = LL (nat3 b y') t i+(LL (nat3 b D1) t i*t1+LL (nat3 b D2) t i*t2).
Proof. intros H t i. assert (E: forall p c, y p c = y' p c+(D1 p c*t1+D2 p c*t2)) by (intros p c; pose proof (H p c); lra).
 destruct b,t,i; unfold nat3,LL,cX,cY,pm,ng; rewrite ?(E A3),?(E A2),?(E A1); field. Qed.
Lemma darrE_ok b y y' D1 D2 t1 t2 : (forall p c, y p c-y' p c = D1 p c*t1+D2 p c*t2) -> forall i, arrE b y i-arrE b y' i = darrE b y y' D1 i*t1+darrE b y y' D2 i*t2.
Proof. intros H i. pose proof (LL_lin b _ _ _ _ _ _ H) as E. unfold arrE,darrE. set (U := LL (nat3 b y)) in *. set (U' := LL (nat3 b y')) in *. set (V1 := LL (nat3 b D1)) in *. set (V2 := LL (nat3 b D2)) in *.
 destruct i; cbn [bil]; rewrite ?(E false K1),?(E false K2),?(E false K3),?(E false K4),?(E true K1),?(E true K2),?(E true K3),?(E true K4); field. Qed.
Section B.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc). Notation un := (un P).
Notation mul := (mul P Sc). Notation plus := (plus Sc). Notation moins := (moins Sc).
Variable hB:bo. Hypothesis HhB : inb hs hB.
Definition pmB (b:bool) (y:eb) : eb := if b then tab (fun p o => match p with A3 => y A1 o | A2 => match o with CG => y A2 o | _ => opp (y A2 o) end | A1 => y A3 o end) else y.
Lemma pmB_ok b y st : dans y st -> dans (nat3 b y) (pmB b st).
Proof. intro H. destruct b; auto. intros p o. cbn [nat3 pmB]. rewrite tab_ok. unfold pm,ng. destruct p,o; auto; try apply H; apply opp_ok; auto; apply H. Qed.
Definition LB (y:eb) : bool->i4->bo := let f t := let mx := plus (y A2 (cX t)) (demiB Sc (y A3 (cX t))) in let my := plus (y A2 (cY t)) (demiB Sc (y A3 (cY t))) in let hx := mul hB (y A3 (cX t)) in let hy := mul hB (y A3 (cY t)) in
 tab4 (fun i => match i with K1 => moins mx hy | K2 => plus my hx | K3 => moins (opp mx) hy | K4 => plus (opp my) hx end) in let p := f false in let v := f true in fun t => if t then v else p.
Lemma LB_ok y st t i : dans y st -> inb (LL y t i) (LB st t i).
Proof. intro H. assert (D: forall p c, inb (y p c/2) (demiB Sc (st p c))) by (intros; apply (demi_ok P Sc HS HP); apply H). assert (M: forall p c, inb (hs*y p c) (mul hB (st p c))) by (intros; apply mul_ok; auto; apply H).
 assert (S: forall o, inb (y A2 o+y A3 o/2) (plus (st A2 o) (demiB Sc (st A3 o)))) by (intro o; apply plus_ok; auto; apply H).
 unfold LB. cbv zeta. destruct t; rewrite tab4_ok; destruct i; cbn [LL]; (first [apply moins_ok|apply plus_ok]); auto; apply opp_ok; auto. Qed.
Definition bilB (i:i5) (A B:bool->i4->bo) : bo := match i with
 | F1 => plus (mul (A false K1) (B false K3)) (mul (A false K2) (B false K4)) | F2 => moins (mul (A false K1) (B false K4)) (mul (A false K2) (B false K3))
 | F3 => plus (mul (A false K1) (B true K3)) (mul (A false K2) (B true K4)) | F4 => moins (mul (A false K1) (B true K4)) (mul (A false K2) (B true K3))
 | F5 => plus (mul (A false K1) (B false K1)) (mul (A false K2) (B false K2)) end.
Lemma bilB_ok i A B A' B' : (forall t j, inb (A t j) (A' t j)) -> (forall t j, inb (B t j) (B' t j)) -> inb (bil i A B) (bilB i A' B').
Proof. intros. destruct i; cbn [bil bilB]; (first [apply moins_ok|apply plus_ok]); auto; apply mul_ok; auto. Qed.
Definition vradB (y:eb) := let l := LB y in plus (mul (l false K1) (l true K1)) (mul (l false K2) (l true K2)).
Lemma vradB_ok y st : dans y st -> inb (vrad y) (vradB st). Proof. intro H. unfold vrad,vradB. cbv zeta. apply plus_ok; auto; apply mul_ok; auto; now apply LB_ok. Qed.
Hypotheses (Q1:(0<=zz q1)%Z)(Q2:(0<=zz q2)%Z).
Lemma qf0 i : (0<=zz (qf i))%Z. Proof. destruct i; assumption. Qed.
Definition qm (i:i5) (B:bo) := lin Sc (qf i) 0 1 B 3.
Lemma qm_ok i x B : inb x B -> inb (IZR (zz (qf i))*x/3) (qm i B).
Proof. intro H. unfold qm. pose proof (lin_ok P Sc HS HP (qf i) 0 1 x B 3 (qf0 i) ltac:(bz; lia) ltac:(bz; lia) H) as q. revert q. bz. change (2^0)%Z with 1%Z. replace (IZR (zz (qf i))/1*(1*x)/3) with (IZR (zz (qf i))*x/3) by field. auto. Qed.
Definition arrEB (b:bool) (y:eb) : i5->bo := let l := LB (pmB b y) in tabF (fun i => match i with F5 => moins (qm F5 (bilB F5 l l)) (un1 P Sc) | _ => qm i (bilB i l l) end).
Lemma arrEB_ok b y st i : dans y st -> inb (arrE b y i) (arrEB b st i).
Proof. intro H. pose proof (pmB_ok b y st H) as H'. unfold arrEB,arrE. cbv zeta. assert (B: forall i, inb (IZR (zz (qf i))*bil i (LL (nat3 b y)) (LL (nat3 b y))/3) (qm i (bilB i (LB (pmB b st)) (LB (pmB b st))))) by (intro j; apply qm_ok,bilB_ok; intros; now apply LB_ok).
 destruct i; cbn [tabF]; rewrite ?Rminus_0_r; auto. apply moins_ok; auto. now apply un1_ok. Qed.
Definition darrEB (b:bool) (y D:eb) : i5->bo := let l := LB (pmB b y) in let d := LB (pmB b D) in tabF (fun i => qm i (plus (bilB i d l) (bilB i l d))).
Lemma darrEB_ok b y y' D st DB i : dans y st -> dans y' st -> dans D DB -> inb (darrE b y y' D i) (darrEB b st DB i).
Proof. intros H H' K. apply (pmB_ok b) in H. apply (pmB_ok b) in H'. apply (pmB_ok b) in K. unfold darrEB,darrE. cbv zeta. assert (B: forall i, inb (IZR (zz (qf i))*(bil i (LL (nat3 b D)) (LL (nat3 b y))+bil i (LL (nat3 b y')) (LL (nat3 b D)))/3) (qm i (plus (bilB i (LB (pmB b DB)) (LB (pmB b st))) (bilB i (LB (pmB b st)) (LB (pmB b DB)))))).
 { intro j. apply qm_ok,plus_ok; auto; apply bilB_ok; intros; now apply LB_ok. } destruct i; cbn [tabF]; apply B. Qed.
(* borne grossiere sur un etat *)
Definition fB (T:eb) : etat := fun p c => Rabs ((IZR (Z.abs (zz (bm (T p c))))+IZR (zz (be (T p c))))/un).
Definition MB (T:eb) : R := s15 (fB T).
Lemma MB0 T : 0<=MB T. Proof. pose proof (s15_un (fB T) A3 CX ltac:(intros; apply Rabs_pos)) as q. pose proof (Rabs_pos ((IZR (Z.abs (zz (bm (T A3 CX))))+IZR (zz (be (T A3 CX))))/un)). unfold MB. unfold fB in q at 1. lra. Qed.
Lemma MB_ok y T : dans y T -> forall p c, Rabs (y p c)<=MB T.
Proof. intros H p c. pose proof (un0 P HP) as U. eapply Rle_trans; [|apply (s15_un (fB T) p c); intros; apply Rabs_pos]. unfold fB.
 destruct (H p c) as [h1 _]. apply Rmult_le_reg_r with un; auto. eapply Rle_trans; [|apply Rmult_le_compat_r; [lra|apply Rle_abs]]. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. rewrite <- (Rabs_right un) at 1 by lra. rewrite <- Rabs_mult,abs_IZR.
 replace (y p c*un) with ((y p c*un-IZR (zz (bm (T p c))))+IZR (zz (bm (T p c)))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
End B.
End Q.
