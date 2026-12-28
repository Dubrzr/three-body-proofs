(* Enchainement des pas : si l'arbre est accepte, la solution regularisee partie de tout point de la case atteint un etat ou le critere Q est vrai. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Red Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe Depart Bloc7 Evt Trans Exist PasL. Import ListNotations. Open Scope R_scope.
Definition Fi_ (Q:vec->Prop) (x:vec) := exists f A B T, depuis x f A B /\ 0<=T<B /\ Q (f T).
Definition stable (Q:vec->Prop) := forall x y, eq9 x y -> Q x -> Q y.
Lemma Fi_eq Q x y : eq9 x y -> Fi_ Q x -> Fi_ Q y.
Proof. intros H [f [A [B [T [[a [b [S E]]] R]]]]]. exists f,A,B,T. split; auto. split; [auto|split; [auto|split; [auto|]]]. intros i Hi. rewrite E by auto. now apply H. Qed.
Lemma Fi_flot Q x f A B t : stable Q -> depuis x f A B -> 0<=t<B -> Fi_ Q (f t) -> Fi_ Q x.
Proof. intros SQ [a [b [S E]]] Ht [g [A' [B' [T [D [HT R]]]]]]. destruct (colleT f A B t g A' B' S a Ht D) as [h [Sh [H1 H2]]]. exists h,A,(t+B'),(t+T). destruct D as [a' [b' _]]. split; [|split]. { split; [exact a|split; [lra|split; [exact Sh|]]]. rewrite H1 by lra. exact E. } lra. apply (SQ (g T)); auto. intros i Hi. symmetry. apply H2; auto. Qed.
Lemma Fi_ph (ka:nat->R) (c e6 e7:R) (Q Q':vec->Prop) x : 0<c -> (forall y, y 6%nat = e6 -> y 7%nat = e7 -> forall i, (i<9)%nat -> F (ph ka (fun i => i) y) i = ka i*F y i/c) ->
 (forall y, y 6%nat = e6 -> y 7%nat = e7 -> Q y -> Q' (ph ka (fun i => i) y)) -> x 6%nat = e6 -> x 7%nat = e7 -> Fi_ Q x -> Fi_ Q' (ph ka (fun i => i) x).
Proof. intros c0 HF HQ X6 X7 [f [A [B [T [D [HT R]]]]]]. exists (fun t => ph ka (fun i => i) (f (t/c))),(c*A),(c*B),(c*T). split. apply (ph_dep ka (fun i => i) c e6 e7); auto. split. nra. replace (c*T/c) with T by (field; lra). destruct D as [a [b [S E]]].
 apply HQ; auto. rewrite (par_cst f A B S T 0 6%nat) by (lra || lia). now rewrite E by lia. rewrite (par_cst f A B S T 0 7%nat) by (lra || lia). now rewrite E by lia. Qed.
Lemma Fi_Sl Q l x : stable Q -> 0<l -> (forall y, Q (Sl l y) -> Q y) -> Fi_ Q (Sl l x) -> Fi_ Q x.
Proof. intros SQ L HQ H. assert (Li: 0</l) by (now apply Rinv_0_lt_compat). assert (I: forall y, eq9 (ph (kS (/l)) (fun i => i) (Sl l y)) y). { intros y i Hi. rewrite ph_Sl by auto. cas i 9%nat; try lia; cbn [Sl]; try reflexivity; field; lra. }
 apply (Fi_eq _ (ph (kS (/l)) (fun i => i) (Sl l x))). apply I. apply (Fi_ph (kS (/l)) (/(/l)^3) (x 6%nat) (x 7%nat) Q Q); auto.
 - apply Rinv_0_lt_compat. now apply pow_lt. - intros. apply Fkap; auto. lra.
 - intros y _ _ Qy. apply HQ. apply (SQ y); auto. intros i Hi. cas i 9%nat; try lia; unfold ph; cbn [Sl kS]; field; lra. Qed.
Lemma localL (x:vec) : exists h, 0<h /\ exists f, solB f (-h) h /\ eq9 (f 0) x.
Proof. set (M := som 9 (fun i => Rabs (x i))). assert (HM: 0<=M) by (apply som_pos; intros; apply Rabs_pos). destruct (existe M HM) as [h [h0 H]]. exists h. split; auto. apply H. intros i Hi. unfold M. apply (som_un 9 (fun i => Rabs (x i))); auto. intros; apply Rabs_pos. Qed.
Section Vf. Context {n:nat}.
Fixpoint verifL (fi:etat n->bool) (a:arbre n) (s:etat n) : bool := match a with
 | Pa c a => match pasL s c with Some s => verifL fi a s | None => false end
 | Co i g h => verifL fi g (coupe i false s) && verifL fi h (coupe i true s)
 | Fi => fi s | Bl => false end.
Section Vo.
Variables (V T:R)(fi:etat n->bool)(Q:vec->Prop). Hypotheses (V0:0<V)(T0:0<T)(SQ:stable Q)(QS:forall l y, 0<l -> Q (Sl l y) -> Q y).
(* les variables symetriques *)
Definition kRL (i:nat) : R := match i with 0 => 1%R | 1 => V | 2 => V | 3 => 1%R | 4 => (V*T)%R | 5 => T | 6 => (/(V*V))%R | 7 => (/(T*T))%R | _ => (/V^2)%R end%nat.
Lemma ph_RL y : y 6%nat = V*V -> y 7%nat = T*T -> eq9 (ph kRL (fun i => i) y) (Red V T y).
Proof. intros E6 E7 i Hi. unfold ph. cas i 9%nat; try lia; cbn [kRL Red]; rewrite ?E6,?E7; try ring; try (field; lra). Qed.
Lemma F_RL y : y 6%nat = V*V -> y 7%nat = T*T -> forall i, (i<9)%nat -> F (ph kRL (fun i => i) y) i = kRL i*F y i/V.
Proof. intros E6 E7 i Hi. rewrite (F_ext _ (Red V T y)) by (intros; now apply ph_RL). rewrite F_Red; auto; try lra. cas i 9%nat; try lia; cbn [kRL mo]; try (field; lra); rewrite F_par by lia; field; lra. Qed.
Lemma Red_SlL l x : l<>0 -> eq9 (Red V T (Sl l x)) (Sl l (Red V T x)).
Proof. intros L i Hi. cas i 9%nat; try lia; cbn [Red Sl]; try reflexivity; try ring. field. split; lra. Qed.
Hypothesis Hfi : forall X s x, (forall i, Rabs (X i)<=1) -> formeE s -> point X s x -> x 6%nat = V*V -> x 7%nat = T*T -> fi s = true -> Q (Red V T x).
Theorem verifL_ok a : forall s X x, (forall i, Rabs (X i)<=1) -> formeE s -> point X s x -> x 6%nat = V*V -> x 7%nat = T*T -> verifL fi a s = true -> Fi_ Q (Red V T x).
Proof. induction a as [k a IH|i g IHg h IHh| |]; intros s X x HX F Px E6 E7 E; cbn [verifL] in E.
 - destruct (pasL s k) as [s'|] eqn:Es; [|discriminate]. destruct (pasL_ok X HX s k s' x F Px Es) as [F' [_ [f [B [t [Ht [Sf [F0 Px']]]]]]]]. assert (P2: 0<2^ck k) by (apply pow_lt; lra).
   assert (e6: f t 6%nat = V*V) by (rewrite (par_cst f (-B) B Sf t 0 6%nat) by (lra || lia); rewrite F0 by lia; auto). assert (e7: f t 7%nat = T*T) by (rewrite (par_cst f (-B) B Sf t 0 7%nat) by (lra || lia); rewrite F0 by lia; auto).
   assert (R1: Fi_ Q (Red V T (f t))). { apply (Fi_Sl Q (2^ck k)); [exact SQ|exact P2|intros y; now apply QS|]. apply (Fi_eq Q _ _ (Red_SlL (2^ck k) (f t) ltac:(lra))). apply (IH s' X); auto. }
   assert (D: depuis x f (-B) B) by (split; [lra|split; [lra|split; auto]]). pose proof (ph_dep kRL (fun i => i) V (V*V) (T*T) V0 (fun i H => H) F_RL x f (-B) B E6 E7 D) as D'.
   apply (Fi_eq Q (ph kRL (fun i => i) x)). now apply ph_RL. apply (Fi_flot Q _ _ _ _ (V*t) SQ D'). split; nra. cbv beta. replace (V*t/V) with t by (field; lra). apply (Fi_eq Q (Red V T (f t))); auto. intros j Hj. symmetry. now apply ph_RL.
 - apply andb_true_iff in E as [Eg Eh]. destruct (moities X i HX) as [b [Y [HY EX]]]. rewrite EX in Px. destruct (coupe_ok Y HY i b s x F Px) as [F' [Px' _]]. destruct b; [apply (IHh (coupe i true s) Y)|apply (IHg (coupe i false s) Y)]; auto.
 - destruct (localL (Red V T x)) as [h [h0 [f [Sf Ef]]]]. exists f,(-h),h,0. split. split; [lra|split; [lra|split; auto]]. split. lra. apply (SQ (Red V T x)). intros j Hj. symmetry. now apply Ef. now apply (Hfi X s).
 - discriminate. Qed.
End Vo. End Vf.
