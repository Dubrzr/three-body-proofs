(* Resultat XXXV. Regarder la meme chaine de vols depuis un autre vol revient a tourner la figure et a echanger les noms : les distances et la vitesse ne changent pas. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10 Voisin38 Local38 Arret38.
Import ListNotations. Open Scope R_scope.
Lemma Cin_rot c s y : c^2+s^2 = 1 -> Cin (rot c s y) = Cin y.
Proof. intro E. unfold Cin,rot. transitivity ((c^2+s^2)*(y A3 CU^2+y A3 CV^2+(y A2 CU^2+y A2 CV^2)+(y A1 CU^2+y A1 CV^2))/6). unfold Rdiv. ring. rewrite E. unfold Rdiv. ring. Qed.
Lemma Cin_pm k y : Cin (pm k y) = Cin y. Proof. destruct k as [|[|[|[|k]]]]; auto; unfold Cin,pm,ng,Rdiv; ring. Qed.
Lemma Cin_act ks y : Cin (act ks y) = Cin y. Proof. induction ks as [|k r IH]; cbn [act]; auto. now rewrite Cin_pm. Qed.
Lemma nul_Cin y : nul y <-> Cin y = 0.
Proof. split. intro H. destruct (H A3) as [a b]. destruct (H A2) as [c d]. destruct (H A1) as [e f]. unfold Cin. rewrite a,b,c,d,e,f. unfold Rdiv. ring. intro H. apply Cin_nul. lra. Qed.
Lemma surv_rot c s k C y : c^2+s^2 = 1 -> surv k C (rot c s y) <-> surv k C y. Proof. intro E. unfold surv. rewrite Cin_rot by auto. reflexivity. Qed.
Lemma surv_pm m k C y : surv k C (pm m y) <-> surv k C y.
Proof. unfold surv. rewrite Cin_pm. split; intros [a b]; split; auto; intro p; pose proof (b A3) as b3; pose proof (b A2) as b2; pose proof (b A1) as b1; destruct m as [|[|[|[|m]]]]; destruct p; cbn [pm ng] in *; auto. Qed.
Lemma surv_act ks k C y : surv k C (act ks y) <-> surv k C y. Proof. induction ks as [|m r IH]; cbn [act]. reflexivity. now rewrite surv_pm. Qed.
Lemma nul_ra c s ks y : c^2+s^2 = 1 -> nul (rot c s (act ks y)) <-> nul y. Proof. intro E. now rewrite !nul_Cin,Cin_rot,Cin_act. Qed.
Lemma sol_act ks f A B : sol 1 f A B -> sol 1 (fun t => act ks (f t)) A B. Proof. intro H. induction ks as [|k r IH]; cbn [act]; auto. now apply (sol_pm k (fun t => act r (f t))). Qed.
Lemma uni_glob f g : (forall A B, sol 1 f A B) -> (forall A B, sol 1 g A B) -> f 0 = g 0 -> forall t, f t = g t.
Proof. intros F G E t. set (B := Rabs t+1). apply (unicite f g (-B) B 0 (F _ _) (G _ _)); auto; unfold B; pose proof (Rabs_pos t); pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra. Qed.
Lemma sol_tr f a : (forall A B, sol 1 f A B) -> forall A B, sol 1 (fun t => f (t+a)) A B.
Proof. intros F A B. pose proof (sol_dec 1 f (A+a) (B+a) (-a) (F _ _)) as H. replace (A+a+-a) with A in H by ring. replace (B+a+-a) with B in H by ring. intros t Ht. specialize (H t Ht). assert (E: (fun t => f (t- -a)) = (fun t => f (t+a))) by (apply functional_extensionality; intro x; f_equal; ring). rewrite E in H. replace (t- -a) with (t+a) in H by ring. exact H. Qed.
Definition dec {X:Type} (n:Z) (F:Z->X) : Z->X := fun l => F (l+n)%Z.
Lemma dec_dec {X:Type} n m (F:Z->X) : dec n (dec m F) = dec (n+m) F. Proof. apply functional_extensionality. intro l. unfold dec. f_equal. lia. Qed.
Lemma dec_0 {X:Type} (F:Z->X) : dec 0 F = F. Proof. apply functional_extensionality. intro l. unfold dec. f_equal. lia. Qed.
Section S.
Variables (tm:R)(K:Z->nat)(W:Z->v4)(T:Z->R). Hypothesis t0m : 0<tm. Hypothesis HV : forall l, vol tm (K l) (W l) (W (l+1)%Z) (T l).
Lemma vols_dec n l : vol tm (dec n K l) (dec n W l) (dec n W (l+1)%Z) (dec n T l).
Proof. unfold dec. replace (l+1+n)%Z with (l+n+1)%Z by lia. apply HV. Qed.
Lemma tz_dec n l : tz (dec n T) l = tz T (l+n)%Z-tz T n.
Proof. revert l. apply Zind2. rewrite tz0,Z.add_0_l. ring. intro l. rewrite tz_S. replace (l+1+n)%Z with (l+n+1)%Z by lia. rewrite tz_S. unfold dec. split; intro; lra. Qed.
Lemma colle (n:nat) : exists c s ks, c^2+s^2 = 1 /\ forall t, Q W T (t+tz T (Z.of_nat n)) = rot c s (act ks (Q (dec (Z.of_nat n) W) (dec (Z.of_nat n) T) t)).
Proof. destruct (Q_ok tm K W T t0m HV) as [S1 [_ [_ [E _]]]]. destruct (E n) as [c [s [cs En]]]. exists c,s,(deb6 (kf K) n). split; auto.
 destruct (Q_ok tm _ _ _ t0m (vols_dec (Z.of_nat n))) as [S2 [E0 _]]. apply uni_glob. now apply sol_tr. intros A B. apply (sol_rot 1 c s (fun t => act (deb6 (kf K) n) (Q (dec (Z.of_nat n) W) (dec (Z.of_nat n) T) t)) A B cs). apply sol_act. apply S2.
 rewrite Rplus_0_l,tz_pos,En,E0,Pm_act. unfold dec. now rewrite Z.add_0_l. Qed.
End S.
Section S2.
Variables (tm:R)(K:Z->nat)(W:Z->v4)(T:Z->R). Hypothesis t0m : 0<tm. Hypothesis HV : forall l, vol tm (K l) (W l) (W (l+1)%Z) (T l).
(* le mouvement vu depuis le vol n, n quelconque *)
Theorem vu_de (P:etat->Prop) n : (forall c s ks y, c^2+s^2 = 1 -> P (rot c s (act ks y)) <-> P y) -> forall t, P (Q (dec n W) (dec n T) t) <-> P (Q W T (t+tz T n)).
Proof. intros HP t. destruct (Z_le_dec 0 n) as [H|H].
 - destruct (colle tm K W T t0m HV (Z.to_nat n)) as [c [s [ks [cs E]]]]. rewrite Z2Nat.id in E by lia. rewrite E. symmetry. now apply HP.
 - destruct (colle tm _ _ _ t0m (vols_dec tm K W T HV n) (Z.to_nat (-n))) as [c [s [ks [cs E]]]]. rewrite Z2Nat.id in E by lia. rewrite !dec_dec in E. replace (-n+n)%Z with 0%Z in E by lia. rewrite !dec_0 in E.
   assert (Z0: tz (dec n T) (-n)%Z = -tz T n) by (rewrite tz_dec; replace (-n+n)%Z with 0%Z by lia; rewrite tz0; ring). rewrite Z0 in E. specialize (E (t+tz T n)). replace (t+tz T n+-tz T n) with t in E by ring. rewrite E. now apply HP. Qed.
Lemma surv_dec n k C t : surv k C (Q (dec n W) (dec n T) t) <-> surv k C (Q W T (t+tz T n)). Proof. apply (vu_de (surv k C)). intros c s ks y cs. rewrite surv_rot by auto. apply surv_act. Qed.
Lemma nul_dec n t : nul (Q (dec n W) (dec n T) t) <-> nul (Q W T (t+tz T n)). Proof. apply (vu_de nul). intros c s ks y cs. now apply nul_ra. Qed.
End S2.
