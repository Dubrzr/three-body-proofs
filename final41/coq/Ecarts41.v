(* Resultat XLI. L'inegalite, pour une seule exponentielle : la somme sur les corps est au moins celle d'un polygone regulier. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Expo41. Open Scope R_scope.
Fixpoint som (u:nat->R) (n:nat) : R := match n with O => 0 | S k => som u k+u k end.
Lemma som_ext u v n : (forall k, (k<n)%nat -> u k = v k) -> som u n = som v n.
Proof. induction n; intro H; simpl; auto. rewrite IHn, H; auto. Qed.
Lemma som_plus u v n : som (fun k=>u k+v k) n = som u n+som v n. Proof. induction n; simpl; lra. Qed.
Lemma som_scal c u n : som (fun k=>c*u k) n = c*som u n. Proof. induction n; simpl. ring. rewrite IHn. ring. Qed.
Lemma som_le u v n : (forall k, (k<n)%nat -> u k<=v k) -> som u n<=som v n.
Proof. induction n; intro H; simpl. lra. pose proof (H n ltac:(lia)). pose proof (IHn ltac:(auto)). lra. Qed.
Lemma som_abs u n : Rabs (som u n)<=som (fun k=>Rabs (u k)) n.
Proof. induction n; simpl. rewrite Rabs_R0. lra. eapply Rle_trans. apply Rabs_triang. lra. Qed.
Section S.
Variables (P m:nat->R)(j:nat). Let d k := P (S k)-P k.
Hypothesis P0 : P O = 0. Hypothesis Hd : forall k, (k<=j)%nat -> P k<P (S k).
Hypothesis Hm : forall k, (k<j)%nat -> P (S k)-P k<=m (S k) /\ P (S (S k))-P (S k)<=m (S k).
Section Un.
Variable s:R. Hypothesis s0 : 0<s.
Lemma dp k : (k<=j)%nat -> 0<s*d k. Proof. intro H. apply Rmult_lt_0_compat; auto. unfold d. pose proof (Hd k H). lra. Qed.
Lemma sm k : (k<j)%nat -> s*d k<=s*m (S k) /\ s*d (S k)<=s*m (S k).
Proof. intro H. destruct (Hm k H). unfold d. split; apply Rmult_le_compat_l; lra. Qed.
Lemma droite i : (i<=j)%nat -> let A := s*som (fun k=>m (S k)*exp (-(s*P (S k)))) i in let B := exp (-(s*P 1%nat))*psi (s*d O)-exp (-(s*P (S i)))*psi (s*d i) in
 B<A \/ B<=A /\ forall k, (k<i)%nat -> d (S k) = d k.
Proof. induction i as [|i IH]; intro H; cbv zeta in *; simpl som. right. split. replace (S 0) with 1%nat by lia. lra. intros; lia.
 pose proof (IH ltac:(lia)) as I. set (S0:=som _ i) in *. destruct (sm i ltac:(lia)) as [h1 h2]. pose proof (dp i ltac:(lia)) as d1. pose proof (dp (S i) H) as d2. pose proof (exp_pos (-(s*P (S i)))) as ep.
 assert (E: exp (-(s*P (S (S i))))*psi (s*d (S i)) = exp (-(s*P (S i)))*phi (s*d (S i))).
 { rewrite <-(phi_psi (s*d (S i))) by auto. rewrite <-Rmult_assoc, <-exp_plus. do 2 f_equal. unfold d. ring. }
 rewrite E. destruct (Req_dec (d i) (d (S i))) as [e|n].
 - pose proof (paire (s*d i) (s*d (S i)) (s*m (S i)) d1 d2 h1 h2) as Q. assert (exp (-(s*P (S i)))*psi (s*d i)<=exp (-(s*P (S i)))*(s*m (S i)+phi (s*d (S i)))) by (apply Rmult_le_compat_l; lra).
   destruct I as [I|[I J]]. left. lra. right. split. lra. intros k Hk. destruct (Nat.eq_dec k i) as [->|N]. auto. apply J. lia.
 - assert (Q: psi (s*d i)<s*m (S i)+phi (s*d (S i))) by (apply paire_s; auto; intro F; apply n; now apply Rmult_eq_reg_l in F; [|lra]).
   assert (exp (-(s*P (S i)))*psi (s*d i)<exp (-(s*P (S i)))*(s*m (S i)+phi (s*d (S i)))) by (apply Rmult_lt_compat_l; auto). left. destruct I as [I|[I _]]; lra. Qed.
Lemma gauche i : (i<=j)%nat -> exp (s*P (S i))*phi (s*d i)-exp (s*P 1%nat)*phi (s*d O)<=s*som (fun k=>m (S k)*exp (s*P (S k))) i.
Proof. induction i as [|i IH]; intro H; simpl som. replace (S 0) with 1%nat by lia. lra.
 pose proof (IH ltac:(lia)) as I. set (S0:=som _ i) in *. destruct (sm i ltac:(lia)) as [h1 h2]. pose proof (dp i ltac:(lia)) as d1. pose proof (dp (S i) H) as d2. pose proof (exp_pos (s*P (S i))) as ep.
 assert (E: exp (s*P (S (S i)))*phi (s*d (S i)) = exp (s*P (S i))*psi (s*d (S i))).
 { rewrite <-(psi_e (s*d (S i))) by auto. rewrite <-Rmult_assoc, <-exp_plus. do 2 f_equal. unfold d. ring. }
 rewrite E. pose proof (paire (s*d (S i)) (s*d i) (s*m (S i)) d2 d1 h2 h1) as Q. assert (exp (s*P (S i))*psi (s*d (S i))<=exp (s*P (S i))*(s*m (S i)+phi (s*d i))) by (apply Rmult_le_compat_l; lra). lra. Qed.
End Un.
(* l'inegalite principale pour un s fixe. l : l'ecart choisi ; a : l'ecart d'avant ; b : l'ecart d'apres *)
Variable l:R. Hypothesis l0 : 0<l. Let La := P (S j). Let b := d O. Let a := d j. Hypothesis al' : a<=l.
Definition alp s := exp (-(s*l))-1+s*l.
Definition bet s := 1-exp (-(s*l))*(1+s*l).
Definition PP s := som (fun k=>m (S k)*(alp s*exp (-(s*P (S k)))+bet s*exp (-(s*(La-P (S k)))))) j.
Lemma alp_pos s : 0<s -> 0<alp s.
Proof. intro H. unfold alp. pose proof (ex1s (-(s*l))). assert (0<s*l) by (apply Rmult_lt_0_compat; auto). specialize (H0 ltac:(lra)). lra. Qed.
Lemma bet_pos s : 0<s -> 0<bet s.
Proof. intro H. unfold bet. assert (X: 0<s*l) by (apply Rmult_lt_0_compat; auto). pose proof (ex1s (s*l) ltac:(lra)). pose proof (ee (s*l)). pose proof (exp_pos (-(s*l))). nra. Qed.
Lemma alp_bet s : 0<s -> bet s<=alp s.
Proof. intro H. unfold alp, bet. assert (X: 0<s*l) by (apply Rmult_lt_0_compat; auto). pose proof (pade (s*l) ltac:(lra)) as p. pose proof (ee (s*l)) as e. pose proof (exp_pos (-(s*l))) as ep. set (x:=s*l) in *.
 assert (K: (exp x-1)*(2-x)*exp (-x)<=2*x*exp (-x)) by (apply Rmult_le_compat_r; lra). replace ((exp x-1)*(2-x)*exp (-x)) with (exp x*exp (-x)*(2-x)-exp (-x)*(2-x)) in K by ring. rewrite e in K. lra. Qed.
Lemma b_pos : 0<b. Proof. unfold b, d. pose proof (Hd O ltac:(lia)). lra. Qed.
Lemma a_pos : 0<a. Proof. unfold a, d. pose proof (Hd j ltac:(lia)). lra. Qed.
Lemma brut s : 0<s -> let E := exp (-(s*La)) in let Q := alp s*(phi (s*b)-E*psi (s*a))+bet s*(phi (s*a)-E*psi (s*b)) in
 Q<s*PP s \/ Q<=s*PP s /\ forall k, (k<j)%nat -> d (S k) = d k.
Proof. intros H E Q. pose proof (droite s H j ltac:(lia)) as D. pose proof (gauche s H j ltac:(lia)) as G. cbv zeta in D. pose proof (alp_pos s H) as A. pose proof (bet_pos s H) as B. pose proof (exp_pos (-(s*La))) as Ep. fold E in Ep.
 assert (P1: P 1%nat = b) by (unfold b, d; rewrite P0; ring). rewrite P1 in *. fold b in D, G. fold a in D, G. fold La in D, G. fold E in D.
 pose proof (dp s H O ltac:(lia)) as db. fold b in db. rewrite (phi_psi (s*b)) in D by auto. rewrite (psi_e (s*b)) in G by auto.
 set (S1:=som (fun k=>m (S k)*exp (-(s*P (S k)))) j) in *. set (S2:=som (fun k=>m (S k)*exp (s*P (S k))) j) in *.
 assert (F: s*PP s = alp s*(s*S1)+bet s*(E*(s*S2))).
 { unfold PP, S1, S2. rewrite (som_ext _ (fun k=>alp s*(m (S k)*exp (-(s*P (S k))))+bet s*(E*(m (S k)*exp (s*P (S k)))))). rewrite som_plus, !som_scal. ring.
   intros k _. unfold E. replace (exp (-(s*(La-P (S k))))) with (exp (-(s*La))*exp (s*P (S k))) by (rewrite <-exp_plus; f_equal; ring). ring. }
 assert (G': phi (s*a)-E*psi (s*b)<=E*(s*S2)). { assert (EE: E*exp (s*La) = 1) by (unfold E; rewrite Rmult_comm; apply ee). apply Rle_trans with (E*(exp (s*La)*phi (s*a)-psi (s*b))). right. transitivity (E*exp (s*La)*phi (s*a)-E*psi (s*b)). rewrite EE. ring. ring. apply Rmult_le_compat_l; lra. }
 assert (G2: bet s*(phi (s*a)-E*psi (s*b))<=bet s*(E*(s*S2))) by (apply Rmult_le_compat_l; lra). rewrite F. unfold Q.
 destruct D as [D|[D J]]. left. assert (alp s*(phi (s*b)-E*psi (s*a))<alp s*(s*S1)) by (apply Rmult_lt_compat_l; auto). lra.
 right. split; auto. assert (alp s*(phi (s*b)-E*psi (s*a))<=alp s*(s*S1)) by (apply Rmult_le_compat_l; lra). lra. Qed.
(* le polygone regulier *)
Lemma regulier s : 0<s -> let E := exp (-(s*La)) in alp s*(phi (s*l)-E*psi (s*l))+bet s*(phi (s*l)-E*psi (s*l)) = (s*l)^2*(exp (-(s*l))-E).
Proof. intros H E. assert (X: 0<s*l) by (apply Rmult_lt_0_compat; auto). rewrite <-(phi_psi (s*l)) by auto. unfold alp, bet, psi. pose proof (exm (s*l) X). field. lra. Qed.
Lemma petit s : 0<s -> b<=l -> let E := exp (-(s*La)) in (s*l)^2*(exp (-(s*l))-E)<s*PP s \/ (forall k, (k<=j)%nat -> d k = l).
Proof. intros H L E. pose proof (brut s H) as B. cbv zeta in B. fold E in B. pose proof (regulier s H) as Rg. cbv zeta in Rg. fold E in Rg. rewrite <-Rg. clear Rg. pose proof (alp_pos s H) as A0. pose proof (bet_pos s H) as B0. pose proof (exp_pos (-(s*La))) as Ep. fold E in Ep.
 pose proof b_pos as bp. pose proof a_pos as ap. assert (sb: 0<s*b) by (apply Rmult_lt_0_compat; auto). assert (sa: 0<s*a) by (apply Rmult_lt_0_compat; auto).
 assert (Lb: s*b<=s*l) by (apply Rmult_le_compat_l; lra). assert (La': s*a<=s*l) by (apply Rmult_le_compat_l; lra).
 pose proof (phi_decl _ _ sb Lb) as f1. pose proof (psi_incl _ _ sb Lb) as f2. pose proof (phi_decl _ _ sa La') as f3. pose proof (psi_incl _ _ sa La') as f4.
 assert (k1: E*psi (s*a)<=E*psi (s*l)) by (apply Rmult_le_compat_l; lra). assert (k2: E*psi (s*b)<=E*psi (s*l)) by (apply Rmult_le_compat_l; lra).
 assert (g1: alp s*(phi (s*l)-E*psi (s*l))<=alp s*(phi (s*b)-E*psi (s*a))) by (apply Rmult_le_compat_l; lra). assert (g2: bet s*(phi (s*l)-E*psi (s*l))<=bet s*(phi (s*a)-E*psi (s*b))) by (apply Rmult_le_compat_l; lra).
 destruct B as [B|[B J]]. left. lra. destruct (Req_dec b l) as [e|n].
 right. intros k. induction k as [|k IH]; intro Hk. exact e. rewrite J by lia. apply IH. lia.
 left. assert (Lb': s*b<s*l) by (apply Rmult_lt_compat_l; lra). pose proof (phi_dec _ _ sb Lb'). assert (alp s*(phi (s*l)-E*psi (s*l))<alp s*(phi (s*b)-E*psi (s*a))) by (apply Rmult_lt_compat_l; lra). lra. Qed.
Lemma grand s : 0<s -> l<=b -> let E := exp (-(s*La)) in (s*l)^2*(exp (-(s*l))-E)+s*(b-l)*((alp s-bet s*E)*dphi (s*l)-bet s*E)<=s*PP s.
Proof. intros H L E. pose proof (brut s H) as B. cbv zeta in B. fold E in B. pose proof (regulier s H) as Rg. cbv zeta in Rg. fold E in Rg. rewrite <-Rg. clear Rg. pose proof (alp_pos s H) as A0. pose proof (bet_pos s H) as B0. pose proof (exp_pos (-(s*La))) as Ep. fold E in Ep. pose proof (alp_bet s H) as AB.
 pose proof b_pos as bp. pose proof a_pos as ap. assert (sl: 0<s*l) by (apply Rmult_lt_0_compat; auto). assert (sa: 0<s*a) by (apply Rmult_lt_0_compat; auto). assert (sb: 0<s*b) by (apply Rmult_lt_0_compat; auto).
 assert (Lb: s*l<=s*b) by (apply Rmult_le_compat_l; lra). assert (La': s*a<=s*l) by (apply Rmult_le_compat_l; lra).
 assert (E1: E<=1). { unfold E. rewrite <-exp_0. destruct (Req_dec (s*La) 0) as [e|n]. rewrite e. right. f_equal. ring. left. apply exp_increasing. assert (0<La). { unfold La. clear - Hd P0. assert (T: forall i, (i<=S j)%nat -> 0<=P i). { induction i; intro h. lra. pose proof (IHi ltac:(lia)). pose proof (Hd i ltac:(lia)). lra. } pose proof (T j ltac:(lia)). pose proof (Hd j ltac:(lia)). lra. } assert (0<s*La) by (apply Rmult_lt_0_compat; auto). lra. }
 pose proof (tangente _ _ sl Lb) as t. pose proof (phi_decl _ _ sa La') as f3. pose proof (psi_incl _ _ sa La') as f4. rewrite (psi_phi (s*b)) in B by auto. rewrite (psi_phi (s*l)) by auto. rewrite (psi_phi (s*l)) in f4 by auto. pose proof (psi_phi (s*a) sa) as pa.
 assert (k1: E*psi (s*a)<=E*(s*l+phi (s*l))) by (apply Rmult_le_compat_l; lra).
 assert (g1: alp s*(phi (s*b)-E*(s*l+phi (s*l)))<=alp s*(phi (s*b)-E*psi (s*a))) by (apply Rmult_le_compat_l; lra). assert (g2: bet s*(phi (s*l)-E*(s*b+phi (s*b)))<=bet s*(phi (s*a)-E*(s*b+phi (s*b)))) by (apply Rmult_le_compat_l; lra).
 assert (c0: 0<=alp s-bet s*E) by (assert (bet s*E<=bet s*1) by (apply Rmult_le_compat_l; lra); lra).
 assert (g3: (alp s-bet s*E)*(phi (s*l)+dphi (s*l)*(s*b-s*l))<=(alp s-bet s*E)*phi (s*b)) by (apply Rmult_le_compat_l; auto).
 assert (alp s*(phi (s*b)-E*psi (s*a))+bet s*(phi (s*a)-E*(s*b+phi (s*b)))<=s*PP s) by (destruct B as [B|[B _]]; lra). nra. Qed.
End S.
