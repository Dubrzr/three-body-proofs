(* Une suite de morceaux infinie dans les deux sens, chacun s'emboitant dans le suivant, donne une solution definie pour tout temps dont on lit tous les alignements, morceau par morceau. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Arith FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import SuiteM FlotM ArcM BoutsM SymM BalletM Code6M Depart6M Vol6M Appli6M Norm6M Forme6M Unic6M Vols6M Glob6M Point6M Real9M Miroir10M Boucle10M Reseau10M Tour10M Reduit10.
Import ListNotations. Open Scope R_scope.
(* n lettres de la suite s a partir du rang a *)
Definition tranche (s:Z->nat) (a:Z) (n:nat) : list nat := map (fun j => s (a+Z.of_nat j)%Z) (seq 0 n).
Lemma tranche_app s a n m : tranche s a (n+m) = tranche s a n++tranche s (a+Z.of_nat n)%Z m.
Proof. unfold tranche. rewrite seq_app,map_app. f_equal. cbn [Nat.add]. assert (H: forall k, map (fun j => s (a+Z.of_nat j)%Z) (seq (n+k) m) = map (fun j => s (a+Z.of_nat n+Z.of_nat j)%Z) (seq k m)).
 { induction m as [|m IH]; intro k; cbn [seq map]; auto. f_equal. f_equal. lia. replace (S (n+k)) with (n+S k)%nat by lia. apply IH. } rewrite <- H. now rewrite Nat.add_0_r. Qed.
Section G.
Variables (tm:R)(B:Z->list lien)(c:Z->crt)(s:Z->et3)(w:Z->list nat).
Hypotheses (t0m:0<tm)(Mp0:pos_ms (fst (c 0%Z)))(HB:forall i, chem tm (c i) (B i) (c (i+1)%Z))(NB:forall i, B i<>[]).
Hypotheses (Hs:forall i, lets (s i) (map lk (B i)) = w i /\ fs (s i) (map lk (B i)) = s (i+1)%Z)(S0:s 0%Z = (1,2,3)%nat).
Definition len (i:Z) := length (B i).
Lemma len0 i : (0<len i)%nat. Proof. unfold len. pose proof (NB i). destruct (B i); [congruence|simpl; lia]. Qed.
(* numero du morceau, rang dans le morceau *)
Definition st := (Z*nat)%type.
Definition ok (x:st) := (snd x<len (fst x))%nat.
Definition suc (x:st) : st := if Nat.ltb (S (snd x)) (len (fst x)) then (fst x,S (snd x)) else ((fst x+1)%Z,0%nat).
Definition pre (x:st) : st := match snd x with O => ((fst x-1)%Z,(len (fst x-1)-1)%nat) | S j => (fst x,j) end.
Lemma suc_ok x : ok x -> ok (suc x).
Proof. destruct x as [i j]. unfold ok,suc. cbn [fst snd]. intro H. destruct (Nat.ltb_spec (S j) (len i)); cbn [fst snd]; auto. apply len0. Qed.
Lemma pre_ok x : ok x -> ok (pre x).
Proof. destruct x as [i j]. unfold ok,pre. cbn [fst snd]. intro H. destruct j; cbn [fst snd]. pose proof (len0 (i-1)). lia. lia. Qed.
Lemma suc_pre x : ok x -> suc (pre x) = x.
Proof. destruct x as [i j]. unfold ok,suc,pre. cbn [fst snd]. intro H. destruct j; cbn [fst snd]. pose proof (len0 (i-1)). destruct (Nat.ltb_spec (S (len (i-1)-1)) (len (i-1))). lia. f_equal. lia. destruct (Nat.ltb_spec (S j) (len i)); auto. lia. Qed.
Lemma pre_suc x : ok x -> pre (suc x) = x.
Proof. destruct x as [i j]. unfold ok,suc,pre. cbn [fst snd]. intro H. destruct (Nat.ltb_spec (S j) (len i)); cbn [fst snd]; auto. replace (i+1-1)%Z with i by lia. f_equal. lia. Qed.
Fixpoint it (f:st->st) (n:nat) (x:st) : st := match n with O => x | S n => f (it f n x) end.
Definition x0 : st := (0%Z,0%nat).
Lemma x0_ok : ok x0. Proof. apply len0. Qed.
Definition ps_ (l:Z) : st := if Z.leb 0 l then it suc (Z.to_nat l) x0 else it pre (Z.to_nat (-l)) x0.
Lemma it_ok f n x : (forall y, ok y -> ok (f y)) -> ok x -> ok (it f n x). Proof. intros H K. induction n; cbn [it]; auto. Qed.
Lemma ps_ok l : ok (ps_ l). Proof. unfold ps_. destruct (Z.leb 0 l); apply it_ok; auto using suc_ok,pre_ok,x0_ok. Qed.
Lemma ps_n n : ps_ (Z.of_nat n) = it suc n x0. Proof. unfold ps_. replace (Z.leb 0 (Z.of_nat n)) with true by (symmetry; apply Z.leb_le; lia). now rewrite Nat2Z.id. Qed.
Lemma ps_m n : ps_ (-Z.of_nat n)%Z = it pre n x0. Proof. unfold ps_. destruct (Z.leb_spec 0 (-Z.of_nat n)) as [E|E]. assert (n = 0)%nat by lia. subst n. reflexivity. now rewrite Z.opp_involutive,Nat2Z.id. Qed.
Lemma ps_S l : ps_ (l+1)%Z = suc (ps_ l).
Proof. destruct (Z_le_dec 0 l) as [H|H]. - replace l with (Z.of_nat (Z.to_nat l)) by lia. set (n := Z.to_nat l). replace (Z.of_nat n+1)%Z with (Z.of_nat (S n)) by lia. now rewrite !ps_n.
 - replace l with (-Z.of_nat (S (Z.to_nat (-l-1))))%Z by lia. set (n := Z.to_nat (-l-1)). replace (-Z.of_nat (S n)+1)%Z with (-Z.of_nat n)%Z by lia. rewrite !ps_m. cbn [it]. symmetry. apply suc_pre. apply it_ok; auto using pre_ok,x0_ok. Qed.
Lemma ps_plus l n : ps_ (l+Z.of_nat n)%Z = it suc n (ps_ l).
Proof. induction n as [|n IH]; cbn [it]. f_equal. lia. rewrite <- IH,<- ps_S. f_equal. lia. Qed.
Lemma suc_inj x y : ok x -> ok y -> suc x = suc y -> x = y. Proof. intros H K E. rewrite <- (pre_suc x H),<- (pre_suc y K). now rewrite E. Qed.
Lemma it_inj n x y : ok x -> ok y -> it suc n x = it suc n y -> x = y.
Proof. intros H K. induction n as [|n IH]; cbn [it]; auto. intro E. apply IH. apply suc_inj; auto; apply it_ok; auto using suc_ok. Qed.
Lemma it_dans i j : (j<len i)%nat -> it suc j (i,0%nat) = (i,j).
Proof. induction j as [|j IH]; intro H; cbn [it]; auto. rewrite IH by lia. unfold suc. cbn [fst snd]. destruct (Nat.ltb_spec (S j) (len i)); auto. lia. Qed.
Lemma it_tout i : it suc (len i) (i,0%nat) = ((i+1)%Z,0%nat).
Proof. pose proof (len0 i) as H. replace (len i) with (S (len i-1)) at 1 by lia. cbn [it]. rewrite it_dans by lia. unfold suc. cbn [fst snd]. destruct (Nat.ltb_spec (S (len i-1)) (len i)); auto. lia. Qed.
(* rang du premier vol du morceau i *)
Fixpoint cp (n:nat) : Z := match n with O => 0%Z | S n => (cp n+Z.of_nat (len (Z.of_nat n)))%Z end.
Fixpoint cm (n:nat) : Z := match n with O => 0%Z | S n => (cm n-Z.of_nat (len (-Z.of_nat (S n))))%Z end.
Definition cut (i:Z) : Z := if Z.leb 0 i then cp (Z.to_nat i) else cm (Z.to_nat (-i)).
Lemma cut_n n : cut (Z.of_nat n) = cp n. Proof. unfold cut. replace (Z.leb 0 (Z.of_nat n)) with true by (symmetry; apply Z.leb_le; lia). now rewrite Nat2Z.id. Qed.
Lemma cut_m n : cut (-Z.of_nat n)%Z = cm n. Proof. unfold cut. destruct (Z.leb 0 (-Z.of_nat n)) eqn:E. apply Z.leb_le in E. assert (n = 0)%nat by lia. subst n. reflexivity. now rewrite Z.opp_involutive,Nat2Z.id. Qed.
Lemma cut_S i : cut (i+1)%Z = (cut i+Z.of_nat (len i))%Z.
Proof. destruct (Z_le_dec 0 i) as [H|H]. - replace i with (Z.of_nat (Z.to_nat i)) by lia. set (n := Z.to_nat i). replace (Z.of_nat n+1)%Z with (Z.of_nat (S n)) by lia. now rewrite !cut_n.
 - replace i with (-Z.of_nat (S (Z.to_nat (-i-1))))%Z by lia. set (n := Z.to_nat (-i-1)). replace (-Z.of_nat (S n)+1)%Z with (-Z.of_nat n)%Z by lia. rewrite !cut_m. cbn [cm]. lia. Qed.
Lemma ps_cut i : ps_ (cut i) = (i,0%nat).
Proof. revert i. apply Zind2. reflexivity. intro i. rewrite cut_S,ps_plus. split; intro H. rewrite H. apply it_tout. rewrite <- it_tout in H. apply (it_inj (len i)); auto. apply ps_ok. unfold ok. cbn [fst snd]. apply len0. Qed.
Lemma ps_j i j : (j<len i)%nat -> ps_ (cut i+Z.of_nat j)%Z = (i,j). Proof. intro H. rewrite ps_plus,ps_cut. now apply it_dans. Qed.
Notation d0 := (Li (fst (c 0%Z)) 0 (snd (c 0%Z)) (snd (c 0%Z)) (fun _ _ _ _ => 0) (fun _ => 0)).
Definition at_ (l:Z) : lien := nth (snd (ps_ l)) (B (fst (ps_ l))) d0.
Lemma at_bon l : bonl tm (at_ l). Proof. apply (chem_nth tm d0 _ _ _ (HB (fst (ps_ l))) (snd (ps_ l)) (ps_ok l)). Qed.
Lemma at_suiv l : ld (at_ l) = lg (at_ (l+1)%Z).
Proof. unfold at_. rewrite ps_S. pose proof (ps_ok l) as O. destruct (ps_ l) as [i j]. unfold ok in O. cbn [fst snd] in *. destruct (chem_nth tm d0 _ _ _ (HB i) j O) as [_ [_ [h1 h2]]]. unfold suc. cbn [fst snd]. fold (len i) in h1,h2. destruct (Nat.ltb_spec (S j) (len i)) as [L|L]; cbn [fst snd].
 - now apply h1. - rewrite h2 by lia. symmetry. apply (chem_nth tm d0 _ _ _ (HB (i+1)%Z) 0%nat (len0 _)). reflexivity. Qed.
Lemma at_m l : lm (at_ (l+1)%Z) = pms (lk (at_ l)) (lm (at_ l)). Proof. pose proof (at_suiv l) as H. unfold ld,lg in H. injection H. auto. Qed.
Lemma at_g l : lD (at_ l) = lG (at_ (l+1)%Z). Proof. pose proof (at_suiv l) as H. unfold ld,lg in H. injection H. auto. Qed.
Lemma HM l : maillon (lm (at_ l)) tm (lk (at_ l)) (lG (at_ l)) (lG (at_ (l+1)%Z)) (lN (at_ l)) (lT (at_ l)). Proof. rewrite <- at_g. apply at_bon. Qed.
Lemma at_0 : lm (at_ 0%Z) = fst (c 0%Z). Proof. pose proof (chem_nth tm d0 _ _ _ (HB 0%Z) 0%nat (len0 0%Z)) as [_ [h _]]. specialize (h eq_refl). unfold at_. replace (ps_ 0) with x0 by reflexivity. unfold lg in h. cbn [x0 fst snd] in *. destruct (c 0%Z) as [mu g]. injection h. auto. Qed.
Notation nx := (fun l => l+1)%Z. Notation pv := (fun l => l-1)%Z.
Lemma pnz l : (l+1-1 = l)%Z. Proof. lia. Qed.
Notation cz_ := (fst (c 0%Z)).
Section S.
Variables (z:Z->v4)(t_:Z->R). Hypothesis HS : solch Z nx (fun l => lN (at_ l)) z t_.
Definition Mz (l:Z) := lm (at_ l). Definition Kz (l:Z) := lk (at_ l). Definition Wz (l:Z) := lG (at_ l) (z l). Definition Tz (l:Z) := lT (at_ l) (t_ l).
Lemma HV l : vol (Mz l) tm (Kz l) (Wz l) (Wz (l+1)%Z) (Tz l).
Proof. exact (solch_vol Z nx (fun l => lm (at_ l)) tm (fun l => lk (at_ l)) (fun l => lG (at_ l)) (fun l => lN (at_ l)) (fun l => lT (at_ l)) HM z t_ l HS). Qed.
Lemma Mz0 : pos_ms (Mz 0%Z). Proof. unfold Mz. rewrite at_0. exact Mp0. Qed.
Notation ks i := (map lk (B i)).
Lemma fs_S l : forall x j, (j<length l)%nat -> fs x (firstn (S j) l) = pas6 (fs x (firstn j l)) (nth j l 0%nat).
Proof. induction l as [|a r IH]; intros x j H; simpl in H. lia. destruct j as [|j]. reflexivity. cbn [firstn fs nth]. rewrite <- IH by lia. reflexivity. Qed.
Lemma Kz_ij l i j : ps_ l = (i,j) -> Kz l = nth j (ks i) 0%nat.
Proof. intro E. pose proof (ps_ok l) as O. unfold Kz,at_. rewrite E in *. unfold ok in O. cbn [fst snd] in *. rewrite (nth_indep (ks i) 0%nat (lk d0)) by (rewrite map_length; exact O). now rewrite map_nth. Qed.
(* le nom des corps au debut du vol l *)
Lemma Lam_ps l : Lam Kz l = fs (s (fst (ps_ l))) (firstn (snd (ps_ l)) (ks (fst (ps_ l)))).
Proof. revert l. apply Zind2. unfold ps_. cbn. symmetry. exact S0. intro l. rewrite (Lam_S tm Mz Kz Wz Tz HV),ps_S. pose proof (ps_ok l) as O. pose proof (HV l) as [k2 _]. destruct (ps_ l) as [i j] eqn:E. pose proof (Kz_ij l i j E) as K. unfold ok in O. cbn [fst snd] in *.
 assert (X: fs (s (fst (suc (i,j)))) (firstn (snd (suc (i,j))) (ks (fst (suc (i,j))))) = pas6 (fs (s i) (firstn j (ks i))) (Kz l)).
 { rewrite K,<- fs_S by (rewrite map_length; exact O). unfold suc. cbn [fst snd]. destruct (Nat.ltb_spec (S j) (len i)) as [L|L]; cbn [fst snd]; auto. change (firstn 0 (ks (i+1)%Z)) with (@nil nat). cbn [fs]. rewrite firstn_all2 by (rewrite map_length; exact L). symmetry. apply Hs. }
 rewrite X. split; intro H. now rewrite H. now apply (pas6_inj (Kz l)). Qed.
Definition le (l:Z) := tiers3 (Lam Kz (l+1)%Z).
Lemma le_w i : tranche le (cut i) (len i) = w i.
Proof. rewrite <- (proj1 (Hs i)). apply (nth_ext _ _ 0%nat 0%nat). unfold tranche. rewrite map_length,seq_length,lets_len,map_length. reflexivity.
 unfold tranche at 1. rewrite map_length,seq_length. intros j Hj. rewrite lets_nth by (rewrite map_length; exact Hj). unfold tranche. rewrite (nth_indep _ 0%nat ((fun j => le (cut i+Z.of_nat j)%Z) 0%nat)) by (rewrite map_length,seq_length; exact Hj). rewrite (map_nth (fun j => le (cut i+Z.of_nat j)%Z)),seq_nth by exact Hj. cbn [Nat.add]. unfold le.
 rewrite (Lam_S tm Mz Kz Wz Tz HV),Lam_ps,(ps_j i j Hj). cbn [fst snd]. rewrite (Kz_ij _ i j (ps_j i j Hj)). rewrite <- fs_S by (rewrite map_length; exact Hj). reflexivity. Qed.
Lemma le_tr i n : tranche le (cut i) (Z.to_nat (cut (i+Z.of_nat n)%Z-cut i)) = concat (map w (map (fun j => (i+Z.of_nat j)%Z) (seq 0 n))).
Proof. induction n as [|n IH]. replace (i+Z.of_nat 0)%Z with i by lia. replace (cut i-cut i)%Z with 0%Z by lia. reflexivity.
 rewrite seq_S,!map_app,concat_app,<- IH. cbn [map concat Nat.add]. rewrite app_nil_r,<- le_w. set (a := (i+Z.of_nat n)%Z). replace (i+Z.of_nat (S n))%Z with (a+1)%Z by lia. rewrite cut_S.
 assert (M: forall m, (cut i<=cut (i+Z.of_nat m))%Z). { induction m as [|m IM]. replace (i+Z.of_nat 0)%Z with i by lia. lia. replace (i+Z.of_nat (S m))%Z with (i+Z.of_nat m+1)%Z by lia. rewrite cut_S. lia. } pose proof (M n) as q. fold a in q.
 replace (Z.to_nat (cut a+Z.of_nat (len a)-cut i)) with (Z.to_nat (cut a-cut i)+len a)%nat by lia. rewrite tranche_app. f_equal. f_equal. lia. Qed.
Theorem inf_fini : exists (q:mouvement) (tau:Z->R) (e:Z->nat) (k:Z->Z), solution_globale (m1 cz_) (m2 cz_) (m3 cz_) q /\ (forall l, tau l+tm<=tau (l+1)%Z) /\ (forall l, type (e l) q (tau l)) /\ (forall t j, type j q t -> exists l, tau l = t /\ e l = j) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ (forall i, k i<k (i+1))%Z /\ forall i n, tranche e (k i) (Z.to_nat (k (i+Z.of_nat n)%Z-k i)) = concat (map w (map (fun j => (i+Z.of_nat j)%Z) (seq 0 n))).
Proof. pose proof Mz0 as MP. exists (mv (Mz 0%Z) (Q Mz Wz Tz)),(fun l => tz Tz (l+1)%Z),le,cut. split. { rewrite <- at_0. exact (Q_glob tm Mz Kz Wz Tz t0m MP at_m HV). } split. intro l. exact (tzi tm Mz Kz Wz Tz HV (l+1)%Z). split. intro l. exact (Q_type tm Mz Kz Wz Tz t0m MP at_m HV (l+1)%Z).
 split. { intros t j Hj. destruct (Q_tous tm Mz Kz Wz Tz t0m MP at_m HV t j Hj) as [l [E1 E2]]. exists (l-1)%Z. unfold le. replace (l-1+1)%Z with l by lia. auto. }
 split. { intros l t t' h h'. apply (Q_sens tm Mz Kz Wz Tz t0m MP at_m HV (l+1)%Z). replace (l+1-1)%Z with (l-1+1)%Z by lia. exact h. exact h'. }
 split. intro i. rewrite cut_S. pose proof (len0 i). lia. exact le_tr. Qed.
End S.
Theorem infini : exists (q:mouvement) (tau:Z->R) (e:Z->nat) (k:Z->Z), solution_globale (m1 cz_) (m2 cz_) (m3 cz_) q /\ (forall l, tau l+tm<=tau (l+1)%Z) /\ (forall l, type (e l) q (tau l)) /\ (forall t j, type j q t -> exists l, tau l = t /\ e l = j) /\
 (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\ (forall i, k i<k (i+1))%Z /\ forall i n, tranche e (k i) (Z.to_nat (k (i+Z.of_nat n)%Z-k i)) = concat (map w (map (fun j => (i+Z.of_nat j)%Z) (seq 0 n))).
Proof. destruct (chaine Z nx pv pnz (fun l => lm (at_ l)) tm (fun l => lk (at_ l)) (fun l => lG (at_ l)) (fun l => lN (at_ l)) (fun l => lT (at_ l)) HM) as [z [t_ HS]]. exact (inf_fini z t_ HS). Qed.
End G.
Print Assumptions infini.
