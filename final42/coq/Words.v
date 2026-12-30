(* THE WORDS OF THE DANCES GENERATE EVERYTHING (Section 4 of the paper).
   G is any group, A, B, C any elements, H any subgroup. Words are read as products.
   star_one: if H contains the inverse of c, and the words of p, q3 and q4 up to powers of c on both sides, then H contains A and B.
   light_star: if H contains C and the three words of a light star, then H contains A and B. *)
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Section Group.
Variables (G:Type) (e:G) (m:G->G->G) (i:G->G).
Hypotheses (as_:forall x y z, m x (m y z) = m (m x y) z) (e_l:forall x, m e x = x) (e_r:forall x, m x e = x) (i_l:forall x, m (i x) x = e) (i_r:forall x, m x (i x) = e).
Variables A B C : G.
(* 0, 1, 2 : A, B, C ; true : the element, false : its inverse *)
Definition gen (n:nat) := match n with 0 => A | 1 => B | _ => C end.
Definition let_ (l:nat*bool) := if snd l then gen (fst l) else i (gen (fst l)).
Fixpoint val (w:list (nat*bool)) := match w with [] => e | l::w => m (let_ l) (val w) end.
Definition anti (l l':nat*bool) := Nat.eqb (fst l) (fst l') && negb (Bool.eqb (snd l) (snd l')).
Definition push (l:nat*bool) (w:list (nat*bool)) := match w with l'::w' => if anti l l' then w' else l::w | [] => [l] end.
Definition red (w:list (nat*bool)) := fold_right push [] w.
Lemma push_ok l w : val (push l w) = m (let_ l) (val w).
Proof. destruct w as [|l' w]; [reflexivity|]. cbn [push]. destruct (anti l l') eqn:Q; [|reflexivity]. apply Bool.andb_true_iff in Q as [Q1 Q2]. apply Nat.eqb_eq in Q1. destruct l as [n b],l' as [n' b']. cbn in Q1,Q2. subst n'. cbn [val]. unfold let_. cbn [fst snd]. rewrite as_. destruct b,b'; try discriminate; rewrite ?i_l,?i_r,e_l; reflexivity. Qed.
Lemma red_ok w : val (red w) = val w. Proof. induction w as [|l w IH]; [reflexivity|]. cbn [red fold_right]. rewrite push_ok. cbn [val]. f_equal. exact IH. Qed.
Lemma same w w' : red w = red w' -> val w = val w'. Proof. intro H. now rewrite <- red_ok,H,red_ok. Qed.
Lemma val_app w w' : val (w++w') = m (val w) (val w'). Proof. induction w as [|l w IH]; cbn [app val]. now rewrite e_l. now rewrite IH,as_. Qed.
Definition inv_ (w:list (nat*bool)) := rev (map (fun l => (fst l,negb (snd l))) w).
Lemma i_u x y : m x y = e -> y = i x. Proof. intro H. rewrite <- (e_l y),<- (i_l x),<- as_,H. now rewrite e_r. Qed.
Lemma val_inv w : val (inv_ w) = i (val w).
Proof. apply i_u. induction w as [|l w IH]. cbn. apply e_l. unfold inv_ in *. cbn [map rev val]. rewrite val_app. cbn [val]. rewrite e_r. rewrite <- as_,(as_ (val w)),IH,e_l. destruct l as [n b]. unfold let_. cbn [fst snd]. destruct b; cbn [negb]; [apply i_r|apply i_l]. Qed.
Variable H : G->Prop. Hypotheses (H1:H e) (Hm:forall x y, H x -> H y -> H (m x y)) (Hi:forall x, H x -> H (i x)).
Definition a := (0,true). Definition b := (1,true). Definition k := (2,true). Definition a' := (0,false). Definition b' := (1,false). Definition k' := (2,false).
Definition I (w:list (nat*bool)) := H (val w).
Lemma Ia w w' : I w -> I w' -> I (w++w'). Proof. unfold I. intros X Y. rewrite val_app. now apply Hm. Qed.
Lemma Ii w : I w -> I (inv_ w). Proof. unfold I. intro X. rewrite val_inv. now apply Hi. Qed.
Lemma Ir w w' : red w = red w' -> I w -> I w'. Proof. unfold I. intros X Y. now rewrite <- (same _ _ X). Qed.
Fixpoint pw (w:list (nat*bool)) (n:nat) := match n with O => [] | S n => w++pw w n end.
Lemma Ip w n : I w -> I (pw w n). Proof. intro X. induction n. exact H1. cbn [pw]. now apply Ia. Qed.
(* powers of c with a sign *)
Definition cw := [b;a;b;a;a;b;a;b]. Definition cp (n:nat) (s:bool) := if s then pw cw n else pw (inv_ cw) n.
Lemma pw_com w j : m (val w) (val (pw w j)) = m (val (pw w j)) (val w).
Proof. induction j as [|j IH]. cbn [pw val]. now rewrite e_l,e_r. cbn [pw]. rewrite val_app. rewrite <- (as_ (val w) (val (pw w j)) (val w)). now rewrite IH. Qed.
Lemma pw_inv w n : val (pw w n++pw (inv_ w) n) = e.
Proof. induction n as [|n IH]. reflexivity. cbn [pw]. rewrite !val_app in *. rewrite pw_com,val_inv. rewrite <- as_. rewrite (as_ (val w)),i_r,e_l. exact IH. Qed.
Lemma cp_i n s w : I (inv_ cw) -> I (cp n s++w) -> I w.
Proof. intros X Y. assert (Z: I (cp n (negb s))). { destruct s; cbn [negb cp]. now apply Ip. apply Ip. apply Ii in X. exact X. }
 pose proof (Ia _ _ Z Y) as T. unfold I in *. rewrite !val_app in T. rewrite as_ in T. replace (m (val (cp n (negb s))) (val (cp n s))) with e in T. now rewrite e_l in T.
 symmetry. destruct s; cbn [negb cp]. pose proof (pw_inv (inv_ cw) n) as Q. change (inv_ (inv_ cw)) with cw in Q. now rewrite val_app in Q. pose proof (pw_inv cw n) as Q. now rewrite val_app in Q. Qed.
Lemma cp_r n s w : I (inv_ cw) -> I (w++cp n s) -> I w.
Proof. intros X Y. assert (Z: I (cp n (negb s))). { destruct s; cbn [negb cp]. now apply Ip. apply Ip. apply Ii in X. exact X. }
 pose proof (Ia _ _ Y Z) as T. unfold I in *. rewrite !val_app in T. rewrite <- as_ in T. replace (m (val (cp n s)) (val (cp n (negb s)))) with e in T. now rewrite e_r in T.
 symmetry. destruct s; cbn [negb cp]. pose proof (pw_inv cw n) as Q. now rewrite val_app in Q. pose proof (pw_inv (inv_ cw) n) as Q. change (inv_ (inv_ cw)) with cw in Q. now rewrite val_app in Q. Qed.
Ltac go := first [assumption|(apply Ii; assumption)|(apply Ia; go)].
Definition u := [b;a]. Definition u' := [a';b'].
Definition x1 := u++u++u++[a']++u'++u'. Definition g3 := u++u++u++u++[a;a]++u++u++u++[b]. Definition g4 := u++u++u++u++[a;a;a]++u++u++u++[b].
Theorem star_one n1 s1 n1' s1' n2 s2 n2' s2' n3 s3 n3' s3' n4 s4 n4' s4' : I (inv_ cw) ->
 I (cp n1 s1++[a]++cp n1' s1') -> I (cp n2 s2++x1++cp n2' s2') -> I (cp n3 s3++g3++cp n3' s3') -> I (cp n4 s4++g4++cp n4' s4') -> H A /\ H B.
Proof. intros Hc P1 P2 P3 P4. apply cp_i in P1; auto. apply cp_r in P1; auto. apply cp_i in P2; auto. apply cp_r in P2; auto. apply cp_i in P3; auto. apply cp_r in P3; auto. apply cp_i in P4; auto. apply cp_r in P4; auto.
 assert (Hc': I cw) by (apply Ii in Hc; exact Hc). assert (U5: I (pw u 5)). { apply (Ir (x1++cw++[a])); [reflexivity|]. go. }
 assert (D: I (g4++inv_ g3)) by go. assert (U8: I (pw u 8)). { apply (Ir (inv_ (g4++inv_ g3)++inv_ (g4++inv_ g3)++g3++[a])); [reflexivity|]. go. }
 assert (U: I u). { apply (Ir (pw u 8++pw u 8++inv_ (pw u 5)++inv_ (pw u 5)++inv_ (pw u 5))); [reflexivity|]. go. }
 assert (IB: I [b]) by (apply (Ir (u++inv_ [a])); [reflexivity|]; go). unfold I in *. cbn in P1,IB. unfold let_ in *. cbn in P1,IB. rewrite e_r in P1,IB. split; assumption. Qed.
Definition lp := [k']++u++u++[b]++u'++u'++[k]. Definition l3 := [k';b;a;b;a;a;a]++[k;b;k';a;k;b;k']. Definition l4 := [k';b;a;b;a;a;a;a]++[k;b;k';a;k;b;k'].
Theorem light_star : H C -> I lp -> I l3 -> I l4 -> H A /\ H B.
Proof. intros HC P1 P3 P4. assert (K: I [k]) by (unfold I; cbn; unfold let_; cbn; now rewrite e_r).
 assert (X: I (u++u++[b]++u'++u')). { apply (Ir ([k]++lp++inv_ [k])); [reflexivity|]. go. }
 assert (Y: I ([b;a;b;a]++[b';a';b'])). { apply (Ir ([k]++l4++inv_ l3++inv_ [k])); [reflexivity|]. go. }
 assert (Z: I ([b;a;b;b]++[b';a';b'])). { apply (Ir (inv_ ([b;a;b;a]++[b';a';b'])++(u++u++[b]++u'++u')++[b;a;b;a]++[b';a';b'])); [reflexivity|]. go. }
 (* the subgroup contains g<A,B>g^-1 with g = BAB, which lies in <A,B> *)
 set (Y1:=[b;a;b;a]++[b';a';b']) in *. set (Z1:=[b;a;b;b]++[b';a';b']) in *.
 assert (IA: I [a]). { apply (Ir (inv_ Z1++inv_ Y1++inv_ Z1++Y1++Z1++Y1++Z1)); [reflexivity|]. go. }
 assert (IB: I [b]). { apply (Ir (inv_ Z1++inv_ Y1++inv_ Z1++Z1++Z1++Y1++Z1)); [reflexivity|]. go. }
 unfold I in *. cbn in IA,IB. unfold let_ in *. cbn in IA,IB. rewrite e_r in IA,IB. split; assumption. Qed.
End Group.
Print Assumptions star_one. Print Assumptions light_star.
