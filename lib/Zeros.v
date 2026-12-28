(* Compter les zeros d'une fonction sur un intervalle ]a,b]. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FinFun Ranalysis5. From Coquelicot Require Import Coquelicot.
Import ListNotations. Open Scope R_scope.
Definition zer (g:R->R) (a b:R) (k:nat) := exists l, length l = k /\ NoDup l /\ forall t, In t l <-> (a<t<=b /\ g t = 0).
Lemma NoDup_app2 {A} (l l':list A) : NoDup l -> NoDup l' -> (forall x, In x l -> ~In x l') -> NoDup (l++l').
Proof. induction l as [|x l IH]; intros N N' D; simpl; auto. inversion N; subst. constructor. intro I. apply in_app_or in I. destruct I as [I|I]; auto. apply (D x); auto. now left. apply IH; auto. intros y Hy. apply D. now right. Qed.
Lemma zer_app g a b c k k' : a<=b -> b<=c -> zer g a b k -> zer g b c k' -> zer g a c (k+k').
Proof. intros ab bc [l [L [N H]]] [l' [L' [N' H']]]. exists (l++l'). split. rewrite app_length. lia. split.
 - apply NoDup_app2; auto. intros x I I'. apply H in I. apply H' in I'. lra.
 - intro t. rewrite in_app_iff,H,H'. split. intros [[A B]|[A B]]; split; auto; lra. intros [A B]. destruct (Rle_dec t b); [left|right]; split; auto; lra. Qed.
Lemma zer_0 g a b : (forall t, a<t<=b -> g t <> 0) -> zer g a b 0.
Proof. intro H. exists []. split; auto. split. constructor. intro t. split. contradiction. intros [A B]. exact (H t A B). Qed.
Lemma zer_1 g a b x : a<x<=b -> g x = 0 -> (forall t, a<t<=b -> g t = 0 -> t = x) -> zer g a b 1.
Proof. intros Hx G U. exists [x]. split; auto. split. constructor; [auto|constructor]. intro t. split. intros [<-|[]]; auto. intros [A B]. left. symmetry. now apply U. Qed.
Lemma zer_ext g g' a b k : (forall t, a<t<=b -> g t = g' t) -> zer g a b k -> zer g' a b k.
Proof. intros E [l [L [N H]]]. exists l. split; auto. split; auto. intro t. rewrite H. split; intros [A B]; split; auto. now rewrite <- E. now rewrite E. Qed.
Lemma zer_u g a b k k' : zer g a b k -> zer g a b k' -> k = k'.
Proof. intros [l [L [N H]]] [l' [L' [N' H']]]. subst. apply Nat.le_antisymm; apply NoDup_incl_length; auto; intros t Ht; [apply H',H|apply H,H']; auto. Qed.
Lemma zer_affine g a b k c d : 0<c -> zer g a b k -> zer (fun t => g ((t-d)/c)) (c*a+d) (c*b+d) k.
Proof. intros C [l [L [N H]]]. exists (map (fun t => c*t+d) l). split. now rewrite map_length. split.
 - apply Injective_map_NoDup; auto. intros x y E. nra. - intro t. rewrite in_map_iff. split.
   + intros [x [<- I]]. apply H in I as [A B]. split. split; nra. replace ((c*x+d-d)/c) with x by (field; lra). auto.
   + intros [A B]. exists ((t-d)/c). split. field; lra. apply H. split; auto. assert (t = c*((t-d)/c)+d) by (field; lra). set (u := (t-d)/c) in *. split; nra. Qed.
Lemma zer_scal g a b k c : c<>0 -> zer g a b k -> zer (fun t => c*g t) a b k.
Proof. intros C [l [L [N H]]]. exists l. split; auto. split; auto. intro t. rewrite H. split; intros [A B]; split; auto. rewrite B. ring. apply Rmult_integral in B. tauto. Qed.
(* fonction de derivee de signe constant : au plus un zero, detecte par les signes aux bouts *)
Definition ind (s:bool) (x:R) : nat := if s then (if Rle_dec x 0 then 1 else 0)%nat else (if Rle_dec 0 x then 1 else 0)%nat.
Lemma ind_opp s x : ind s (-x) = ind (negb s) x. Proof. unfold ind. destruct s; simpl; repeat destruct Rle_dec; auto; lra. Qed.
Lemma ind_scal s x c : 0<c -> ind s (c*x) = ind s x. Proof. intro C. unfold ind. destruct s; repeat destruct Rle_dec; auto; exfalso; nra. Qed.
Lemma ind_le s x : (ind s x<=1)%nat. Proof. unfold ind. destruct s; destruct Rle_dec; lia. Qed.
Lemma decr g dg a b : (forall t, a<=t<=b -> is_derive g t (dg t)) -> (forall t, a<=t<=b -> dg t<0) -> forall x y, a<=x -> x<y -> y<=b -> g y<g x.
Proof. intros D N x y ax xy yb. destruct (MVT_gen g x y dg) as [c [Hc E]]. - intros z Hz. rewrite Rmin_left,Rmax_right in Hz by lra. apply D; lra. - intros z Hz. rewrite Rmin_left,Rmax_right in Hz by lra. apply continuity_pt_filterlim. apply (ex_derive_continuous g). exists (dg z). apply D; lra.
 - rewrite Rmin_left,Rmax_right in Hc by lra. pose proof (N c ltac:(lra)). nra. Qed.
Lemma zer_decr g dg a b : a<=b -> (forall t, a<=t<=b -> is_derive g t (dg t)) -> (forall t, a<=t<=b -> dg t<0) -> exists k, zer g a b k /\ ind true (g b) = (ind true (g a)+k)%nat.
Proof. intros ab D N. pose proof (decr g dg a b D N) as M. destruct (Rle_dec (g a) 0) as [A|A].
 - exists 0%nat. split. + apply zer_0. intros t Ht Z. pose proof (M a t ltac:(lra) ltac:(lra) ltac:(lra)). lra.
   + unfold ind. destruct (Rle_dec (g b) 0) as [B|B]; destruct (Rle_dec (g a) 0); try lia; try contradiction. exfalso. destruct (Req_dec a b) as [->|n]; [lra|]. pose proof (M a b ltac:(lra) ltac:(lra) ltac:(lra)). lra.
 - destruct (Rle_dec (g b) 0) as [B|B].
   + assert (a<b) by (destruct (Req_dec a b) as [->|n]; lra). exists 1%nat. split; [|unfold ind; destruct (Rle_dec (g b) 0); destruct (Rle_dec (g a) 0); auto; contradiction].
     assert (Z: exists x, a<x<=b /\ g x = 0). { destruct (Req_dec (g b) 0) as [E|E]. exists b. split; auto; lra. destruct (IVT_interv (fun t => -g t) a b) as [z [Hz Ez]]; try lra.
       intros t Ht. apply (continuity_pt_opp g). apply continuity_pt_filterlim. apply (ex_derive_continuous g). exists (dg t). now apply D. exists z. assert (z<>a) by (intros ->; lra). split; lra. }
     destruct Z as [x [Hx Gx]]. apply (zer_1 g a b x Hx Gx). intros t Ht Gt. destruct (Rtotal_order t x) as [q|[q|q]]; auto; exfalso. pose proof (M t x ltac:(lra) q ltac:(lra)). lra. pose proof (M x t ltac:(lra) q ltac:(lra)). lra.
   + exists 0%nat. split; [|unfold ind; destruct (Rle_dec (g b) 0); destruct (Rle_dec (g a) 0); auto; contradiction]. apply zer_0. intros t Ht Z. destruct (Req_dec t b) as [->|n]. lra. pose proof (M t b ltac:(lra) ltac:(lra) ltac:(lra)). lra. Qed.
Lemma zer_opp g a b k : zer (fun t => -g t) a b k -> zer g a b k. Proof. intros [l [L [N H]]]. exists l. split; auto. split; auto. intro t. rewrite H. split; intros [A B]; split; auto; lra. Qed.
(* la regle de comptage : (n,s) devient (n',s') ; le total n + ind s (g) augmente du nombre de zeros *)
Definition sg (s:bool) (x:R) := if s then 0<x else x<0.
Definition avance (x x':nat*bool) (g:R->R) (a b:R) := exists k, zer g a b k /\ (fst x+ind (snd x) (g a)+k = fst x'+ind (snd x') (g b))%nat.
Lemma av_signe n s t g a b : a<=b -> (forall z, a<=z<=b -> sg t (g z)) -> avance (n,s) (if Bool.eqb s t then (n,s) else (S n,t)) g a b.
Proof. intros ab H. exists 0%nat. split. - apply zer_0. intros z Hz E. pose proof (H z ltac:(lra)) as K. rewrite E in K. destruct t; simpl in K; lra.
 - pose proof (H a ltac:(lra)) as Ka. pose proof (H b ltac:(lra)) as Kb. destruct s,t; simpl in *; unfold ind; repeat destruct Rle_dec; try lra; lia. Qed.
Lemma av_pente n s g dg a b : a<=b -> (forall z, a<=z<=b -> is_derive g z (dg z)) -> (forall z, a<=z<=b -> sg (negb s) (dg z)) -> avance (n,s) (n,s) g a b.
Proof. intros ab D H. destruct s; simpl in H. - destruct (zer_decr g dg a b ab D H) as [k [Z E]]. exists k. split; auto. cbn [fst snd]. lia.
 - destruct (zer_decr (fun t => -g t) (fun t => -dg t) a b ab) as [k [Z E]]. intros z Hz. apply (is_derive_opp (V:=R_NormedModule) g). auto. intros z Hz. pose proof (H z Hz). lra. exists k. split. now apply zer_opp. rewrite !ind_opp in E. cbn [negb fst snd] in *. lia. Qed.
Lemma av_app x x' x'' g a b c : a<=b -> b<=c -> avance x x' g a b -> avance x' x'' g b c -> avance x x'' g a c.
Proof. intros ab bc [k [Z E]] [k' [Z' E']]. exists (k+k')%nat. split. now apply (zer_app g a b c). lia. Qed.
Lemma av_0 x g a : avance x x g a a. Proof. exists 0%nat. split. apply zer_0. intros; lra. lia. Qed.
