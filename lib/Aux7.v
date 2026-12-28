(* Question 7 : outils pour l'assemblage : signes, dependance continue du depart, listes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Ech Bloc1 Bloc4 Bloc7 Evt Lien1 Lien3 Lien4 Lien5 Lien6 Trois Aire Mono Nouv Pres Val7 Proche Entree. Require Ham. Import ListNotations. Open Scope R_scope.
(* changer les signes d'une solution *)
Lemma F_Fs s y : signes s -> y 6%nat = 1 -> y 7%nat = 1 -> forall i, (i<9)%nat -> F (Fs s y) i = Fs s (F y) i.
Proof. intros H Y6 Y7 i Hi. assert (E: forall i, (i<9)%nat -> F y i = Ham.Fh y i) by (intros k Hk; now apply Ham.F_h). rewrite Ham.F_h by (auto; exact Y6||exact Y7). transitivity (Fs s (Ham.Fh y) i). 2:{ unfold Fs. cas i 9%nat; try lia; now rewrite ?E by lia. }
 cas i 9%nat; try lia; unfold Fs; cbn [Ham.Fh]; Ham.hd; signs H; ring. Qed.
Lemma solB_Fs s f A B : signes s -> solB f A B -> (forall t, A<t<B -> f t 6%nat = 1 /\ f t 7%nat = 1) -> solB (fun t => Fs s (f t)) A B.
Proof. intros H S E t Ht i Hi. destruct (E t Ht) as [E6 E7]. rewrite (F_Fs s (f t) H E6 E7 i Hi). pose proof (S t Ht) as D. unfold Fs. cas i 9%nat; try lia; try (apply D; lia); apply (dsca (fun t => f t _)); apply D; lia. Qed.
(* fonctions continues au depart p *)
Definition proches (p s:mouvement) (d:R) := forall i, corps i -> Rabs (X s i 0-X p i 0)<=d /\ Rabs (Y s i 0-Y p i 0)<=d.
Section Pc.
Variable p : mouvement.
Definition Pc (g:mouvement->R) := forall e, 0<e -> exists d, 0<d /\ forall s, proches p s d -> Rabs (g s-g p)<=e.
Lemma pc_le d d' s : d<=d' -> proches p s d -> proches p s d'. Proof. intros L H i Hi. destruct (H i Hi). split; lra. Qed.
Lemma pc_X i : corps i -> Pc (fun s => X s i 0). Proof. intros Hi e e0. exists e. split; auto. intros s H. apply (H i Hi). Qed.
Lemma pc_Y i : corps i -> Pc (fun s => Y s i 0). Proof. intros Hi e e0. exists e. split; auto. intros s H. apply (H i Hi). Qed.
Lemma pc_cst c : Pc (fun _ => c). Proof. intros e e0. exists 1. split. lra. intros s _. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. lra. Qed.
Lemma pc_2 f g (h:R->R->R) : Pc f -> Pc g -> (forall e, 0<e -> exists d, 0<d /\ forall a b, Rabs (a-f p)<=d -> Rabs (b-g p)<=d -> Rabs (h a b-h (f p) (g p))<=e) -> Pc (fun s => h (f s) (g s)).
Proof. intros Hf Hg H e e0. destruct (H e e0) as [d [d0 K]]. destruct (Hf d d0) as [d1 [d1p K1]]. destruct (Hg d d0) as [d2 [d2p K2]]. exists (Rmin d1 d2). split. now apply Rmin_glb_lt. intros s Hs. apply K. apply K1. apply (pc_le (Rmin d1 d2)); auto. apply Rmin_l. apply K2. apply (pc_le (Rmin d1 d2)); auto. apply Rmin_r. Qed.
Lemma pc_add f g : Pc f -> Pc g -> Pc (fun s => f s+g s).
Proof. intros Hf Hg. apply (pc_2 f g (fun a b => a+b)); auto. intros e e0. exists (e/2). split. lra. intros a b Ha Hb. replace (a+b-(f p+g p)) with ((a-f p)+(b-g p)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma pc_sub f g : Pc f -> Pc g -> Pc (fun s => f s-g s).
Proof. intros Hf Hg. apply (pc_2 f g (fun a b => a-b)); auto. intros e e0. exists (e/2). split. lra. intros a b Ha Hb. replace (a-b-(f p-g p)) with ((a-f p)+-(b-g p)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. Qed.
Lemma pc_mul f g : Pc f -> Pc g -> Pc (fun s => f s*g s).
Proof. intros Hf Hg. apply (pc_2 f g (fun a b => a*b)); auto. intros e e0. set (M := Rabs (f p)+Rabs (g p)+1). assert (M0: 1<=M) by (unfold M; pose proof (Rabs_pos (f p)); pose proof (Rabs_pos (g p)); lra). exists (Rmin 1 (e/(2*M))). assert (Q: 0<e/(2*M)) by (apply Rdiv_lt_0_compat; lra). split. apply Rmin_glb_lt; lra. intros a b Ha Hb. set (d := Rmin 1 (e/(2*M))) in *. assert (D: d<=1 /\ d*(2*M)<=e). { split. apply Rmin_l. apply Rle_trans with (e/(2*M)*(2*M)). apply Rmult_le_compat_r. lra. apply Rmin_r. right. field. lra. }
 replace (a*b-f p*g p) with ((a-f p)*b+f p*(b-g p)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult. assert (Bb: Rabs b<=M). { replace b with ((b-g p)+g p) by ring. eapply Rle_trans; [apply Rabs_triang|]. unfold M. pose proof (Rabs_pos (f p)). lra. }
 assert (Rabs (a-f p)*Rabs b<=d*M) by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs (f p)*Rabs (b-g p)<=M*d) by (apply Rmult_le_compat; auto using Rabs_pos; unfold M; pose proof (Rabs_pos (g p)); lra). lra. Qed.
Lemma pc_comp f (h:R->R) : Pc f -> continuous h (f p) -> Pc (fun s => h (f s)).
Proof. intros Hf Hh e e0. destruct (eps_cont h (f p) e Hh e0) as [d [d0 K]]. destruct (Hf (d/2) ltac:(lra)) as [d1 [d1p K1]]. exists d1. split; auto. intros s Hs. apply Rlt_le,K. pose proof (K1 s Hs). lra. Qed.
Lemma pc_ec i j : corps i -> corps j -> Pc (fun s => ecart s i j 0).
Proof. intros Hi Hj. unfold ecart. apply (pc_comp (fun s => (X s j 0-X s i 0)^2+(Y s j 0-Y s i 0)^2) sqrt); [|apply continuous_sqrt]. cbn [pow]. apply pc_add; repeat apply pc_mul; try apply pc_cst; apply pc_sub; auto using pc_X,pc_Y. Qed.
Lemma pc_y0 : ecart p 2 3 0<>0 -> ecart p 1 3 0<>0 -> ecart p 1 2 0<>0 -> forall i, (i<9)%nat -> Pc (fun s => y0 s i).
Proof. intros n1 n2 n3 i Hi. assert (c1: corps 1) by (unfold corps; auto). assert (c2: corps 2) by (unfold corps; auto). assert (c3: corps 3) by (unfold corps; auto). pose proof (pc_ec 2 3 c2 c3) as e1. pose proof (pc_ec 1 3 c1 c3) as e2. pose proof (pc_ec 1 2 c1 c2) as e3.
 assert (Sq: forall f, Pc f -> Pc (fun s => sqrt (f s/2))) by (intros f Hf; apply (pc_comp (fun s => f s/2) sqrt); [|apply continuous_sqrt]; unfold Rdiv; apply pc_mul; auto; apply pc_cst).
 assert (Iv: forall f, Pc f -> f p<>0 -> Pc (fun s => /f s)) by (intros f Hf Nf; apply (pc_comp f Rinv); auto; now apply continuous_Rinv).
 cas i 9%nat; try lia; cbn [y0]; try apply pc_cst. unfold al1. apply Sq. apply pc_sub; auto. now apply pc_add. unfold al2. apply Sq. apply pc_sub; auto. now apply pc_add. unfold al3. apply Sq. apply pc_sub; auto. now apply pc_add. repeat apply pc_add; apply Iv; auto. Qed.
Lemma pc_all n (g:nat->mouvement->R) : (forall i, (i<n)%nat -> Pc (g i)) -> forall e, 0<e -> exists d, 0<d /\ forall s, proches p s d -> forall i, (i<n)%nat -> Rabs (g i s-g i p)<=e.
Proof. induction n as [|n IH]; intros H e e0. exists 1. split. lra. intros; lia. destruct (IH (fun i Hi => H i ltac:(lia)) e e0) as [d1 [d1p K1]]. destruct (H n ltac:(lia) e e0) as [d2 [d2p K2]]. exists (Rmin d1 d2). split. now apply Rmin_glb_lt. intros s Hs i Hi. destruct (Nat.eq_dec i n) as [->|ne]. apply K2. apply (pc_le (Rmin d1 d2)); auto. apply Rmin_r. apply K1. apply (pc_le (Rmin d1 d2)); auto. apply Rmin_l. lia. Qed.
Lemma pc_aire : Pc (fun s => Dy (Yn s 0)).
Proof. assert (c1: corps 1) by (unfold corps; auto). assert (c2: corps 2) by (unfold corps; auto). assert (c3: corps 3) by (unfold corps; auto). unfold Dy. cbn [Yn]. apply pc_sub; apply pc_mul; apply pc_sub; auto using pc_X,pc_Y. Qed.
End Pc.
(* fonctions bornees et lipschitziennes sur les boules *)
Definition LB (M:R) (g:vec->R) := exists b K, 0<=b /\ 0<=K /\ (forall x, brnv M x -> Rabs (g x)<=b) /\ forall x y D, 0<=D -> brnv M x -> brnv M y -> (forall i, (i<9)%nat -> Rabs (x i-y i)<=D) -> Rabs (g x-g y)<=K*D.
Lemma lb_co M i : 0<=M -> (i<9)%nat -> LB M (fun x => x i).
Proof. intros M0 Hi. exists M,1. split; auto. split. lra. split. intros x Hx. now apply Hx. intros x y D D0 _ _ H. rewrite Rmult_1_l. now apply H. Qed.
Lemma lb_F M i : 0<=M -> (i<9)%nat -> LB M (fun x => F x i).
Proof. intros M0 Hi. destruct (F_lip M M0) as [K [K0 L]]. exists (Rabs (F (fun _ => 0) i)+K*M),K. split. pose proof (Rabs_pos (F (fun _ => 0) i)). assert (0<=K*M) by now apply Rmult_le_pos. lra. split; auto. split.
 - intros x Hx. replace (F x i) with (F (fun _ => 0) i+(F x i-F (fun _ => 0) i)) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat_l. apply (L x (fun _ => 0) M); auto. intros j Hj. rewrite Rabs_R0. exact M0. intros j Hj. rewrite Rminus_0_r. now apply Hx.
 - intros x y D D0 Hx Hy H. now apply (L x y D). Qed.
Lemma lb_add M f g : LB M f -> LB M g -> LB M (fun x => f x+g x).
Proof. intros [b [K [b0 [K0 [B L]]]]] [b' [K' [b0' [K0' [B' L']]]]]. exists (b+b'),(K+K'). split. lra. split. lra. split. intros x Hx. eapply Rle_trans; [apply Rabs_triang|]. pose proof (B x Hx). pose proof (B' x Hx). lra. intros x y D D0 Hx Hy H. replace (f x+g x-(f y+g y)) with ((f x-f y)+(g x-g y)) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (L x y D D0 Hx Hy H). pose proof (L' x y D D0 Hx Hy H). lra. Qed.
Lemma lb_mul M f g : LB M f -> LB M g -> LB M (fun x => f x*g x).
Proof. intros [b [K [b0 [K0 [B L]]]]] [b' [K' [b0' [K0' [B' L']]]]]. exists (b*b'),(K*b'+b*K'). split. now apply Rmult_le_pos. split. apply Rplus_le_le_0_compat; now apply Rmult_le_pos. split. intros x Hx. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. intros x y D D0 Hx Hy H. replace (f x*g x-f y*g y) with ((f x-f y)*g x+f y*(g x-g y)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult. pose proof (L x y D D0 Hx Hy H). pose proof (L' x y D D0 Hx Hy H).
 assert (Rabs (f x-f y)*Rabs (g x)<=K*D*b') by (apply Rmult_le_compat; auto using Rabs_pos). assert (Rabs (f y)*Rabs (g x-g y)<=b*(K'*D)) by (apply Rmult_le_compat; auto using Rabs_pos). lra. Qed.
(* produit des trois lettres, et sa derivee le long du champ *)
Definition Pa (x:vec) := x 0%nat*x 2%nat*x 4%nat.
Definition dPa (x:vec) := (F x 0%nat*x 2%nat+x 0%nat*F x 2%nat)*x 4%nat+x 0%nat*x 2%nat*F x 4%nat.
Lemma d_Pa f A B t : solB f A B -> A<t<B -> is_derive (fun t => Pa (f t)) t (dPa (f t)).
Proof. intros S Ht. unfold Pa,dPa. apply (dmul (fun t => f t 0%nat*f t 2%nat) (fun t => f t 4%nat)); [|apply S; auto; lia]. apply (dmul (fun t => f t 0%nat) (fun t => f t 2%nat)); apply S; auto; lia. Qed.
Lemma lb_Pa M : 0<=M -> LB M Pa. Proof. intro H. unfold Pa. repeat apply lb_mul; apply lb_co; auto; lia. Qed.
Lemma lb_dPa M : 0<=M -> LB M dPa. Proof. intro H. unfold dPa. assert (C: forall i, (i<9)%nat -> LB M (fun x => x i)) by (intros; now apply lb_co). assert (G: forall i, (i<9)%nat -> LB M (fun x => F x i)) by (intros; now apply lb_F). apply lb_add; [apply lb_mul; [apply lb_add; apply lb_mul|]|apply lb_mul; [apply lb_mul|]]; (apply C || apply G); lia. Qed.
(* listes *)
Lemma remonte {A B} (g:A->B) (Q:A->Prop) (l:list B) : NoDup l -> (forall w, In w l -> exists v, Q v /\ g v = w) -> exists l', NoDup l' /\ length l' = length l /\ forall v, In v l' -> Q v /\ In (g v) l.
Proof. induction l as [|w r IH]; intros N H. exists []. split. constructor. split; auto. intros v []. inversion N as [|? ? Nw Nr]; subst. destruct (IH Nr (fun w' Hw => H w' (or_intror Hw))) as [l' [N' [L' K']]]. destruct (H w (or_introl eq_refl)) as [v [Qv Ev]]. exists (v::l'). split; [|split].
 - constructor; auto. intro I. apply K' in I as [_ I]. rewrite Ev in I. now apply Nw. - simpl. now rewrite L'. - intros v' [<-|I]. split; auto. left. auto. destruct (K' v' I). split; auto. now right. Qed.
Lemma retour (g:R->R) (Q:R->Prop) (l:list R) : (forall u v, Q u -> Q v -> g u = g v -> u = v) -> exists l', (length l'<=length l)%nat /\ forall u, Q u -> In (g u) l -> In u l'.
Proof. intro J. induction l as [|w r [l' [L' K']]]. exists []. split; auto. destruct (classic (exists u, Q u /\ g u = w)) as [[u [Qu Eu]]|N].
 - exists (u::l'). split. simpl. lia. intros v Qv [E|I]. left. apply J; auto. congruence. right. now apply K'.
 - exists l'. split. simpl. lia. intros v Qv [E|I]. exfalso. apply N. exists v. auto. now apply K'. Qed.
Lemma apres (l:list R) T : 0<T -> (forall u, In u l -> u<T) -> exists a, 0<a<T /\ forall u, In u l -> u<a.
Proof. intro T0. induction l as [|w r IH]; intro H. exists (T/2). split. lra. intros u []. destruct (IH (fun u Hu => H u (or_intror Hu))) as [a [Ha Ka]]. pose proof (H w (or_introl eq_refl)) as Hw. exists (Rmax a ((w+T)/2)). split. split. eapply Rlt_le_trans; [|apply Rmax_l]. lra. apply Rmax_lub_lt; lra. intros u [<-|I]. eapply Rlt_le_trans; [|apply Rmax_r]. lra. eapply Rlt_le_trans; [apply Ka; auto|apply Rmax_l]. Qed.
Lemma cont_n (f:R->vec) t n e : 0<e -> (forall i, (i<n)%nat -> continuous (fun t => f t i) t) -> exists d, 0<d /\ forall w, Rabs (w-t)<d -> forall i, (i<n)%nat -> Rabs (f w i-f t i)<=e.
Proof. intro e0. induction n as [|n IH]; intro H. exists 1. split. lra. intros; lia. destruct (IH (fun i Hi => H i ltac:(lia))) as [d1 [d1p K1]]. destruct (eps_cont (fun t => f t n) t e (H n ltac:(lia)) e0) as [d2 [d2p K2]]. exists (Rmin d1 d2). split. now apply Rmin_glb_lt. intros w Hw i Hi. pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2). destruct (Nat.eq_dec i n) as [->|ne]. apply Rlt_le,K2. lra. apply K1. lra. lia. Qed.
Lemma cont_LB (g:vec->R) M (f:R->vec) t : 0<=M -> LB (M+1) g -> brnv M (f t) -> (forall i, (i<9)%nat -> continuous (fun t => f t i) t) -> continuous (fun t => g (f t)) t.
Proof. intros M0 [b [K [b0 [K0 [_ L]]]]] Bt C. apply filterlim_locally. intro e. pose proof (cond_pos e) as ep. set (d := Rmin 1 (e/(2*(K+1)))). assert (Q: 0<e/(2*(K+1))) by (apply Rdiv_lt_0_compat; lra). assert (Dd: 0<d /\ d<=1 /\ d*(2*(K+1))<=e). { unfold d. split. apply Rmin_glb_lt; lra. split. apply Rmin_l. apply Rle_trans with (e/(2*(K+1))*(2*(K+1))). apply Rmult_le_compat_r. lra. apply Rmin_r. right. field. lra. }
 destruct (cont_n f t 9 d ltac:(lra) C) as [r [r0 Hr]]. exists (mkposreal r r0). intros w Hw. change (Rabs (g (f w)-g (f t))<e). assert (Bw: brnv (M+1) (f w)). { intros i Hi. replace (f w i) with ((f w i-f t i)+f t i) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (Hr w Hw i Hi). pose proof (Bt i Hi). lra. }
 assert (Bt': brnv (M+1) (f t)) by (intros i Hi; pose proof (Bt i Hi); lra). eapply Rle_lt_trans; [apply (L (f w) (f t) d); auto; try lra; intros i Hi; apply Hr; auto|]. nra. Qed.
