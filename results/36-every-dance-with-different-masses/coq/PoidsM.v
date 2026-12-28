(* Les poids : deux corps de poids voisins de 1 et un corps de poids voisin de 1/2. L'indice l (1, 2 ou 3) dit lequel des trois noms locaux porte le corps leger. Constantes en boules, valables pour tous les poids proches. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM Code6M ConstM Depart6M Norm6M FiguresM.
Import ListNotations. Open Scope R_scope.
Lemma D1 : (zz Sc_ = zz P_-24)%Z. Proof. vm_compute; reflexivity. Qed.
Lemma D2 : (40<=zz P_)%Z. Proof. vm_compute. discriminate. Qed.
Definition nom (l:nat) : ms := match l with 1%nat => Poids (1/2) 1 1 | 2%nat => Poids 1 (1/2) 1 | _ => Poids 1 1 (1/2) end.
(* tolerance sur les poids *)
Definition eps0 : R := /IZR (2^92).
Definition proche (mu nu:ms) := Rabs (m1 mu-m1 nu)<=eps0 /\ Rabs (m2 mu-m2 nu)<=eps0 /\ Rabs (m3 mu-m3 nu)<=eps0.
Lemma e00 : 0<eps0. Proof. unfold eps0. apply Rinv_0_lt_compat,IZR_lt. reflexivity. Qed.
Lemma e01 : eps0<=/1000. Proof. unfold eps0. apply Rinv_le_contravar. lra. apply IZR_le. vm_compute. discriminate. Qed.
Lemma e02 : 4*eps0 = /IZR (2^90). Proof. unfold eps0. replace (2^92)%Z with (4*2^90)%Z by reflexivity. rewrite mult_IZR. field. apply not_0_IZR. discriminate. Qed.
Lemma proche_pms k mu nu : proche mu nu -> proche (pms k mu) (pms k nu). Proof. intros [a [b c]]. destruct k as [|[|[|[|k]]]]; unfold proche; cbn [pms m1 m2 m3]; auto. Qed.
Lemma proche_rms mu nu : proche mu nu -> proche (rms mu) (rms nu). Proof. intros [a [b c]]. unfold proche; cbn [rms m1 m2 m3]; auto. Qed.
Lemma proche_pos mu l : proche mu (nom l) -> pos_ms mu.
Proof. intros [a [b c]]. pose proof e01 as e. apply Rabs_le_between in a,b,c. unfold pos_ms. destruct l as [|[|[|l]]]; cbn [nom m1 m2 m3] in *; lra. Qed.
(* le corps leger suit les echanges de noms *)
Lemma nom_pms k l : lt2 k -> (l = 1 \/ l = 2 \/ l = 3)%nat -> pms k (nom l) = nom (tau k l). Proof. intros [->|[->| ->]] [->|[->| ->]]; reflexivity. Qed.
Lemma proche_evo ks : forall mu l, proche mu (nom l) -> (l = 1 \/ l = 2 \/ l = 3)%nat -> (forall k, In k ks -> lt2 k) -> proche (evo mu ks) (nom (fold_left (fun l k => tau k l) ks l)).
Proof. induction ks as [|k r IH]; intros mu l H Hl Hk; cbn [evo fold_left]; auto. apply IH. rewrite <- nom_pms by (auto; apply Hk; now left). now apply proche_pms. assert (K: lt2 k) by (apply Hk; now left). destruct K as [->|[->| ->]]; destruct Hl as [->|[->| ->]]; cbn; auto. intros x Hx. apply Hk. now right. Qed.
Lemma presque_ok mu l : proche mu (nom l) -> (l = 1 \/ l = 2 \/ l = 3)%nat -> presque mu (cz_ l).
Proof. intros [a [b c]] Hl p q. rewrite <- e02. pose proof e00 as e. apply Rabs_le_between in a,b,c. apply Rabs_le_between.
 destruct Hl as [->|[->| ->]]; destruct p,q; cbn [cz_ nom m1 m2 m3 cr] in *; match goal with |- context [IZR (zz ?x)] => let v := eval vm_compute in (zz x) in change (zz x) with v end; lra. Qed.
Lemma U_ : Num.un P_ = IZR (2^124). Proof. reflexivity. Qed.
Lemma bc_ok x c x0 : Rabs (x-x0)<=64*eps0 -> Rabs (x0*IZR (2^124)-IZR (zz c))<=1 -> inb P_ Sc_ x (bc c).
Proof. intros H H0. unfold bc. apply (mk_ok P_ Sc_ D1 D2). rewrite U_. change (zz 549755813888%bigZ) with (2^38+2^38)%Z. assert (Q: 64*eps0*IZR (2^124) = IZR (2^38)). { unfold eps0. replace (2^124)%Z with (2^92*2^32)%Z by reflexivity. replace (2^38)%Z with (64*2^32)%Z by reflexivity. rewrite !mult_IZR. field. apply not_0_IZR. discriminate. }
 assert (P0: 0<IZR (2^124)) by (apply IZR_lt; reflexivity). replace (x*IZR (2^124)-IZR (zz c)) with ((x-x0)*IZR (2^124)+(x0*IZR (2^124)-IZR (zz c))) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult,(Rabs_right (IZR (2^124))) by lra. rewrite plus_IZR. apply Rplus_le_compat.
 rewrite <- Q. apply Rmult_le_compat_r; lra. eapply Rle_trans; [exact H0|]. apply IZR_le. vm_compute. discriminate. Qed.
Lemma prod_e a b a0 b0 : Rabs (a-a0)<=eps0 -> Rabs (b-b0)<=eps0 -> 0<=a0<=1 -> 0<=b0<=1 -> Rabs (a*b-a0*b0)<=3*eps0.
Proof. intros Ha Hb A B. pose proof e00 as e. pose proof e01 as e'. replace (a*b-a0*b0) with ((a-a0)*b0+((b-b0)*a0+(a-a0)*(b-b0))) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (Rabs_triang ((b-b0)*a0) ((a-a0)*(b-b0))) as T. rewrite !Rabs_mult in *. rewrite (Rabs_right a0),(Rabs_right b0) in * by lra.
 pose proof (Rabs_pos (a-a0)). pose proof (Rabs_pos (b-b0)). assert (Rabs (a-a0)*b0<=eps0*1) by (apply Rmult_le_compat; lra). assert (Rabs (b-b0)*a0<=eps0*1) by (apply Rmult_le_compat; lra). assert (Rabs (a-a0)*Rabs (b-b0)<=eps0*1) by (apply Rmult_le_compat; lra). lra. Qed.
Lemma konok_ok mu l : proche mu (nom l) -> (l = 1 \/ l = 2 \/ l = 3)%nat -> konok P_ Sc_ mu (Ko_ l).
Proof. intros H Hl. pose proof (proche_pos mu l H) as [a0 [b0 c0]]. destruct H as [a [b c]]. pose proof e00 as e. pose proof e01 as e'.
 assert (R1: 0<=m1 (nom l)<=1 /\ 0<=m2 (nom l)<=1 /\ 0<=m3 (nom l)<=1) by (destruct Hl as [->|[->| ->]]; cbn [nom m1 m2 m3]; lra). destruct R1 as [r1 [r2 r3]].
 pose proof (prod_e _ _ _ _ a b r1 r2) as q12. pose proof (prod_e _ _ _ _ a c r1 r3) as q13. pose proof (prod_e _ _ _ _ b c r2 r3) as q23.
 assert (S: m1 (nom l)+m2 (nom l)+m3 (nom l) = 5/2) by (destruct Hl as [->|[->| ->]]; cbn [nom m1 m2 m3]; lra).
 assert (Z: m1 (nom l)*m2 (nom l)*m3 (nom l) = 1/2) by (destruct Hl as [->|[->| ->]]; cbn [nom m1 m2 m3]; lra).
 assert (hh: Rabs (ph mu-/5)<=64*eps0). { unfold ph,tot. set (M := m1 mu+m2 mu+m3 mu). assert (D: Rabs (M-5/2)<=3*eps0). { rewrite <- S. unfold M. replace (m1 mu+m2 mu+m3 mu-(m1 (nom l)+m2 (nom l)+m3 (nom l))) with ((m1 mu-m1 (nom l))+((m2 mu-m2 (nom l))+(m3 mu-m3 (nom l)))) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (Rabs_triang (m2 mu-m2 (nom l)) (m3 mu-m3 (nom l))). lra. }
   apply Rabs_le_between in D. assert (M2: 2<=M<=3) by lra. replace (/(2*M)-/5) with ((5/2-M)*/(5*M)) by (field; lra). rewrite Rabs_mult,(Rabs_right (/(5*M))) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). apply Rle_trans with (3*eps0*1). apply Rmult_le_compat. apply Rabs_pos. apply Rlt_le,Rinv_0_lt_compat; lra. apply Rabs_le_between; lra. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. lra. }
 assert (ee: Rabs (pe mu-4)<=64*eps0). { unfold pe. set (T := m1 mu*m2 mu*m3 mu). assert (D: Rabs (T-1/2)<=5*eps0). { rewrite <- Z. unfold T. replace (m1 mu*m2 mu*m3 mu-m1 (nom l)*m2 (nom l)*m3 (nom l)) with ((m1 mu*m2 mu-m1 (nom l)*m2 (nom l))*m3 mu+(m1 (nom l)*m2 (nom l))*(m3 mu-m3 (nom l))) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult.
     assert (m3 mu<=1+eps0) by (apply Rabs_le_between in c; lra). rewrite (Rabs_right (m3 mu)),(Rabs_right (m1 (nom l))),(Rabs_right (m2 (nom l))) by lra. assert (X1: Rabs (m1 mu*m2 mu-m1 (nom l)*m2 (nom l))*m3 mu<=3*eps0*(1+/1000)) by (apply Rmult_le_compat; [apply Rabs_pos|lra|exact q12|lra]).
     assert (X2: m1 (nom l)*m2 (nom l)*Rabs (m3 mu-m3 (nom l))<=1*eps0). { apply Rmult_le_compat; [apply Rmult_le_pos; lra|apply Rabs_pos| |exact c]. rewrite <- (Rmult_1_l 1). apply Rmult_le_compat; lra. } lra. }
   apply Rabs_le_between in D. assert (T2: 2/5<=T) by lra. replace (2/T-4) with ((1/2-T)*(4*/T)) by (field; lra). rewrite Rabs_mult. assert (iT: 0</T<=5/2). { split. apply Rinv_0_lt_compat; lra. replace (5/2) with (/(2/5)) by lra. apply Rinv_le_contravar; lra. } rewrite (Rabs_right (4*/T)) by lra. apply Rle_trans with (5*eps0*10). apply Rmult_le_compat; [apply Rabs_pos|lra|apply Rabs_le_between; lra|lra]. lra. }
 assert (N: forall z1 z2 c x0, x0 = z1 -> IZR z2 = z1*IZR (2^124) -> zz c = z2 -> Rabs (x0*IZR (2^124)-IZR (zz c))<=1). { intros z1 z2 k x0 -> E1 E2. rewrite E2,E1. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. lra. }
 assert (Nu: forall x0, x0 = 1 -> Rabs (x0*IZR (2^124)-IZR (zz un_))<=1) by (intros x0 E; apply (N 1 (2^124)%Z un_ x0 E); [ring|vm_compute; reflexivity]).
 assert (Nd: forall x0, x0 = 1/2 -> Rabs (x0*IZR (2^124)-IZR (zz de_))<=1) by (intros x0 E; apply (N (1/2) (2^123)%Z de_ x0 E); [replace (2^124)%Z with (2*2^123)%Z by reflexivity; rewrite mult_IZR; field|vm_compute; reflexivity]).
 assert (Nt: forall x0, x0 = 3/2 -> Rabs (x0*IZR (2^124)-IZR (zz td_))<=1) by (intros x0 E; apply (N (3/2) (3*2^123)%Z td_ x0 E); [replace (2^124)%Z with (2*2^123)%Z by reflexivity; rewrite !mult_IZR; field|vm_compute; reflexivity]).
 assert (Nq: Rabs (4*IZR (2^124)-IZR (zz qu_))<=1) by (apply (N 4 (4*2^124)%Z qu_ 4 eq_refl); [rewrite mult_IZR; reflexivity|vm_compute; reflexivity]).
 assert (Nc: Rabs (/5*IZR (2^124)-IZR (zz ci_))<=1). { replace (IZR (zz ci_)) with ((IZR (2^124)-1)/5). replace (/5*IZR (2^124)-(IZR (2^124)-1)/5) with (/5) by field. rewrite Rabs_right; lra. assert (E: (2^124-1 = 5*zz ci_)%Z) by (vm_compute; reflexivity). rewrite <- minus_IZR,E,mult_IZR. field. }
 assert (A2: forall x y x0 y0, Rabs (x-x0)<=3*eps0 -> Rabs (y-y0)<=3*eps0 -> Rabs ((x+y)-(x0+y0))<=64*eps0). { intros x y x0 y0 X Y. replace (x+y-(x0+y0)) with ((x-x0)+(y-y0)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
 pose proof (A2 _ _ _ _ q12 q23) as qq. pose proof (A2 _ _ _ _ q12 q13) as qs. assert (B3: forall x, x<=3*eps0 -> x<=64*eps0) by (intros; lra). apply B3 in q12,q13,q23.
 destruct Hl as [->|[->| ->]]; cbn [nom m1 m2 m3] in *; constructor; cbn [Ko_ kp ku kv kq ks kh ke]; unfold p12,p13,p23,pq,ps_; first [exact (bc_ok _ _ _ hh Nc)|exact (bc_ok _ _ _ ee Nq)|eapply bc_ok; [eassumption|]; first [apply Nu; lra|apply Nd; lra|apply Nt; lra]]. Qed.
