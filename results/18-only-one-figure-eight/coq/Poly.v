(* Polynomes a n variables X 0 .. X (n-1), |X i| <= 1, tronques au degre total D, coefficients entiers en virgule fixe 2^-56, avec une marge d'erreur. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4. Import ListNotations. Open Scope R_scope.
Definition P := 56%bigZ. Definition Pn := 56%bigN.
Notation zr := (list BigZ.t).
Section Code. Local Open Scope bigZ_scope.
Fixpoint pt (n:nat) : Type := match n with O => BigZ.t | S n => list (pt n) end.
Definition z_ (n:nat) : pt n := match n with O => 0 | S _ => [] end.
Fixpoint somz (l:zr) : BigZ.t := match l with [] => 0 | a::l => a+somz l end.
Fixpoint addz (x y:zr) : zr := match x,y with a::x,b::y => (a+b)::addz x y | [],_ => y | _,[] => x end.
Fixpoint queue (nx ny:zr) (n:nat) : BigZ.t := match nx with [] => 0 | a::nx => match skipn n ny with [] => queue nx ny (pred n) | l => a*somz l+queue nx ny (pred n) end end.
(* normes par degre *)
Fixpoint gr (n:nat) : pt n -> zr := match n with O => fun c => [BigZ.abs c] | S n => fix f (l:list (pt n)) : zr := match l with [] => [] | p::l => addz (gr n p) (0::f l) end end.
(* a + x y, tronque au degre D *)
Section Lev. Context {A:Type} (m:nat->A->A->A->A) (z:A).
Fixpoint inn (D:nat) (xi:A) (y a:list A) {struct y} : list A := match y with [] => a | yj::y => match a with [] => m D xi yj z::match D with O => [] | S D => inn D xi y [] end | h::t => m D xi yj h::match D with O => t | S D => inn D xi y t end end end.
Fixpoint out (D:nat) (x y a:list A) {struct x} : list A := match x with [] => a | xi::x => match inn D xi y a with [] => [] | h::t => h::match D with O => t | S D => out D x y t end end end.
End Lev.
Fixpoint mac (n:nat) : nat -> pt n -> pt n -> pt n -> pt n := match n with O => fun _ x y a => a+x*y | S n => out (mac n) (z_ n) end.
Fixpoint pmap (n:nat) (f:BigZ.t->BigZ.t) : pt n -> pt n := match n with O => f | S n => map (pmap n f) end.
Fixpoint nbr (n:nat) : pt n -> BigZ.t := match n with O => fun _ => 1 | S n => fun l => somz (map (nbr n) l) end.
Section L2. Context {A:Type} (f:A->A->A) (g:A->A).
Fixpoint zip (x y:list A) : list A := match x,y with a::x,b::y => f a b::zip x y | [],_ => map g y | _,[] => x end.
End L2.
Fixpoint padd (n:nat) : pt n -> pt n -> pt n := match n with O => BigZ.add | S n => fix f x y := match x,y with a::x,b::y => padd n a b::f x y | [],_ => y | _,[] => x end end.
Fixpoint psub (n:nat) : pt n -> pt n -> pt n := match n with O => BigZ.sub | S n => zip (psub n) (pmap n BigZ.opp) end.
Fixpoint ptr (n:nat) : nat -> pt n -> pt n := match n with O => fun _ p => p | S n => fix f D (l:list (pt n)) {struct l} : list (pt n) := match l with [] => [] | p::l => ptr n D p::match D with O => [] | S D => f D l end end end.
Fixpoint pc0 (n:nat) : pt n -> BigZ.t := match n with O => fun c => c | S n => fun l => match l with [] => 0 | p::_ => pc0 n p end end.
Fixpoint pcst (n:nat) (c:BigZ.t) : pt n := match n with O => c | S n => [pcst n c] end.
Fixpoint pvar (n i:nat) (c:BigZ.t) : pt n := match n with O => 0 | S n => if Nat.eqb i n then [z_ n;pcst n c] else [pvar n i c] end.
Record tm (n:nat) := Tm { co:pt n; no:zr; tn:BigZ.t; er:BigZ.t }.
Global Arguments Tm {n}. Global Arguments co {n}. Global Arguments no {n}. Global Arguments tn {n}. Global Arguments er {n}.
Section Nv. Context {n:nat}.
Definition fin (A:pt n) (e:BigZ.t) := let g := gr n A in Tm A g (somz g) e.
Definition dcl (c:BigZ.t) : BigZ.t := BigZ.shiftr c P. Definition dvn (a d c:BigZ.t) : BigZ.t := c*a/d.
Definition finir (A:pt n) (E:BigZ.t) := fin (pmap n dcl A) (BigZ.shiftr E P+2+nbr n A).
Fixpoint dotp (D:nat) (X Y:list (tm n)) (A:pt n) (E:BigZ.t) : tm n := match X,Y with x::X,y::Y => dotp D X Y (mac n D (co x) (co y) A) (E+(queue (no x) (no y) (S D)+((tn x+er x)*er y+tn y*er x))) | _,_ => finir A E end.
Definition tdot (D:nat) (X Y:list (tm n)) := dotp D X Y (z_ n) 0.
Definition tdots (ds:list nat) (X Y:list (tm n)) := dotp (nth (pred (length X)) ds 0%nat) X Y (z_ n) 0.
Definition tad (x y:tm n) := fin (padd n (co x) (co y)) (er x+er y).
Definition tsu (x y:tm n) := fin (psub n (co x) (co y)) (er x+er y).
Definition tsc (c:BigZ.t) (x:tm n) := fin (pmap n (BigZ.mul c) (co x)) (BigZ.abs c*er x).
Definition tfa (c:Z) (x:tm n) := tsc (BigZ.of_Z c) x.
(* h/(k+1), h = a/2^b *)
Definition tnx (a b:BigZ.t) (k:nat) (x:tm n) := let d := BigZ.shiftl (BigZ.of_Z (Z.of_nat (S k))) b in fin (pmap n (dvn a d) (co x)) (er x*a/d+1+nbr n (co x)).
Definition nor (x:tm n) : BigN.t := BigZ.to_N (tn x+er x).
Definition t0 : tm n := fin (z_ n) 0.
Definition cst (c:BigZ.t) := fin (pcst n c) 0.
Definition elar (x:tm n) (r:BigZ.t) := Tm (co x) (no x) (tn x) (er x+r).
Definition tro (D:nat) (x:tm n) := match skipn (S D) (no x) with [] => x | l => fin (ptr n D (co x)) (er x+somz l) end.
Definition c0 (x:tm n) := pc0 n (co x).
End Nv.
End Code.
Notation u1 := (Num.un P).
Lemma P56 : zz P = 56%Z. Proof. reflexivity. Qed.
Lemma HP : (40 <= zz P)%Z. Proof. vm_compute. discriminate. Qed.
Lemma HN : nn Pn = zz P. Proof. reflexivity. Qed.
Lemma u1p : 0<u1. Proof. now apply (Gen4.u1p P HP). Qed.
Lemma u1ge : 1<=u1. Proof. unfold Num.un. apply IZR_le. rewrite P56. lia. Qed.
Global Opaque P Pn.
Notation iz c := (IZR (zz c)).
Lemma zadd a b : iz (a+b)%bigZ = iz a+iz b. Proof. now rewrite BigZ.spec_add,plus_IZR. Qed.
Lemma zsub a b : iz (a-b)%bigZ = iz a-iz b. Proof. now rewrite BigZ.spec_sub,minus_IZR. Qed.
Lemma zmul a b : iz (a*b)%bigZ = iz a*iz b. Proof. now rewrite BigZ.spec_mul,mult_IZR. Qed.
Lemma zabs a : iz (BigZ.abs a) = Rabs (iz a). Proof. now rewrite BigZ.spec_abs,abs_IZR. Qed.
Lemma zopp a : iz (BigZ.opp a) = -iz a. Proof. now rewrite BigZ.spec_opp,opp_IZR. Qed.
Lemma z0 : iz 0%bigZ = 0. Proof. reflexivity. Qed.
Lemma z1 : iz 1%bigZ = 1. Proof. reflexivity. Qed.
(* listes de normes *)
Definition pos (l:zr) := forall a, In a l -> 0<=iz a.
Lemma pos_nil : pos []. Proof. intros a []. Qed.
Lemma pos_cons a l : 0<=iz a -> pos l -> pos (a::l). Proof. intros H K b [<-|Hb]; auto. Qed.
Lemma pos_inv a l : pos (a::l) -> 0<=iz a /\ pos l. Proof. intro H. split. apply H. now left. intros b Hb. apply H. now right. Qed.
Lemma somz_pos l : pos l -> 0<=iz (somz l). Proof. induction l as [|a l IH]; intro H; cbn [somz]. rewrite z0; lra. apply pos_inv in H as [H1 H2]. rewrite zadd. specialize (IH H2). lra. Qed.
Lemma skipn_pos l : forall n, pos l -> pos (skipn n l). Proof. induction l as [|a l IH]; intros [|n] H; cbn [skipn]; auto. apply pos_inv in H as [_ H]. auto. Qed.
Lemma addz_pos x : forall y, pos x -> pos y -> pos (addz x y). Proof. induction x as [|a x IH]; intros [|b y] H K; cbn [addz]; auto. apply pos_inv in H as [H1 H2]. apply pos_inv in K as [K1 K2]. apply pos_cons. rewrite zadd. lra. auto. Qed.
Lemma somz_skip_add x : forall y n, iz (somz (skipn n (addz x y))) = iz (somz (skipn n x))+iz (somz (skipn n y)).
Proof. induction x as [|a x IH]; intros y n. - cbn [addz]. replace (skipn n (@nil BigZ.t)) with (@nil BigZ.t) by (destruct n; reflexivity). cbn [somz]. rewrite z0. ring.
 - destruct y as [|b y]. cbn [addz]. replace (skipn n (@nil BigZ.t)) with (@nil BigZ.t) by (destruct n; reflexivity). cbn [somz]. rewrite z0. ring. destruct n as [|n]; cbn [addz skipn]; [|apply IH]. cbn [somz]. rewrite !zadd. pose proof (IH y 0%nat) as Q. cbn [skipn] in Q. rewrite Q. ring. Qed.
Lemma queue_S a nx ny n : iz (queue (a::nx) ny n) = iz a*iz (somz (skipn n ny))+iz (queue nx ny (pred n)).
Proof. cbn [queue]. destruct (skipn n ny). cbn [somz]. rewrite z0. ring. now rewrite zadd,zmul. Qed.
Lemma queue_n ny n : iz (queue [] ny n) = 0. Proof. cbn [queue]. apply z0. Qed.
Lemma q_pos nx : forall ny n, pos nx -> pos ny -> 0<=iz (queue nx ny n).
Proof. induction nx as [|a nx IH]; intros ny n H K. rewrite queue_n. lra. apply pos_inv in H as [H1 H2]. rewrite queue_S. pose proof (IH ny (pred n) H2 K). pose proof (somz_pos _ (skipn_pos ny n K)). assert (0<=iz a*iz (somz (skipn n ny))) by now apply Rmult_le_pos. lra. Qed.
Lemma q_0 nx ny : iz (queue nx ny 0) = iz (somz nx)*iz (somz ny).
Proof. induction nx as [|a nx IH]. rewrite queue_n. cbn [somz]. rewrite z0. ring. rewrite queue_S. cbn [pred skipn somz]. rewrite IH,zadd. ring. Qed.
Lemma q_sl nx ny n : iz (queue (0%bigZ::nx) ny (S n)) = iz (queue nx ny n). Proof. rewrite queue_S,z0. cbn [pred]. ring. Qed.
Lemma q_sr nx : forall ny n, iz (queue nx (0%bigZ::ny) (S n)) = iz (queue nx ny n).
Proof. assert (Z0: forall nx ny, iz (queue nx (0%bigZ::ny) 0) = iz (queue nx ny 0)) by (intros; rewrite !q_0; cbn [somz]; rewrite zadd,z0; ring). induction nx as [|a nx IH]; intros ny n. now rewrite !queue_n. rewrite !queue_S. cbn [skipn pred]. destruct n as [|n]; cbn [pred]. now rewrite Z0. now rewrite IH. Qed.
Lemma q_al x : forall y h n, iz (queue (addz x y) h n) = iz (queue x h n)+iz (queue y h n).
Proof. induction x as [|a x IH]; intros y h n. cbn [addz]. rewrite queue_n. ring. destruct y as [|b y]. cbn [addz]. rewrite queue_n. ring. cbn [addz]. rewrite !queue_S,IH,zadd. ring. Qed.
Lemma q_ar g : forall x y n, iz (queue g (addz x y) n) = iz (queue g x n)+iz (queue g y n).
Proof. induction g as [|a g IH]; intros x y n. rewrite !queue_n. ring. rewrite !queue_S,IH,somz_skip_add. ring. Qed.
Section Sem.
Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Fixpoint val (n:nat) : pt n -> R := match n with O => fun c => iz c | S n => fix f (l:list (pt n)) : R := match l with [] => 0 | p::l => val n p+X n*f l end end.
Lemma val_z n : val n (z_ n) = 0. Proof. destruct n; reflexivity. Qed.
Lemma val_c n p l : val (S n) (p::l) = val n p+X n*val (S n) l. Proof. reflexivity. Qed.
Lemma gr_c n p l : gr (S n) (p::l) = addz (gr n p) (0%bigZ::gr (S n) l). Proof. reflexivity. Qed.
Lemma gr_pos n : forall p, pos (gr n p). Proof. induction n as [|n IH]. intro c. cbn [gr]. apply pos_cons; [|apply pos_nil]. rewrite zabs. apply Rabs_pos. induction p as [|p l IHl]. apply pos_nil. rewrite gr_c. apply addz_pos. apply IH. apply pos_cons. rewrite z0. lra. exact IHl. Qed.
Lemma Xm n a b : Rabs a<=b -> Rabs (X n*a)<=b. Proof. intro H. rewrite Rabs_mult. rewrite <- (Rmult_1_l b). apply Rmult_le_compat; auto using Rabs_pos. Qed.
Lemma som_ad x y : iz (somz (addz x y)) = iz (somz x)+iz (somz y). Proof. exact (somz_skip_add x y 0). Qed.
Lemma val_b n : forall p, Rabs (val n p)<=iz (somz (gr n p)).
Proof. induction n as [|n IH]. intro c. cbn [val gr somz]. rewrite zadd,zabs,z0. lra. induction p as [|p l IHl]. cbn [gr somz val]. rewrite Rabs_R0,z0. lra. rewrite val_c,gr_c,som_ad. cbn [somz]. rewrite zadd,z0. eapply Rle_trans; [apply Rabs_triang|]. pose proof (IH p). pose proof (Xm n _ _ IHl). lra. Qed.
Lemma somg_pos n p : 0<=iz (somz (gr n p)). Proof. apply somz_pos,gr_pos. Qed.
Lemma prod_b2 a b A B : Rabs a<=A -> Rabs b<=B -> Rabs (a*b)<=A*B. Proof. intros. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. Qed.
Section Niv. Variable n:nat. Variable m:nat->pt n->pt n->pt n->pt n.
Hypothesis Hm : forall D x y a, Rabs (val n x*val n y+val n a-val n (m D x y a))<=iz (queue (gr n x) (gr n y) (S D)).
Notation vl := (val (S n)). Notation gl := (gr (S n)).
Lemma inn_ok y : forall D xi a, Rabs (val n xi*vl y+vl a-vl (inn m (z_ n) D xi y a))<=iz (queue (gr n xi) (gl y) (S D)).
Proof. induction y as [|yj y IH]; intros D xi a. - cbn [inn]. change (vl []) with 0. replace (val n xi*0+vl a-vl a) with 0 by ring. rewrite Rabs_R0. apply q_pos; apply gr_pos.
 - assert (G: forall h t, Rabs (val n xi*vl (yj::y)+(val n h+X n*vl t)-vl (m D xi yj h::match D with O => t | S D => inn m (z_ n) D xi y t end))<=iz (queue (gr n xi) (gl (yj::y)) (S D))).
   { intros h t. rewrite !val_c,gr_c,q_ar,q_sr. pose proof (Hm D xi yj h) as H1. destruct D as [|D].
     - replace (val n xi*(val n yj+X n*vl y)+(val n h+X n*vl t)-(val n (m 0%nat xi yj h)+X n*vl t)) with ((val n xi*val n yj+val n h-val n (m 0%nat xi yj h))+X n*(val n xi*vl y)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite q_0. pose proof (Xm n _ _ (prod_b2 _ _ _ _ (val_b n xi) (val_b (S n) y))). lra.
     - pose proof (IH D xi t) as H2. replace (val n xi*(val n yj+X n*vl y)+(val n h+X n*vl t)-(val n (m (S D) xi yj h)+X n*vl (inn m (z_ n) D xi y t))) with ((val n xi*val n yj+val n h-val n (m (S D) xi yj h))+X n*(val n xi*vl y+vl t-vl (inn m (z_ n) D xi y t))) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (Xm n _ _ H2). lra. }
   destruct a as [|h t]; cbn [inn]. + pose proof (G (z_ n) []) as Q. rewrite val_z in Q. change (vl []) with 0 in *. replace (0+X n*0) with 0 in Q by ring. exact Q. + exact (G h t). Qed.
Lemma inn_nil y D xi a : inn m (z_ n) D xi y a = [] -> y = [] /\ a = []. Proof. destruct y; cbn [inn]; [auto|]. destruct a; discriminate. Qed.
Lemma out_ok x : forall D y a, Rabs (vl x*vl y+vl a-vl (out m (z_ n) D x y a))<=iz (queue (gl x) (gl y) (S D)).
Proof. induction x as [|xi x IH]; intros D y a. - cbn [out]. change (vl []) with 0. replace (0*vl y+vl a-vl a) with 0 by ring. rewrite Rabs_R0. apply q_pos; apply gr_pos.
 - cbn [out]. pose proof (inn_ok y D xi a) as H1. destruct (inn m (z_ n) D xi y a) as [|h t] eqn:E.
   + apply inn_nil in E as [-> ->]. change (vl []) with 0. replace (vl (xi::x)*0+0-0) with 0 by ring. rewrite Rabs_R0. apply q_pos; apply gr_pos.
   + rewrite !val_c,gr_c,q_al,q_sl. rewrite val_c in H1. destruct D as [|D].
     * replace ((val n xi+X n*vl x)*vl y+vl a-(val n h+X n*vl t)) with ((val n xi*vl y+vl a-(val n h+X n*vl t))+X n*(vl x*vl y)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite q_0. pose proof (Xm n _ _ (prod_b2 _ _ _ _ (val_b (S n) x) (val_b (S n) y))). lra.
     * pose proof (IH D y t) as H2. replace ((val n xi+X n*vl x)*vl y+vl a-(val n h+X n*vl (out m (z_ n) D x y t))) with ((val n xi*vl y+vl a-(val n h+X n*vl t))+X n*(vl x*vl y+vl t-vl (out m (z_ n) D x y t))) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (Xm n _ _ H2). lra. Qed.
End Niv.
Theorem mac_ok n : forall D x y a, Rabs (val n x*val n y+val n a-val n (mac n D x y a))<=iz (queue (gr n x) (gr n y) (S D)).
Proof. induction n as [|n IH]. - intros D x y a. cbn [mac val]. rewrite zadd,zmul. replace (iz x*iz y+iz a-(iz a+iz x*iz y)) with 0 by ring. rewrite Rabs_R0. apply q_pos; apply (gr_pos 0). - intros D x y a. cbn [mac]. now apply out_ok. Qed.
(* applications coefficient par coefficient *)
Lemma nbr_pos n : forall p, 0<=iz (nbr n p). Proof. induction n as [|n IH]. intro. cbn [nbr]. rewrite z1. lra. induction p as [|p l IHl]. change (0<=iz 0%bigZ). rewrite z0. lra. cbn [nbr map somz] in *. rewrite zadd. pose proof (IH p). lra. Qed.
Lemma val_f (f:BigZ.t->BigZ.t) g n : (forall c, Rabs (iz c*g-iz (f c))<=1) -> forall p, Rabs (val n p*g-val n (pmap n f p))<=iz (nbr n p).
Proof. intro H. induction n as [|n IH]. intro c. cbn [val pmap nbr]. rewrite z1. apply H. induction p as [|p l IHl]. cbn [val pmap nbr map somz]. rewrite Rmult_0_l,Rminus_0_r,Rabs_R0,z0. lra.
 cbn [pmap map] in *. rewrite !val_c. cbn [nbr map somz] in *. rewrite zadd. replace ((val n p+X n*val (S n) l)*g-(val n (pmap n f p)+X n*val (S n) (map (pmap n f) l))) with ((val n p*g-val n (pmap n f p))+X n*(val (S n) l*g-val (S n) (map (pmap n f) l))) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (IH p). pose proof (Xm n _ _ IHl). lra. Qed.
Lemma val_mul c n : forall p, val n (pmap n (BigZ.mul c) p) = iz c*val n p.
Proof. induction n as [|n IH]. intro. apply zmul. induction p as [|p l IHl]. cbn. ring. cbn [pmap map] in *. rewrite !val_c,IH,IHl. ring. Qed.
Lemma val_opp n : forall p, val n (pmap n BigZ.opp p) = -val n p.
Proof. induction n as [|n IH]. intro. apply zopp. induction p as [|p l IHl]. cbn. ring. cbn [pmap map] in *. rewrite !val_c,IH,IHl. ring. Qed.
Lemma val_add n : forall x y, val n (padd n x y) = val n x+val n y.
Proof. induction n as [|n IH]. intros. apply zadd. induction x as [|a x IHx]; intros [|b y]; cbn [padd]. cbn; ring. cbn [val]; ring. cbn [val]; ring. change (val (S n) (padd n a b::padd (S n) x y) = val (S n) (a::x)+val (S n) (b::y)). rewrite !val_c,IH,IHx. ring. Qed.
Lemma val_sub n : forall x y, val n (psub n x y) = val n x-val n y.
Proof. induction n as [|n IH]. intros. apply zsub. induction x as [|a x IHx]; intros [|b y]. cbn; ring. change (val (S n) (pmap (S n) BigZ.opp (b::y)) = val (S n) []-val (S n) (b::y)). rewrite val_opp. cbn [val]; ring. cbn [psub zip val]; ring. change (val (S n) (psub n a b::psub (S n) x y) = val (S n) (a::x)-val (S n) (b::y)). rewrite !val_c,IH,IHx. ring. Qed.
Lemma val_ptr n : forall D p, Rabs (val n p-val n (ptr n D p))<=iz (somz (skipn (S D) (gr n p))).
Proof. induction n as [|n IH]. intros D c. cbn [ptr val gr]. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. apply somz_pos,skipn_pos,(gr_pos 0 c).
 intros D p. revert D. induction p as [|p l IHl]; intro D. cbn [ptr val gr]. rewrite Rminus_0_r,Rabs_R0. apply somz_pos,skipn_pos,pos_nil. rewrite gr_c,somz_skip_add. change (ptr (S n) D (p::l)) with (ptr n D p::match D with O => [] | S D => ptr (S n) D l end). rewrite !val_c. pose proof (IH D p) as H1. destruct D as [|D].
 - change (skipn 1 (0%bigZ::gr (S n) l)) with (gr (S n) l). change (val (S n) []) with 0. replace (val n p+X n*val (S n) l-(val n (ptr n 0 p)+X n*0)) with ((val n p-val n (ptr n 0 p))+X n*val (S n) l) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (Xm n _ _ (val_b (S n) l)). lra.
 - change (skipn (S (S D)) (0%bigZ::gr (S n) l)) with (skipn (S D) (gr (S n) l)). specialize (IHl D). replace (val n p+X n*val (S n) l-(val n (ptr n (S D) p)+X n*val (S n) (ptr (S n) D l))) with ((val n p-val n (ptr n (S D) p))+X n*(val (S n) l-val (S n) (ptr (S n) D l))) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (Xm n _ _ IHl). lra. Qed.
Lemma val_c0 n : forall p, Rabs (val n p-iz (pc0 n p))<=iz (somz (gr n p))-Rabs (iz (pc0 n p)).
Proof. induction n as [|n IH]. intro c. cbn [val pc0 gr somz]. rewrite zadd,zabs,z0. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. lra. intros [|p l]. change (Rabs (0-iz 0%bigZ)<=iz 0%bigZ-Rabs (iz 0%bigZ)). rewrite z0,Rminus_0_r,Rabs_R0. lra.
 rewrite val_c,gr_c,som_ad. cbn [pc0 somz]. rewrite zadd,z0. pose proof (IH p). pose proof (Xm n _ _ (val_b (S n) l)). replace (val n p+X n*val (S n) l-iz (pc0 n p)) with ((val n p-iz (pc0 n p))+X n*val (S n) l) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma val_cst n c : val n (pcst n c) = iz c. Proof. induction n as [|n IH]. reflexivity. cbn [pcst]. rewrite val_c,IH. change (val (S n) []) with 0. ring. Qed.
Lemma val_var n i c : (i<n)%nat -> val n (pvar n i c) = iz c*X i.
Proof. induction n as [|n IH]; intro H. lia. cbn [pvar]. destruct (Nat.eqb_spec i n) as [->|N]. rewrite !val_c,val_z,val_cst. change (val (S n) []) with 0. ring. rewrite val_c,IH by lia. change (val (S n) []) with 0. ring. Qed.
End Sem.
