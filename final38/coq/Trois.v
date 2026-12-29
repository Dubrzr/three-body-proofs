(* TROIS CORPS DE MASSES EGALES DANS LE PLAN : les definitions.
   Les corps s'appellent 1, 2, 3 ; chaque masse vaut 1, la constante de gravitation aussi. *)
From Coq Require Import Reals. From Coquelicot Require Import Coquelicot. Open Scope R_scope.
(* un mouvement : positions (X,Y) et vitesses (U,V) de chaque corps, en fonction du temps *)
Record mouvement := Mv { X : nat->R->R; Y : nat->R->R; U : nat->R->R; V : nat->R->R }.
Definition corps (i:nat) := (i = 1 \/ i = 2 \/ i = 3)%nat.
Definition ecart (m:mouvement) (i j:nat) (t:R) := sqrt ((X m j t-X m i t)^2+(Y m j t-Y m i t)^2).
(* attraction de i par j, suivant la coordonnee z *)
Definition attr (m:mouvement) (z:nat->R->R) (i j:nat) (t:R) := (z j t-z i t)/ecart m i j t^3.
Definition acc (m:mouvement) (z:nat->R->R) (i:nat) (t:R) := match i with 1 => (attr m z 1 2 t+attr m z 1 3 t)%R | 2 => (attr m z 2 1 t+attr m z 2 3 t)%R | _ => (attr m z 3 1 t+attr m z 3 2 t)%R end%nat.
(* loi de Newton sur l'intervalle ouvert (A,B), sans collision *)
Definition newton (m:mouvement) (A B:R) := forall t, A<t<B ->
 (forall i j, corps i -> corps j -> i<>j -> ecart m i j t<>0) /\
 (forall i, corps i -> is_derive (X m i) t (U m i t) /\ is_derive (Y m i) t (V m i t) /\ is_derive (U m i) t (acc m (X m) i t) /\ is_derive (V m i) t (acc m (Y m) i t)).
(* a l'arret : les trois vitesses sont nulles *)
Definition arret (m:mouvement) (t:R) := forall i, corps i -> U m i t = 0 /\ V m i t = 0.
(* les trois corps sont alignes *)
Definition aligne (m:mouvement) (t:R) := (X m 2 t-X m 1 t)*(Y m 3 t-Y m 1 t)-(Y m 2 t-Y m 1 t)*(X m 3 t-X m 1 t) = 0.
(* le corps i est au milieu : alignes, et i est entre les deux autres *)
Definition vers (m:mouvement) (i j k:nat) (t:R) := (X m j t-X m i t)*(X m k t-X m i t)+(Y m j t-Y m i t)*(Y m k t-Y m i t).
Definition milieu (m:mouvement) (i:nat) (t:R) := aligne m t /\ (match i with 1 => vers m 1 2 3 t | 2 => vers m 2 3 1 t | _ => vers m 3 1 2 t end%nat)<0.
