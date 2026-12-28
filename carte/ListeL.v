(* Ce que l'on verifie sur la liste elle-meme : rectangles dans la carte, sans chevauchement, et leur aire totale. *)
From Coq Require Import Reals ZArith Lra Lia List Bool. Import ListNotations.
Definition rect := (nat*(Z*Z*Z*Z))%type.
Open Scope Z_scope.
Definition dedans (c:rect) : bool := let '(_,(x1,x2,y1,y2)) := c in (0<=?x1) && (x1<?x2) && (0<?y1) && (y1<?y2) && ((x2+4096)^2+y2^2<=?4*4096^2).
Definition separes (c d:rect) : bool := let '(_,(x1,x2,y1,y2)) := c in let '(_,(a1,a2,b1,b2)) := d in (x2<=?a1) || (a2<=?x1) || (y2<=?b1) || (b2<=?y1).
Fixpoint tous_separes (l:list rect) : bool := match l with [] => true | c::l => forallb (separes c) l && tous_separes l end.
Definition aireZ (c:rect) : Z := let '(_,(x1,x2,y1,y2)) := c in (x2-x1)*(y2-y1).
Definition total (l:list rect) : Z := fold_right (fun c s => aireZ c+s) 0 l.
Lemma dedans_ok l : forallb dedans l = true -> forall k x1 x2 y1 y2, In (k,(x1,x2,y1,y2)) l -> 0<=x1<x2 /\ 0<y1<y2 /\ (x2+4096)^2+y2^2<=4*4096^2.
Proof. intros H k x1 x2 y1 y2 I. rewrite forallb_forall in H. specialize (H _ I). unfold dedans in H. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1,H5. apply Z.ltb_lt in H2,H3,H4. lia. Qed.
Lemma separes_ok l : tous_separes l = true -> ForallOrdPairs (fun c d => let '(_,(x1,x2,y1,y2)) := c in let '(_,(a1,a2,b1,b2)) := d in x2<=a1 \/ a2<=x1 \/ y2<=b1 \/ b2<=y1) l.
Proof. induction l as [|c l IH]; intro H. constructor. cbn [tous_separes] in H. apply andb_prop in H as [H1 H2]. constructor; [|now apply IH]. rewrite forallb_forall in H1. apply Forall_forall. intros d Hd. specialize (H1 d Hd). destruct c as [k [[[x1 x2] y1] y2]]. destruct d as [k' [[[a1 a2] b1] b2]]. unfold separes in H1. apply orb_prop in H1 as [H1|H1]. apply orb_prop in H1 as [H1|H1]. apply orb_prop in H1 as [H1|H1]. all: apply Z.leb_le in H1; tauto. Qed.
Open Scope R_scope.
Definition aireR (c:rect) : R := let '(_,(x1,x2,y1,y2)) := c in ((IZR x2-IZR x1)/4096*((IZR y2-IZR y1)/4096)).
Lemma total_ok l : fold_right (fun c s => aireR c+s) 0 l = IZR (total l)/(4096*4096).
Proof. induction l as [|c l IH]. cbn. field. cbn [fold_right total]. fold (total l). rewrite IH,plus_IZR. destruct c as [k [[[x1 x2] y1] y2]]. unfold aireR,aireZ. rewrite mult_IZR,!minus_IZR. field. Qed.
