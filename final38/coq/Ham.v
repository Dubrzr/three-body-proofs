(* Le champ de vecteurs, ecrit en clair : a_k' = dK/db_k, b_k' = -dK/da_k, ou K est l'energie regularisee. Conservation de K, symetries. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot. Import ListNotations. Open Scope R_scope.
Section H.
Variables a1 b1 a2 b2 a3 b3 p : R.
Definition r1 := a2*a2+a3*a3. Definition r2 := a1*a1+a3*a3. Definition r3 := a1*a1+a2*a2. Definition s := a1*a1+a2*a2+a3*a3.
Definition m1 := a3*b2-a2*b3. Definition m2 := a1*b3-a3*b1. Definition m3 := a2*b1-a1*b2.
Definition Kh := r1*(s*b1*b1+m1*m1)+r2*(s*b2*b2+m2*m2)+r3*(s*b3*b3+m3*m3)-8*(r1*r2+r2*r3+r3*r1)+8*p*r1*r2*r3.
Definition t1 := s*b1*b1+m1*m1. Definition t2 := s*b2*b2+m2*m2. Definition t3 := s*b3*b3+m3*m3.
Definition rb := r1*b1*b1+r2*b2*b2+r3*b3*b3.
Definition A1 := 2*(s*r1*b1+a2*r3*m3-a3*r2*m2).
Definition A2 := 2*(s*r2*b2+a3*r1*m1-a1*r3*m3).
Definition A3 := 2*(s*r3*b3+a1*r2*m2-a2*r1*m1).
Definition B1 := -2*(a1*(t2+t3+rb-8*((r3+r1)+(r1+r2))+8*p*(r3*r1+r1*r2))+r2*m2*b3-r3*m3*b2).
Definition B2 := -2*(a2*(t3+t1+rb-8*((r1+r2)+(r2+r3))+8*p*(r1*r2+r2*r3))+r3*m3*b1-r1*m1*b3).
Definition B3 := -2*(a3*(t1+t2+rb-8*((r2+r3)+(r3+r1))+8*p*(r2*r3+r3*r1))+r1*m1*b2-r2*m2*b1).
End H.
Ltac hd := unfold Kh,A1,A2,A3,B1,B2,B3,t1,t2,t3,rb,m1,m2,m3,s,r1,r2,r3.
Definition Fh (x:vec) (i:nat) : R := match i with 0 => A1 (x 0%nat) (x 1%nat) (x 2%nat) (x 3%nat) (x 4%nat) (x 5%nat) | 1 => B1 (x 0%nat) (x 1%nat) (x 2%nat) (x 3%nat) (x 4%nat) (x 5%nat) (x 8%nat) | 2 => A2 (x 0%nat) (x 1%nat) (x 2%nat) (x 3%nat) (x 4%nat) (x 5%nat) | 3 => B2 (x 0%nat) (x 1%nat) (x 2%nat) (x 3%nat) (x 4%nat) (x 5%nat) (x 8%nat) | 4 => A3 (x 0%nat) (x 1%nat) (x 2%nat) (x 3%nat) (x 4%nat) (x 5%nat) | 5 => B3 (x 0%nat) (x 1%nat) (x 2%nat) (x 3%nat) (x 4%nat) (x 5%nat) (x 8%nat) | _ => 0%R end%nat.
Ltac dep := unfold Nd.v119,Nd.v118,Nd.v117,Nd.v116,Nd.v115,Nd.v114,Nd.v113,Nd.v112,Nd.v111,Nd.v110,Nd.v109,Nd.v108,Nd.v107,Nd.v106,Nd.v105,Nd.v104,Nd.v103,Nd.v102,Nd.v101,Nd.v100,Nd.v99,Nd.v98,Nd.v97,Nd.v96,Nd.v95,Nd.v94,Nd.v93,Nd.v92,Nd.v91,Nd.v90,Nd.v89,Nd.v88,Nd.v87,Nd.v86,Nd.v85,Nd.v84,Nd.v83,Nd.v82,Nd.v81,Nd.v80,Nd.v79,Nd.v78,Nd.v77,Nd.v76,Nd.v75,Nd.v74,Nd.v73,Nd.v72,Nd.v71,Nd.v70,Nd.v69,Nd.v68,Nd.v67,Nd.v66,Nd.v65,Nd.v64,Nd.v63,Nd.v62,Nd.v61,Nd.v60,Nd.v59,Nd.v58,Nd.v57,Nd.v56,Nd.v55,Nd.v54,Nd.v53,Nd.v52,Nd.v51,Nd.v50,Nd.v49,Nd.v48,Nd.v47,Nd.v46,Nd.v45,Nd.v44,Nd.v43,Nd.v42,Nd.v41,Nd.v40,Nd.v39,Nd.v38,Nd.v37,Nd.v36,Nd.v35,Nd.v34,Nd.v33,Nd.v32,Nd.v31,Nd.v30,Nd.v29,Nd.v28,Nd.v27,Nd.v26,Nd.v25,Nd.v24,Nd.v23,Nd.v22,Nd.v21,Nd.v20,Nd.v19,Nd.v18,Nd.v17,Nd.v16,Nd.v15,Nd.v14,Nd.v13,Nd.v12,Nd.v11,Nd.v10,Nd.v9,Nd.v8,Nd.v7,Nd.v6,Nd.v5,Nd.v4,Nd.v3,Nd.v2,Nd.v1,Nd.v0,facR.
Ltac va x := generalize (x 0%nat) (x 1%nat) (x 2%nat) (x 3%nat) (x 4%nat) (x 5%nat) (x 8%nat); intros.
Lemma F_h x i : x 6%nat = 1 -> x 7%nat = 1 -> (i<9)%nat -> F x i = Fh x i.
Proof. intros E6 E7 Hi. cas i 9%nat; try lia; cbn [Nd.F Fh]; dep; rewrite ?E6,?E7; clear E6 E7 Hi; va x; hd; ring. Qed.
