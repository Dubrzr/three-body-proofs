(* Engendre par genchamp.py : chaque noeud du programme comme fonction de l'etat, et sa difference entre deux etats de memes parametres. *)
From Coq Require Import Reals ZArith Lra Lia List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Prog. Import ListNotations. Open Scope R_scope.
Definition vec := nat -> R. Definition oo (outs:list nat) := fun i => nth i outs 0%nat.
Module Nd.
Definition v0 (x:vec) : R := x 4%nat*x 4%nat.
Definition v1 (x:vec) : R := x 7%nat*v0 x.
Definition v2 (x:vec) : R := x 2%nat*x 2%nat.
Definition v3 (x:vec) : R := v2 x+v1 x.
Definition v4 (x:vec) : R := x 6%nat*v3 x.
Definition v5 (x:vec) : R := x 6%nat*v1 x.
Definition v6 (x:vec) : R := x 6%nat*v2 x.
Definition v7 (x:vec) : R := x 0%nat*x 0%nat.
Definition v8 (x:vec) : R := v7 x+v5 x.
Definition v9 (x:vec) : R := v7 x+v6 x.
Definition v10 (x:vec) : R := v7 x+v4 x.
Definition v11 (x:vec) : R := x 4%nat*x 3%nat.
Definition v12 (x:vec) : R := x 2%nat*x 5%nat.
Definition v13 (x:vec) : R := v11 x-v12 x.
Definition v14 (x:vec) : R := x 0%nat*x 5%nat.
Definition v15 (x:vec) : R := x 4%nat*x 1%nat.
Definition v16 (x:vec) : R := x 6%nat*v15 x.
Definition v17 (x:vec) : R := v14 x-v16 x.
Definition v18 (x:vec) : R := x 2%nat*x 1%nat.
Definition v19 (x:vec) : R := x 6%nat*v18 x.
Definition v20 (x:vec) : R := x 0%nat*x 3%nat.
Definition v21 (x:vec) : R := v19 x-v20 x.
Definition v22 (x:vec) : R := v4 x*v13 x.
Definition v23 (x:vec) : R := x 6%nat*v22 x.
Definition v24 (x:vec) : R := v8 x*v17 x.
Definition v25 (x:vec) : R := v9 x*v21 x.
Definition v26 (x:vec) : R := x 7%nat*v23 x.
Definition v27 (x:vec) : R := x 7%nat*v24 x.
Definition v28 (x:vec) : R := x 1%nat*x 1%nat.
Definition v29 (x:vec) : R := x 3%nat*x 3%nat.
Definition v30 (x:vec) : R := x 5%nat*x 5%nat.
Definition v31 (x:vec) : R := x 7%nat*v30 x.
Definition v32 (x:vec) : R := v13 x*v13 x.
Definition v33 (x:vec) : R := x 7%nat*v32 x.
Definition v34 (x:vec) : R := v10 x*v28 x.
Definition v35 (x:vec) : R := v33 x+v34 x.
Definition v36 (x:vec) : R := v17 x*v17 x.
Definition v37 (x:vec) : R := x 7%nat*v36 x.
Definition v38 (x:vec) : R := v10 x*v29 x.
Definition v39 (x:vec) : R := v37 x+v38 x.
Definition v40 (x:vec) : R := v21 x*v21 x.
Definition v41 (x:vec) : R := v10 x*v31 x.
Definition v42 (x:vec) : R := v40 x+v41 x.
Definition v43 (x:vec) : R := v8 x*v9 x.
Definition v44 (x:vec) : R := x 8%nat*v3 x.
Definition v45 (x:vec) : R := x 6%nat*v35 x.
Definition v46 (x:vec) : R := v8 x+v9 x.
Definition v47 (x:vec) : R := facR (8) (v46 x).
Definition v48 (x:vec) : R := v45 x-v47 x.
Definition v49 (x:vec) : R := x 6%nat*v48 x.
Definition v50 (x:vec) : R := x 8%nat*v43 x.
Definition v51 (x:vec) : R := facR (8) (v50 x).
Definition v52 (x:vec) : R := v49 x+v51 x.
Definition v53 (x:vec) : R := facR (8) (v4 x).
Definition v54 (x:vec) : R := v44 x*v9 x.
Definition v55 (x:vec) : R := v9 x-v54 x.
Definition v56 (x:vec) : R := facR (8) (v55 x).
Definition v57 (x:vec) : R := v53 x+v56 x.
Definition v58 (x:vec) : R := v39 x-v57 x.
Definition v59 (x:vec) : R := v44 x*v8 x.
Definition v60 (x:vec) : R := v8 x-v59 x.
Definition v61 (x:vec) : R := facR (8) (v60 x).
Definition v62 (x:vec) : R := v53 x+v61 x.
Definition v63 (x:vec) : R := v42 x-v62 x.
Definition v64 (x:vec) : R := v4 x*v28 x.
Definition v65 (x:vec) : R := x 6%nat*v64 x.
Definition v66 (x:vec) : R := v8 x*v29 x.
Definition v67 (x:vec) : R := v9 x*v31 x.
Definition v68 (x:vec) : R := v66 x+v67 x.
Definition v69 (x:vec) : R := v65 x+v68 x.
Definition v70 (x:vec) : R := v4 x*v10 x.
Definition v71 (x:vec) : R := v70 x*x 1%nat.
Definition v72 (x:vec) : R := v27 x*x 4%nat.
Definition v73 (x:vec) : R := v71 x-v72 x.
Definition v74 (x:vec) : R := v25 x*x 2%nat.
Definition v75 (x:vec) : R := v73 x+v74 x.
Definition v76 (x:vec) : R := x 6%nat*v75 x.
Definition v77 (x:vec) : R := facR (2) (v76 x).
Definition v78 (x:vec) : R := v26 x*x 4%nat.
Definition v79 (x:vec) : R := v8 x*v10 x.
Definition v80 (x:vec) : R := v79 x*x 3%nat.
Definition v81 (x:vec) : R := v25 x*x 0%nat.
Definition v82 (x:vec) : R := v80 x-v81 x.
Definition v83 (x:vec) : R := v78 x+v82 x.
Definition v84 (x:vec) : R := facR (2) (v83 x).
Definition v85 (x:vec) : R := v24 x*x 0%nat.
Definition v86 (x:vec) : R := v23 x*x 2%nat.
Definition v87 (x:vec) : R := v85 x-v86 x.
Definition v88 (x:vec) : R := v9 x*v10 x.
Definition v89 (x:vec) : R := v88 x*x 5%nat.
Definition v90 (x:vec) : R := v87 x+v89 x.
Definition v91 (x:vec) : R := facR (2) (v90 x).
Definition v92 (x:vec) : R := v63 x+v69 x.
Definition v93 (x:vec) : R := v58 x+v92 x.
Definition v94 (x:vec) : R := x 0%nat*v93 x.
Definition v95 (x:vec) : R := v27 x*x 5%nat.
Definition v96 (x:vec) : R := v25 x*x 3%nat.
Definition v97 (x:vec) : R := v95 x-v96 x.
Definition v98 (x:vec) : R := v94 x+v97 x.
Definition v99 (x:vec) : R := facR (-2) (v98 x).
Definition v100 (x:vec) : R := x 6%nat*v92 x.
Definition v101 (x:vec) : R := v52 x+v100 x.
Definition v102 (x:vec) : R := x 2%nat*v101 x.
Definition v103 (x:vec) : R := v25 x*x 1%nat.
Definition v104 (x:vec) : R := x 6%nat*v103 x.
Definition v105 (x:vec) : R := v26 x*x 5%nat.
Definition v106 (x:vec) : R := v104 x-v105 x.
Definition v107 (x:vec) : R := v102 x+v106 x.
Definition v108 (x:vec) : R := facR (-2) (v107 x).
Definition v109 (x:vec) : R := v58 x+v69 x.
Definition v110 (x:vec) : R := x 6%nat*v109 x.
Definition v111 (x:vec) : R := v52 x+v110 x.
Definition v112 (x:vec) : R := x 4%nat*v111 x.
Definition v113 (x:vec) : R := v23 x*x 3%nat.
Definition v114 (x:vec) : R := v24 x*x 1%nat.
Definition v115 (x:vec) : R := x 6%nat*v114 x.
Definition v116 (x:vec) : R := v113 x-v115 x.
Definition v117 (x:vec) : R := v112 x+v116 x.
Definition v118 (x:vec) : R := facR (-2) (v117 x).
Definition v119 (x:vec) : R := facR (0) (x 6%nat).
Definition par (x x':vec) := x 6%nat = x' 6%nat /\ x 7%nat = x' 7%nat /\ x 8%nat = x' 8%nat.
Definition d0 (x x' d:vec) : R := x 4%nat*(d 4%nat)+(d 4%nat)*x' 4%nat.
Definition d1 (x x' d:vec) : R := x 7%nat*(d0 x x' d).
Definition d2 (x x' d:vec) : R := x 2%nat*(d 2%nat)+(d 2%nat)*x' 2%nat.
Definition d3 (x x' d:vec) : R := d2 x x' d+d1 x x' d.
Definition d4 (x x' d:vec) : R := x 6%nat*(d3 x x' d).
Definition d5 (x x' d:vec) : R := x 6%nat*(d1 x x' d).
Definition d6 (x x' d:vec) : R := x 6%nat*(d2 x x' d).
Definition d7 (x x' d:vec) : R := x 0%nat*(d 0%nat)+(d 0%nat)*x' 0%nat.
Definition d8 (x x' d:vec) : R := d7 x x' d+d5 x x' d.
Definition d9 (x x' d:vec) : R := d7 x x' d+d6 x x' d.
Definition d10 (x x' d:vec) : R := d7 x x' d+d4 x x' d.
Definition d11 (x x' d:vec) : R := x 4%nat*(d 3%nat)+(d 4%nat)*x' 3%nat.
Definition d12 (x x' d:vec) : R := x 2%nat*(d 5%nat)+(d 2%nat)*x' 5%nat.
Definition d13 (x x' d:vec) : R := d11 x x' d-d12 x x' d.
Definition d14 (x x' d:vec) : R := x 0%nat*(d 5%nat)+(d 0%nat)*x' 5%nat.
Definition d15 (x x' d:vec) : R := x 4%nat*(d 1%nat)+(d 4%nat)*x' 1%nat.
Definition d16 (x x' d:vec) : R := x 6%nat*(d15 x x' d).
Definition d17 (x x' d:vec) : R := d14 x x' d-d16 x x' d.
Definition d18 (x x' d:vec) : R := x 2%nat*(d 1%nat)+(d 2%nat)*x' 1%nat.
Definition d19 (x x' d:vec) : R := x 6%nat*(d18 x x' d).
Definition d20 (x x' d:vec) : R := x 0%nat*(d 3%nat)+(d 0%nat)*x' 3%nat.
Definition d21 (x x' d:vec) : R := d19 x x' d-d20 x x' d.
Definition d22 (x x' d:vec) : R := v4 x*(d13 x x' d)+(d4 x x' d)*v13 x'.
Definition d23 (x x' d:vec) : R := x 6%nat*(d22 x x' d).
Definition d24 (x x' d:vec) : R := v8 x*(d17 x x' d)+(d8 x x' d)*v17 x'.
Definition d25 (x x' d:vec) : R := v9 x*(d21 x x' d)+(d9 x x' d)*v21 x'.
Definition d26 (x x' d:vec) : R := x 7%nat*(d23 x x' d).
Definition d27 (x x' d:vec) : R := x 7%nat*(d24 x x' d).
Definition d28 (x x' d:vec) : R := x 1%nat*(d 1%nat)+(d 1%nat)*x' 1%nat.
Definition d29 (x x' d:vec) : R := x 3%nat*(d 3%nat)+(d 3%nat)*x' 3%nat.
Definition d30 (x x' d:vec) : R := x 5%nat*(d 5%nat)+(d 5%nat)*x' 5%nat.
Definition d31 (x x' d:vec) : R := x 7%nat*(d30 x x' d).
Definition d32 (x x' d:vec) : R := v13 x*(d13 x x' d)+(d13 x x' d)*v13 x'.
Definition d33 (x x' d:vec) : R := x 7%nat*(d32 x x' d).
Definition d34 (x x' d:vec) : R := v10 x*(d28 x x' d)+(d10 x x' d)*v28 x'.
Definition d35 (x x' d:vec) : R := d33 x x' d+d34 x x' d.
Definition d36 (x x' d:vec) : R := v17 x*(d17 x x' d)+(d17 x x' d)*v17 x'.
Definition d37 (x x' d:vec) : R := x 7%nat*(d36 x x' d).
Definition d38 (x x' d:vec) : R := v10 x*(d29 x x' d)+(d10 x x' d)*v29 x'.
Definition d39 (x x' d:vec) : R := d37 x x' d+d38 x x' d.
Definition d40 (x x' d:vec) : R := v21 x*(d21 x x' d)+(d21 x x' d)*v21 x'.
Definition d41 (x x' d:vec) : R := v10 x*(d31 x x' d)+(d10 x x' d)*v31 x'.
Definition d42 (x x' d:vec) : R := d40 x x' d+d41 x x' d.
Definition d43 (x x' d:vec) : R := v8 x*(d9 x x' d)+(d8 x x' d)*v9 x'.
Definition d44 (x x' d:vec) : R := x 8%nat*(d3 x x' d).
Definition d45 (x x' d:vec) : R := x 6%nat*(d35 x x' d).
Definition d46 (x x' d:vec) : R := d8 x x' d+d9 x x' d.
Definition d47 (x x' d:vec) : R := facR (8) (d46 x x' d).
Definition d48 (x x' d:vec) : R := d45 x x' d-d47 x x' d.
Definition d49 (x x' d:vec) : R := x 6%nat*(d48 x x' d).
Definition d50 (x x' d:vec) : R := x 8%nat*(d43 x x' d).
Definition d51 (x x' d:vec) : R := facR (8) (d50 x x' d).
Definition d52 (x x' d:vec) : R := d49 x x' d+d51 x x' d.
Definition d53 (x x' d:vec) : R := facR (8) (d4 x x' d).
Definition d54 (x x' d:vec) : R := v44 x*(d9 x x' d)+(d44 x x' d)*v9 x'.
Definition d55 (x x' d:vec) : R := d9 x x' d-d54 x x' d.
Definition d56 (x x' d:vec) : R := facR (8) (d55 x x' d).
Definition d57 (x x' d:vec) : R := d53 x x' d+d56 x x' d.
Definition d58 (x x' d:vec) : R := d39 x x' d-d57 x x' d.
Definition d59 (x x' d:vec) : R := v44 x*(d8 x x' d)+(d44 x x' d)*v8 x'.
Definition d60 (x x' d:vec) : R := d8 x x' d-d59 x x' d.
Definition d61 (x x' d:vec) : R := facR (8) (d60 x x' d).
Definition d62 (x x' d:vec) : R := d53 x x' d+d61 x x' d.
Definition d63 (x x' d:vec) : R := d42 x x' d-d62 x x' d.
Definition d64 (x x' d:vec) : R := v4 x*(d28 x x' d)+(d4 x x' d)*v28 x'.
Definition d65 (x x' d:vec) : R := x 6%nat*(d64 x x' d).
Definition d66 (x x' d:vec) : R := v8 x*(d29 x x' d)+(d8 x x' d)*v29 x'.
Definition d67 (x x' d:vec) : R := v9 x*(d31 x x' d)+(d9 x x' d)*v31 x'.
Definition d68 (x x' d:vec) : R := d66 x x' d+d67 x x' d.
Definition d69 (x x' d:vec) : R := d65 x x' d+d68 x x' d.
Definition d70 (x x' d:vec) : R := v4 x*(d10 x x' d)+(d4 x x' d)*v10 x'.
Definition d71 (x x' d:vec) : R := v70 x*(d 1%nat)+(d70 x x' d)*x' 1%nat.
Definition d72 (x x' d:vec) : R := v27 x*(d 4%nat)+(d27 x x' d)*x' 4%nat.
Definition d73 (x x' d:vec) : R := d71 x x' d-d72 x x' d.
Definition d74 (x x' d:vec) : R := v25 x*(d 2%nat)+(d25 x x' d)*x' 2%nat.
Definition d75 (x x' d:vec) : R := d73 x x' d+d74 x x' d.
Definition d76 (x x' d:vec) : R := x 6%nat*(d75 x x' d).
Definition d77 (x x' d:vec) : R := facR (2) (d76 x x' d).
Definition d78 (x x' d:vec) : R := v26 x*(d 4%nat)+(d26 x x' d)*x' 4%nat.
Definition d79 (x x' d:vec) : R := v8 x*(d10 x x' d)+(d8 x x' d)*v10 x'.
Definition d80 (x x' d:vec) : R := v79 x*(d 3%nat)+(d79 x x' d)*x' 3%nat.
Definition d81 (x x' d:vec) : R := v25 x*(d 0%nat)+(d25 x x' d)*x' 0%nat.
Definition d82 (x x' d:vec) : R := d80 x x' d-d81 x x' d.
Definition d83 (x x' d:vec) : R := d78 x x' d+d82 x x' d.
Definition d84 (x x' d:vec) : R := facR (2) (d83 x x' d).
Definition d85 (x x' d:vec) : R := v24 x*(d 0%nat)+(d24 x x' d)*x' 0%nat.
Definition d86 (x x' d:vec) : R := v23 x*(d 2%nat)+(d23 x x' d)*x' 2%nat.
Definition d87 (x x' d:vec) : R := d85 x x' d-d86 x x' d.
Definition d88 (x x' d:vec) : R := v9 x*(d10 x x' d)+(d9 x x' d)*v10 x'.
Definition d89 (x x' d:vec) : R := v88 x*(d 5%nat)+(d88 x x' d)*x' 5%nat.
Definition d90 (x x' d:vec) : R := d87 x x' d+d89 x x' d.
Definition d91 (x x' d:vec) : R := facR (2) (d90 x x' d).
Definition d92 (x x' d:vec) : R := d63 x x' d+d69 x x' d.
Definition d93 (x x' d:vec) : R := d58 x x' d+d92 x x' d.
Definition d94 (x x' d:vec) : R := x 0%nat*(d93 x x' d)+(d 0%nat)*v93 x'.
Definition d95 (x x' d:vec) : R := v27 x*(d 5%nat)+(d27 x x' d)*x' 5%nat.
Definition d96 (x x' d:vec) : R := v25 x*(d 3%nat)+(d25 x x' d)*x' 3%nat.
Definition d97 (x x' d:vec) : R := d95 x x' d-d96 x x' d.
Definition d98 (x x' d:vec) : R := d94 x x' d+d97 x x' d.
Definition d99 (x x' d:vec) : R := facR (-2) (d98 x x' d).
Definition d100 (x x' d:vec) : R := x 6%nat*(d92 x x' d).
Definition d101 (x x' d:vec) : R := d52 x x' d+d100 x x' d.
Definition d102 (x x' d:vec) : R := x 2%nat*(d101 x x' d)+(d 2%nat)*v101 x'.
Definition d103 (x x' d:vec) : R := v25 x*(d 1%nat)+(d25 x x' d)*x' 1%nat.
Definition d104 (x x' d:vec) : R := x 6%nat*(d103 x x' d).
Definition d105 (x x' d:vec) : R := v26 x*(d 5%nat)+(d26 x x' d)*x' 5%nat.
Definition d106 (x x' d:vec) : R := d104 x x' d-d105 x x' d.
Definition d107 (x x' d:vec) : R := d102 x x' d+d106 x x' d.
Definition d108 (x x' d:vec) : R := facR (-2) (d107 x x' d).
Definition d109 (x x' d:vec) : R := d58 x x' d+d69 x x' d.
Definition d110 (x x' d:vec) : R := x 6%nat*(d109 x x' d).
Definition d111 (x x' d:vec) : R := d52 x x' d+d110 x x' d.
Definition d112 (x x' d:vec) : R := x 4%nat*(d111 x x' d)+(d 4%nat)*v111 x'.
Definition d113 (x x' d:vec) : R := v23 x*(d 3%nat)+(d23 x x' d)*x' 3%nat.
Definition d114 (x x' d:vec) : R := v24 x*(d 1%nat)+(d24 x x' d)*x' 1%nat.
Definition d115 (x x' d:vec) : R := x 6%nat*(d114 x x' d).
Definition d116 (x x' d:vec) : R := d113 x x' d-d115 x x' d.
Definition d117 (x x' d:vec) : R := d112 x x' d+d116 x x' d.
Definition d118 (x x' d:vec) : R := facR (-2) (d117 x x' d).
Lemma e119 x x' : par x x' -> v119 x = v119 x'. Proof. intro H. unfold v119. rewrite (proj1 H). reflexivity. Qed.
Lemma f0 x x' : par x x' -> v0 x-v0 x' = d0 x x' (fun k => x k-x' k).
Proof. intro H.  unfold d0,facR. unfold v0,facR. ring. Qed.
Lemma f1 x x' : par x x' -> v1 x-v1 x' = d1 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 (proj2 H)) as h7. pose proof (f0 x x' H) as q0. unfold d1,facR. rewrite ?h7. rewrite <- ?q0. unfold v1,facR. rewrite ?h7. ring. Qed.
Lemma f2 x x' : par x x' -> v2 x-v2 x' = d2 x x' (fun k => x k-x' k).
Proof. intro H.  unfold d2,facR. unfold v2,facR. ring. Qed.
Lemma f3 x x' : par x x' -> v3 x-v3 x' = d3 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f2 x x' H) as q2. pose proof (f1 x x' H) as q1. unfold d3,facR. rewrite <- ?q2. rewrite <- ?q1. unfold v3,facR. ring. Qed.
Lemma f4 x x' : par x x' -> v4 x-v4 x' = d4 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f3 x x' H) as q3. unfold d4,facR. rewrite ?h6. rewrite <- ?q3. unfold v4,facR. rewrite ?h6. ring. Qed.
Lemma f5 x x' : par x x' -> v5 x-v5 x' = d5 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f1 x x' H) as q1. unfold d5,facR. rewrite ?h6. rewrite <- ?q1. unfold v5,facR. rewrite ?h6. ring. Qed.
Lemma f6 x x' : par x x' -> v6 x-v6 x' = d6 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f2 x x' H) as q2. unfold d6,facR. rewrite ?h6. rewrite <- ?q2. unfold v6,facR. rewrite ?h6. ring. Qed.
Lemma f7 x x' : par x x' -> v7 x-v7 x' = d7 x x' (fun k => x k-x' k).
Proof. intro H.  unfold d7,facR. unfold v7,facR. ring. Qed.
Lemma f8 x x' : par x x' -> v8 x-v8 x' = d8 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f7 x x' H) as q7. pose proof (f5 x x' H) as q5. unfold d8,facR. rewrite <- ?q7. rewrite <- ?q5. unfold v8,facR. ring. Qed.
Lemma f9 x x' : par x x' -> v9 x-v9 x' = d9 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f7 x x' H) as q7. pose proof (f6 x x' H) as q6. unfold d9,facR. rewrite <- ?q7. rewrite <- ?q6. unfold v9,facR. ring. Qed.
Lemma f10 x x' : par x x' -> v10 x-v10 x' = d10 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f7 x x' H) as q7. pose proof (f4 x x' H) as q4. unfold d10,facR. rewrite <- ?q7. rewrite <- ?q4. unfold v10,facR. ring. Qed.
Lemma f11 x x' : par x x' -> v11 x-v11 x' = d11 x x' (fun k => x k-x' k).
Proof. intro H.  unfold d11,facR. unfold v11,facR. ring. Qed.
Lemma f12 x x' : par x x' -> v12 x-v12 x' = d12 x x' (fun k => x k-x' k).
Proof. intro H.  unfold d12,facR. unfold v12,facR. ring. Qed.
Lemma f13 x x' : par x x' -> v13 x-v13 x' = d13 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f11 x x' H) as q11. pose proof (f12 x x' H) as q12. unfold d13,facR. rewrite <- ?q11. rewrite <- ?q12. unfold v13,facR. ring. Qed.
Lemma f14 x x' : par x x' -> v14 x-v14 x' = d14 x x' (fun k => x k-x' k).
Proof. intro H.  unfold d14,facR. unfold v14,facR. ring. Qed.
Lemma f15 x x' : par x x' -> v15 x-v15 x' = d15 x x' (fun k => x k-x' k).
Proof. intro H.  unfold d15,facR. unfold v15,facR. ring. Qed.
Lemma f16 x x' : par x x' -> v16 x-v16 x' = d16 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f15 x x' H) as q15. unfold d16,facR. rewrite ?h6. rewrite <- ?q15. unfold v16,facR. rewrite ?h6. ring. Qed.
Lemma f17 x x' : par x x' -> v17 x-v17 x' = d17 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f14 x x' H) as q14. pose proof (f16 x x' H) as q16. unfold d17,facR. rewrite <- ?q14. rewrite <- ?q16. unfold v17,facR. ring. Qed.
Lemma f18 x x' : par x x' -> v18 x-v18 x' = d18 x x' (fun k => x k-x' k).
Proof. intro H.  unfold d18,facR. unfold v18,facR. ring. Qed.
Lemma f19 x x' : par x x' -> v19 x-v19 x' = d19 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f18 x x' H) as q18. unfold d19,facR. rewrite ?h6. rewrite <- ?q18. unfold v19,facR. rewrite ?h6. ring. Qed.
Lemma f20 x x' : par x x' -> v20 x-v20 x' = d20 x x' (fun k => x k-x' k).
Proof. intro H.  unfold d20,facR. unfold v20,facR. ring. Qed.
Lemma f21 x x' : par x x' -> v21 x-v21 x' = d21 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f19 x x' H) as q19. pose proof (f20 x x' H) as q20. unfold d21,facR. rewrite <- ?q19. rewrite <- ?q20. unfold v21,facR. ring. Qed.
Lemma f22 x x' : par x x' -> v22 x-v22 x' = d22 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f4 x x' H) as q4. pose proof (f13 x x' H) as q13. unfold d22,facR. rewrite <- ?q4. rewrite <- ?q13. unfold v22,facR. ring. Qed.
Lemma f23 x x' : par x x' -> v23 x-v23 x' = d23 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f22 x x' H) as q22. unfold d23,facR. rewrite ?h6. rewrite <- ?q22. unfold v23,facR. rewrite ?h6. ring. Qed.
Lemma f24 x x' : par x x' -> v24 x-v24 x' = d24 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f8 x x' H) as q8. pose proof (f17 x x' H) as q17. unfold d24,facR. rewrite <- ?q8. rewrite <- ?q17. unfold v24,facR. ring. Qed.
Lemma f25 x x' : par x x' -> v25 x-v25 x' = d25 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f9 x x' H) as q9. pose proof (f21 x x' H) as q21. unfold d25,facR. rewrite <- ?q9. rewrite <- ?q21. unfold v25,facR. ring. Qed.
Lemma f26 x x' : par x x' -> v26 x-v26 x' = d26 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 (proj2 H)) as h7. pose proof (f23 x x' H) as q23. unfold d26,facR. rewrite ?h7. rewrite <- ?q23. unfold v26,facR. rewrite ?h7. ring. Qed.
Lemma f27 x x' : par x x' -> v27 x-v27 x' = d27 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 (proj2 H)) as h7. pose proof (f24 x x' H) as q24. unfold d27,facR. rewrite ?h7. rewrite <- ?q24. unfold v27,facR. rewrite ?h7. ring. Qed.
Lemma f28 x x' : par x x' -> v28 x-v28 x' = d28 x x' (fun k => x k-x' k).
Proof. intro H.  unfold d28,facR. unfold v28,facR. ring. Qed.
Lemma f29 x x' : par x x' -> v29 x-v29 x' = d29 x x' (fun k => x k-x' k).
Proof. intro H.  unfold d29,facR. unfold v29,facR. ring. Qed.
Lemma f30 x x' : par x x' -> v30 x-v30 x' = d30 x x' (fun k => x k-x' k).
Proof. intro H.  unfold d30,facR. unfold v30,facR. ring. Qed.
Lemma f31 x x' : par x x' -> v31 x-v31 x' = d31 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 (proj2 H)) as h7. pose proof (f30 x x' H) as q30. unfold d31,facR. rewrite ?h7. rewrite <- ?q30. unfold v31,facR. rewrite ?h7. ring. Qed.
Lemma f32 x x' : par x x' -> v32 x-v32 x' = d32 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f13 x x' H) as q13. unfold d32,facR. rewrite <- ?q13. unfold v32,facR. ring. Qed.
Lemma f33 x x' : par x x' -> v33 x-v33 x' = d33 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 (proj2 H)) as h7. pose proof (f32 x x' H) as q32. unfold d33,facR. rewrite ?h7. rewrite <- ?q32. unfold v33,facR. rewrite ?h7. ring. Qed.
Lemma f34 x x' : par x x' -> v34 x-v34 x' = d34 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f10 x x' H) as q10. pose proof (f28 x x' H) as q28. unfold d34,facR. rewrite <- ?q10. rewrite <- ?q28. unfold v34,facR. ring. Qed.
Lemma f35 x x' : par x x' -> v35 x-v35 x' = d35 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f33 x x' H) as q33. pose proof (f34 x x' H) as q34. unfold d35,facR. rewrite <- ?q33. rewrite <- ?q34. unfold v35,facR. ring. Qed.
Lemma f36 x x' : par x x' -> v36 x-v36 x' = d36 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f17 x x' H) as q17. unfold d36,facR. rewrite <- ?q17. unfold v36,facR. ring. Qed.
Lemma f37 x x' : par x x' -> v37 x-v37 x' = d37 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 (proj2 H)) as h7. pose proof (f36 x x' H) as q36. unfold d37,facR. rewrite ?h7. rewrite <- ?q36. unfold v37,facR. rewrite ?h7. ring. Qed.
Lemma f38 x x' : par x x' -> v38 x-v38 x' = d38 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f10 x x' H) as q10. pose proof (f29 x x' H) as q29. unfold d38,facR. rewrite <- ?q10. rewrite <- ?q29. unfold v38,facR. ring. Qed.
Lemma f39 x x' : par x x' -> v39 x-v39 x' = d39 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f37 x x' H) as q37. pose proof (f38 x x' H) as q38. unfold d39,facR. rewrite <- ?q37. rewrite <- ?q38. unfold v39,facR. ring. Qed.
Lemma f40 x x' : par x x' -> v40 x-v40 x' = d40 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f21 x x' H) as q21. unfold d40,facR. rewrite <- ?q21. unfold v40,facR. ring. Qed.
Lemma f41 x x' : par x x' -> v41 x-v41 x' = d41 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f10 x x' H) as q10. pose proof (f31 x x' H) as q31. unfold d41,facR. rewrite <- ?q10. rewrite <- ?q31. unfold v41,facR. ring. Qed.
Lemma f42 x x' : par x x' -> v42 x-v42 x' = d42 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f40 x x' H) as q40. pose proof (f41 x x' H) as q41. unfold d42,facR. rewrite <- ?q40. rewrite <- ?q41. unfold v42,facR. ring. Qed.
Lemma f43 x x' : par x x' -> v43 x-v43 x' = d43 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f8 x x' H) as q8. pose proof (f9 x x' H) as q9. unfold d43,facR. rewrite <- ?q8. rewrite <- ?q9. unfold v43,facR. ring. Qed.
Lemma f44 x x' : par x x' -> v44 x-v44 x' = d44 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj2 (proj2 H)) as h8. pose proof (f3 x x' H) as q3. unfold d44,facR. rewrite ?h8. rewrite <- ?q3. unfold v44,facR. rewrite ?h8. ring. Qed.
Lemma f45 x x' : par x x' -> v45 x-v45 x' = d45 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f35 x x' H) as q35. unfold d45,facR. rewrite ?h6. rewrite <- ?q35. unfold v45,facR. rewrite ?h6. ring. Qed.
Lemma f46 x x' : par x x' -> v46 x-v46 x' = d46 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f8 x x' H) as q8. pose proof (f9 x x' H) as q9. unfold d46,facR. rewrite <- ?q8. rewrite <- ?q9. unfold v46,facR. ring. Qed.
Lemma f47 x x' : par x x' -> v47 x-v47 x' = d47 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f46 x x' H) as q46. unfold d47,facR. rewrite <- ?q46. unfold v47,facR. ring. Qed.
Lemma f48 x x' : par x x' -> v48 x-v48 x' = d48 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f45 x x' H) as q45. pose proof (f47 x x' H) as q47. unfold d48,facR. rewrite <- ?q45. rewrite <- ?q47. unfold v48,facR. ring. Qed.
Lemma f49 x x' : par x x' -> v49 x-v49 x' = d49 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f48 x x' H) as q48. unfold d49,facR. rewrite ?h6. rewrite <- ?q48. unfold v49,facR. rewrite ?h6. ring. Qed.
Lemma f50 x x' : par x x' -> v50 x-v50 x' = d50 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj2 (proj2 H)) as h8. pose proof (f43 x x' H) as q43. unfold d50,facR. rewrite ?h8. rewrite <- ?q43. unfold v50,facR. rewrite ?h8. ring. Qed.
Lemma f51 x x' : par x x' -> v51 x-v51 x' = d51 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f50 x x' H) as q50. unfold d51,facR. rewrite <- ?q50. unfold v51,facR. ring. Qed.
Lemma f52 x x' : par x x' -> v52 x-v52 x' = d52 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f49 x x' H) as q49. pose proof (f51 x x' H) as q51. unfold d52,facR. rewrite <- ?q49. rewrite <- ?q51. unfold v52,facR. ring. Qed.
Lemma f53 x x' : par x x' -> v53 x-v53 x' = d53 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f4 x x' H) as q4. unfold d53,facR. rewrite <- ?q4. unfold v53,facR. ring. Qed.
Lemma f54 x x' : par x x' -> v54 x-v54 x' = d54 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f44 x x' H) as q44. pose proof (f9 x x' H) as q9. unfold d54,facR. rewrite <- ?q44. rewrite <- ?q9. unfold v54,facR. ring. Qed.
Lemma f55 x x' : par x x' -> v55 x-v55 x' = d55 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f9 x x' H) as q9. pose proof (f54 x x' H) as q54. unfold d55,facR. rewrite <- ?q9. rewrite <- ?q54. unfold v55,facR. ring. Qed.
Lemma f56 x x' : par x x' -> v56 x-v56 x' = d56 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f55 x x' H) as q55. unfold d56,facR. rewrite <- ?q55. unfold v56,facR. ring. Qed.
Lemma f57 x x' : par x x' -> v57 x-v57 x' = d57 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f53 x x' H) as q53. pose proof (f56 x x' H) as q56. unfold d57,facR. rewrite <- ?q53. rewrite <- ?q56. unfold v57,facR. ring. Qed.
Lemma f58 x x' : par x x' -> v58 x-v58 x' = d58 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f39 x x' H) as q39. pose proof (f57 x x' H) as q57. unfold d58,facR. rewrite <- ?q39. rewrite <- ?q57. unfold v58,facR. ring. Qed.
Lemma f59 x x' : par x x' -> v59 x-v59 x' = d59 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f44 x x' H) as q44. pose proof (f8 x x' H) as q8. unfold d59,facR. rewrite <- ?q44. rewrite <- ?q8. unfold v59,facR. ring. Qed.
Lemma f60 x x' : par x x' -> v60 x-v60 x' = d60 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f8 x x' H) as q8. pose proof (f59 x x' H) as q59. unfold d60,facR. rewrite <- ?q8. rewrite <- ?q59. unfold v60,facR. ring. Qed.
Lemma f61 x x' : par x x' -> v61 x-v61 x' = d61 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f60 x x' H) as q60. unfold d61,facR. rewrite <- ?q60. unfold v61,facR. ring. Qed.
Lemma f62 x x' : par x x' -> v62 x-v62 x' = d62 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f53 x x' H) as q53. pose proof (f61 x x' H) as q61. unfold d62,facR. rewrite <- ?q53. rewrite <- ?q61. unfold v62,facR. ring. Qed.
Lemma f63 x x' : par x x' -> v63 x-v63 x' = d63 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f42 x x' H) as q42. pose proof (f62 x x' H) as q62. unfold d63,facR. rewrite <- ?q42. rewrite <- ?q62. unfold v63,facR. ring. Qed.
Lemma f64 x x' : par x x' -> v64 x-v64 x' = d64 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f4 x x' H) as q4. pose proof (f28 x x' H) as q28. unfold d64,facR. rewrite <- ?q4. rewrite <- ?q28. unfold v64,facR. ring. Qed.
Lemma f65 x x' : par x x' -> v65 x-v65 x' = d65 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f64 x x' H) as q64. unfold d65,facR. rewrite ?h6. rewrite <- ?q64. unfold v65,facR. rewrite ?h6. ring. Qed.
Lemma f66 x x' : par x x' -> v66 x-v66 x' = d66 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f8 x x' H) as q8. pose proof (f29 x x' H) as q29. unfold d66,facR. rewrite <- ?q8. rewrite <- ?q29. unfold v66,facR. ring. Qed.
Lemma f67 x x' : par x x' -> v67 x-v67 x' = d67 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f9 x x' H) as q9. pose proof (f31 x x' H) as q31. unfold d67,facR. rewrite <- ?q9. rewrite <- ?q31. unfold v67,facR. ring. Qed.
Lemma f68 x x' : par x x' -> v68 x-v68 x' = d68 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f66 x x' H) as q66. pose proof (f67 x x' H) as q67. unfold d68,facR. rewrite <- ?q66. rewrite <- ?q67. unfold v68,facR. ring. Qed.
Lemma f69 x x' : par x x' -> v69 x-v69 x' = d69 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f65 x x' H) as q65. pose proof (f68 x x' H) as q68. unfold d69,facR. rewrite <- ?q65. rewrite <- ?q68. unfold v69,facR. ring. Qed.
Lemma f70 x x' : par x x' -> v70 x-v70 x' = d70 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f4 x x' H) as q4. pose proof (f10 x x' H) as q10. unfold d70,facR. rewrite <- ?q4. rewrite <- ?q10. unfold v70,facR. ring. Qed.
Lemma f71 x x' : par x x' -> v71 x-v71 x' = d71 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f70 x x' H) as q70. unfold d71,facR. rewrite <- ?q70. unfold v71,facR. ring. Qed.
Lemma f72 x x' : par x x' -> v72 x-v72 x' = d72 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f27 x x' H) as q27. unfold d72,facR. rewrite <- ?q27. unfold v72,facR. ring. Qed.
Lemma f73 x x' : par x x' -> v73 x-v73 x' = d73 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f71 x x' H) as q71. pose proof (f72 x x' H) as q72. unfold d73,facR. rewrite <- ?q71. rewrite <- ?q72. unfold v73,facR. ring. Qed.
Lemma f74 x x' : par x x' -> v74 x-v74 x' = d74 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f25 x x' H) as q25. unfold d74,facR. rewrite <- ?q25. unfold v74,facR. ring. Qed.
Lemma f75 x x' : par x x' -> v75 x-v75 x' = d75 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f73 x x' H) as q73. pose proof (f74 x x' H) as q74. unfold d75,facR. rewrite <- ?q73. rewrite <- ?q74. unfold v75,facR. ring. Qed.
Lemma f76 x x' : par x x' -> v76 x-v76 x' = d76 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f75 x x' H) as q75. unfold d76,facR. rewrite ?h6. rewrite <- ?q75. unfold v76,facR. rewrite ?h6. ring. Qed.
Lemma f77 x x' : par x x' -> v77 x-v77 x' = d77 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f76 x x' H) as q76. unfold d77,facR. rewrite <- ?q76. unfold v77,facR. ring. Qed.
Lemma f78 x x' : par x x' -> v78 x-v78 x' = d78 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f26 x x' H) as q26. unfold d78,facR. rewrite <- ?q26. unfold v78,facR. ring. Qed.
Lemma f79 x x' : par x x' -> v79 x-v79 x' = d79 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f8 x x' H) as q8. pose proof (f10 x x' H) as q10. unfold d79,facR. rewrite <- ?q8. rewrite <- ?q10. unfold v79,facR. ring. Qed.
Lemma f80 x x' : par x x' -> v80 x-v80 x' = d80 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f79 x x' H) as q79. unfold d80,facR. rewrite <- ?q79. unfold v80,facR. ring. Qed.
Lemma f81 x x' : par x x' -> v81 x-v81 x' = d81 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f25 x x' H) as q25. unfold d81,facR. rewrite <- ?q25. unfold v81,facR. ring. Qed.
Lemma f82 x x' : par x x' -> v82 x-v82 x' = d82 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f80 x x' H) as q80. pose proof (f81 x x' H) as q81. unfold d82,facR. rewrite <- ?q80. rewrite <- ?q81. unfold v82,facR. ring. Qed.
Lemma f83 x x' : par x x' -> v83 x-v83 x' = d83 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f78 x x' H) as q78. pose proof (f82 x x' H) as q82. unfold d83,facR. rewrite <- ?q78. rewrite <- ?q82. unfold v83,facR. ring. Qed.
Lemma f84 x x' : par x x' -> v84 x-v84 x' = d84 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f83 x x' H) as q83. unfold d84,facR. rewrite <- ?q83. unfold v84,facR. ring. Qed.
Lemma f85 x x' : par x x' -> v85 x-v85 x' = d85 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f24 x x' H) as q24. unfold d85,facR. rewrite <- ?q24. unfold v85,facR. ring. Qed.
Lemma f86 x x' : par x x' -> v86 x-v86 x' = d86 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f23 x x' H) as q23. unfold d86,facR. rewrite <- ?q23. unfold v86,facR. ring. Qed.
Lemma f87 x x' : par x x' -> v87 x-v87 x' = d87 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f85 x x' H) as q85. pose proof (f86 x x' H) as q86. unfold d87,facR. rewrite <- ?q85. rewrite <- ?q86. unfold v87,facR. ring. Qed.
Lemma f88 x x' : par x x' -> v88 x-v88 x' = d88 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f9 x x' H) as q9. pose proof (f10 x x' H) as q10. unfold d88,facR. rewrite <- ?q9. rewrite <- ?q10. unfold v88,facR. ring. Qed.
Lemma f89 x x' : par x x' -> v89 x-v89 x' = d89 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f88 x x' H) as q88. unfold d89,facR. rewrite <- ?q88. unfold v89,facR. ring. Qed.
Lemma f90 x x' : par x x' -> v90 x-v90 x' = d90 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f87 x x' H) as q87. pose proof (f89 x x' H) as q89. unfold d90,facR. rewrite <- ?q87. rewrite <- ?q89. unfold v90,facR. ring. Qed.
Lemma f91 x x' : par x x' -> v91 x-v91 x' = d91 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f90 x x' H) as q90. unfold d91,facR. rewrite <- ?q90. unfold v91,facR. ring. Qed.
Lemma f92 x x' : par x x' -> v92 x-v92 x' = d92 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f63 x x' H) as q63. pose proof (f69 x x' H) as q69. unfold d92,facR. rewrite <- ?q63. rewrite <- ?q69. unfold v92,facR. ring. Qed.
Lemma f93 x x' : par x x' -> v93 x-v93 x' = d93 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f58 x x' H) as q58. pose proof (f92 x x' H) as q92. unfold d93,facR. rewrite <- ?q58. rewrite <- ?q92. unfold v93,facR. ring. Qed.
Lemma f94 x x' : par x x' -> v94 x-v94 x' = d94 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f93 x x' H) as q93. unfold d94,facR. rewrite <- ?q93. unfold v94,facR. ring. Qed.
Lemma f95 x x' : par x x' -> v95 x-v95 x' = d95 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f27 x x' H) as q27. unfold d95,facR. rewrite <- ?q27. unfold v95,facR. ring. Qed.
Lemma f96 x x' : par x x' -> v96 x-v96 x' = d96 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f25 x x' H) as q25. unfold d96,facR. rewrite <- ?q25. unfold v96,facR. ring. Qed.
Lemma f97 x x' : par x x' -> v97 x-v97 x' = d97 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f95 x x' H) as q95. pose proof (f96 x x' H) as q96. unfold d97,facR. rewrite <- ?q95. rewrite <- ?q96. unfold v97,facR. ring. Qed.
Lemma f98 x x' : par x x' -> v98 x-v98 x' = d98 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f94 x x' H) as q94. pose proof (f97 x x' H) as q97. unfold d98,facR. rewrite <- ?q94. rewrite <- ?q97. unfold v98,facR. ring. Qed.
Lemma f99 x x' : par x x' -> v99 x-v99 x' = d99 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f98 x x' H) as q98. unfold d99,facR. rewrite <- ?q98. unfold v99,facR. ring. Qed.
Lemma f100 x x' : par x x' -> v100 x-v100 x' = d100 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f92 x x' H) as q92. unfold d100,facR. rewrite ?h6. rewrite <- ?q92. unfold v100,facR. rewrite ?h6. ring. Qed.
Lemma f101 x x' : par x x' -> v101 x-v101 x' = d101 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f52 x x' H) as q52. pose proof (f100 x x' H) as q100. unfold d101,facR. rewrite <- ?q52. rewrite <- ?q100. unfold v101,facR. ring. Qed.
Lemma f102 x x' : par x x' -> v102 x-v102 x' = d102 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f101 x x' H) as q101. unfold d102,facR. rewrite <- ?q101. unfold v102,facR. ring. Qed.
Lemma f103 x x' : par x x' -> v103 x-v103 x' = d103 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f25 x x' H) as q25. unfold d103,facR. rewrite <- ?q25. unfold v103,facR. ring. Qed.
Lemma f104 x x' : par x x' -> v104 x-v104 x' = d104 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f103 x x' H) as q103. unfold d104,facR. rewrite ?h6. rewrite <- ?q103. unfold v104,facR. rewrite ?h6. ring. Qed.
Lemma f105 x x' : par x x' -> v105 x-v105 x' = d105 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f26 x x' H) as q26. unfold d105,facR. rewrite <- ?q26. unfold v105,facR. ring. Qed.
Lemma f106 x x' : par x x' -> v106 x-v106 x' = d106 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f104 x x' H) as q104. pose proof (f105 x x' H) as q105. unfold d106,facR. rewrite <- ?q104. rewrite <- ?q105. unfold v106,facR. ring. Qed.
Lemma f107 x x' : par x x' -> v107 x-v107 x' = d107 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f102 x x' H) as q102. pose proof (f106 x x' H) as q106. unfold d107,facR. rewrite <- ?q102. rewrite <- ?q106. unfold v107,facR. ring. Qed.
Lemma f108 x x' : par x x' -> v108 x-v108 x' = d108 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f107 x x' H) as q107. unfold d108,facR. rewrite <- ?q107. unfold v108,facR. ring. Qed.
Lemma f109 x x' : par x x' -> v109 x-v109 x' = d109 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f58 x x' H) as q58. pose proof (f69 x x' H) as q69. unfold d109,facR. rewrite <- ?q58. rewrite <- ?q69. unfold v109,facR. ring. Qed.
Lemma f110 x x' : par x x' -> v110 x-v110 x' = d110 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f109 x x' H) as q109. unfold d110,facR. rewrite ?h6. rewrite <- ?q109. unfold v110,facR. rewrite ?h6. ring. Qed.
Lemma f111 x x' : par x x' -> v111 x-v111 x' = d111 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f52 x x' H) as q52. pose proof (f110 x x' H) as q110. unfold d111,facR. rewrite <- ?q52. rewrite <- ?q110. unfold v111,facR. ring. Qed.
Lemma f112 x x' : par x x' -> v112 x-v112 x' = d112 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f111 x x' H) as q111. unfold d112,facR. rewrite <- ?q111. unfold v112,facR. ring. Qed.
Lemma f113 x x' : par x x' -> v113 x-v113 x' = d113 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f23 x x' H) as q23. unfold d113,facR. rewrite <- ?q23. unfold v113,facR. ring. Qed.
Lemma f114 x x' : par x x' -> v114 x-v114 x' = d114 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f24 x x' H) as q24. unfold d114,facR. rewrite <- ?q24. unfold v114,facR. ring. Qed.
Lemma f115 x x' : par x x' -> v115 x-v115 x' = d115 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (proj1 H) as h6. pose proof (f114 x x' H) as q114. unfold d115,facR. rewrite ?h6. rewrite <- ?q114. unfold v115,facR. rewrite ?h6. ring. Qed.
Lemma f116 x x' : par x x' -> v116 x-v116 x' = d116 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f113 x x' H) as q113. pose proof (f115 x x' H) as q115. unfold d116,facR. rewrite <- ?q113. rewrite <- ?q115. unfold v116,facR. ring. Qed.
Lemma f117 x x' : par x x' -> v117 x-v117 x' = d117 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f112 x x' H) as q112. pose proof (f116 x x' H) as q116. unfold d117,facR. rewrite <- ?q112. rewrite <- ?q116. unfold v117,facR. ring. Qed.
Lemma f118 x x' : par x x' -> v118 x-v118 x' = d118 x x' (fun k => x k-x' k).
Proof. intro H. pose proof (f117 x x' H) as q117. unfold d118,facR. rewrite <- ?q117. unfold v118,facR. ring. Qed.
Lemma p0 x x' u w : d0 x x' (fun k => u k+w k) = d0 x x' u+d0 x x' w. Proof. unfold d0,facR. ring. Qed.
Lemma p1 x x' u w : d1 x x' (fun k => u k+w k) = d1 x x' u+d1 x x' w. Proof. unfold d1,facR. rewrite ?p0. ring. Qed.
Lemma p2 x x' u w : d2 x x' (fun k => u k+w k) = d2 x x' u+d2 x x' w. Proof. unfold d2,facR. ring. Qed.
Lemma p3 x x' u w : d3 x x' (fun k => u k+w k) = d3 x x' u+d3 x x' w. Proof. unfold d3,facR. rewrite ?p2. rewrite ?p1. ring. Qed.
Lemma p4 x x' u w : d4 x x' (fun k => u k+w k) = d4 x x' u+d4 x x' w. Proof. unfold d4,facR. rewrite ?p3. ring. Qed.
Lemma p5 x x' u w : d5 x x' (fun k => u k+w k) = d5 x x' u+d5 x x' w. Proof. unfold d5,facR. rewrite ?p1. ring. Qed.
Lemma p6 x x' u w : d6 x x' (fun k => u k+w k) = d6 x x' u+d6 x x' w. Proof. unfold d6,facR. rewrite ?p2. ring. Qed.
Lemma p7 x x' u w : d7 x x' (fun k => u k+w k) = d7 x x' u+d7 x x' w. Proof. unfold d7,facR. ring. Qed.
Lemma p8 x x' u w : d8 x x' (fun k => u k+w k) = d8 x x' u+d8 x x' w. Proof. unfold d8,facR. rewrite ?p7. rewrite ?p5. ring. Qed.
Lemma p9 x x' u w : d9 x x' (fun k => u k+w k) = d9 x x' u+d9 x x' w. Proof. unfold d9,facR. rewrite ?p7. rewrite ?p6. ring. Qed.
Lemma p10 x x' u w : d10 x x' (fun k => u k+w k) = d10 x x' u+d10 x x' w. Proof. unfold d10,facR. rewrite ?p7. rewrite ?p4. ring. Qed.
Lemma p11 x x' u w : d11 x x' (fun k => u k+w k) = d11 x x' u+d11 x x' w. Proof. unfold d11,facR. ring. Qed.
Lemma p12 x x' u w : d12 x x' (fun k => u k+w k) = d12 x x' u+d12 x x' w. Proof. unfold d12,facR. ring. Qed.
Lemma p13 x x' u w : d13 x x' (fun k => u k+w k) = d13 x x' u+d13 x x' w. Proof. unfold d13,facR. rewrite ?p11. rewrite ?p12. ring. Qed.
Lemma p14 x x' u w : d14 x x' (fun k => u k+w k) = d14 x x' u+d14 x x' w. Proof. unfold d14,facR. ring. Qed.
Lemma p15 x x' u w : d15 x x' (fun k => u k+w k) = d15 x x' u+d15 x x' w. Proof. unfold d15,facR. ring. Qed.
Lemma p16 x x' u w : d16 x x' (fun k => u k+w k) = d16 x x' u+d16 x x' w. Proof. unfold d16,facR. rewrite ?p15. ring. Qed.
Lemma p17 x x' u w : d17 x x' (fun k => u k+w k) = d17 x x' u+d17 x x' w. Proof. unfold d17,facR. rewrite ?p14. rewrite ?p16. ring. Qed.
Lemma p18 x x' u w : d18 x x' (fun k => u k+w k) = d18 x x' u+d18 x x' w. Proof. unfold d18,facR. ring. Qed.
Lemma p19 x x' u w : d19 x x' (fun k => u k+w k) = d19 x x' u+d19 x x' w. Proof. unfold d19,facR. rewrite ?p18. ring. Qed.
Lemma p20 x x' u w : d20 x x' (fun k => u k+w k) = d20 x x' u+d20 x x' w. Proof. unfold d20,facR. ring. Qed.
Lemma p21 x x' u w : d21 x x' (fun k => u k+w k) = d21 x x' u+d21 x x' w. Proof. unfold d21,facR. rewrite ?p19. rewrite ?p20. ring. Qed.
Lemma p22 x x' u w : d22 x x' (fun k => u k+w k) = d22 x x' u+d22 x x' w. Proof. unfold d22,facR. rewrite ?p4. rewrite ?p13. ring. Qed.
Lemma p23 x x' u w : d23 x x' (fun k => u k+w k) = d23 x x' u+d23 x x' w. Proof. unfold d23,facR. rewrite ?p22. ring. Qed.
Lemma p24 x x' u w : d24 x x' (fun k => u k+w k) = d24 x x' u+d24 x x' w. Proof. unfold d24,facR. rewrite ?p8. rewrite ?p17. ring. Qed.
Lemma p25 x x' u w : d25 x x' (fun k => u k+w k) = d25 x x' u+d25 x x' w. Proof. unfold d25,facR. rewrite ?p9. rewrite ?p21. ring. Qed.
Lemma p26 x x' u w : d26 x x' (fun k => u k+w k) = d26 x x' u+d26 x x' w. Proof. unfold d26,facR. rewrite ?p23. ring. Qed.
Lemma p27 x x' u w : d27 x x' (fun k => u k+w k) = d27 x x' u+d27 x x' w. Proof. unfold d27,facR. rewrite ?p24. ring. Qed.
Lemma p28 x x' u w : d28 x x' (fun k => u k+w k) = d28 x x' u+d28 x x' w. Proof. unfold d28,facR. ring. Qed.
Lemma p29 x x' u w : d29 x x' (fun k => u k+w k) = d29 x x' u+d29 x x' w. Proof. unfold d29,facR. ring. Qed.
Lemma p30 x x' u w : d30 x x' (fun k => u k+w k) = d30 x x' u+d30 x x' w. Proof. unfold d30,facR. ring. Qed.
Lemma p31 x x' u w : d31 x x' (fun k => u k+w k) = d31 x x' u+d31 x x' w. Proof. unfold d31,facR. rewrite ?p30. ring. Qed.
Lemma p32 x x' u w : d32 x x' (fun k => u k+w k) = d32 x x' u+d32 x x' w. Proof. unfold d32,facR. rewrite ?p13. ring. Qed.
Lemma p33 x x' u w : d33 x x' (fun k => u k+w k) = d33 x x' u+d33 x x' w. Proof. unfold d33,facR. rewrite ?p32. ring. Qed.
Lemma p34 x x' u w : d34 x x' (fun k => u k+w k) = d34 x x' u+d34 x x' w. Proof. unfold d34,facR. rewrite ?p10. rewrite ?p28. ring. Qed.
Lemma p35 x x' u w : d35 x x' (fun k => u k+w k) = d35 x x' u+d35 x x' w. Proof. unfold d35,facR. rewrite ?p33. rewrite ?p34. ring. Qed.
Lemma p36 x x' u w : d36 x x' (fun k => u k+w k) = d36 x x' u+d36 x x' w. Proof. unfold d36,facR. rewrite ?p17. ring. Qed.
Lemma p37 x x' u w : d37 x x' (fun k => u k+w k) = d37 x x' u+d37 x x' w. Proof. unfold d37,facR. rewrite ?p36. ring. Qed.
Lemma p38 x x' u w : d38 x x' (fun k => u k+w k) = d38 x x' u+d38 x x' w. Proof. unfold d38,facR. rewrite ?p10. rewrite ?p29. ring. Qed.
Lemma p39 x x' u w : d39 x x' (fun k => u k+w k) = d39 x x' u+d39 x x' w. Proof. unfold d39,facR. rewrite ?p37. rewrite ?p38. ring. Qed.
Lemma p40 x x' u w : d40 x x' (fun k => u k+w k) = d40 x x' u+d40 x x' w. Proof. unfold d40,facR. rewrite ?p21. ring. Qed.
Lemma p41 x x' u w : d41 x x' (fun k => u k+w k) = d41 x x' u+d41 x x' w. Proof. unfold d41,facR. rewrite ?p10. rewrite ?p31. ring. Qed.
Lemma p42 x x' u w : d42 x x' (fun k => u k+w k) = d42 x x' u+d42 x x' w. Proof. unfold d42,facR. rewrite ?p40. rewrite ?p41. ring. Qed.
Lemma p43 x x' u w : d43 x x' (fun k => u k+w k) = d43 x x' u+d43 x x' w. Proof. unfold d43,facR. rewrite ?p8. rewrite ?p9. ring. Qed.
Lemma p44 x x' u w : d44 x x' (fun k => u k+w k) = d44 x x' u+d44 x x' w. Proof. unfold d44,facR. rewrite ?p3. ring. Qed.
Lemma p45 x x' u w : d45 x x' (fun k => u k+w k) = d45 x x' u+d45 x x' w. Proof. unfold d45,facR. rewrite ?p35. ring. Qed.
Lemma p46 x x' u w : d46 x x' (fun k => u k+w k) = d46 x x' u+d46 x x' w. Proof. unfold d46,facR. rewrite ?p8. rewrite ?p9. ring. Qed.
Lemma p47 x x' u w : d47 x x' (fun k => u k+w k) = d47 x x' u+d47 x x' w. Proof. unfold d47,facR. rewrite ?p46. ring. Qed.
Lemma p48 x x' u w : d48 x x' (fun k => u k+w k) = d48 x x' u+d48 x x' w. Proof. unfold d48,facR. rewrite ?p45. rewrite ?p47. ring. Qed.
Lemma p49 x x' u w : d49 x x' (fun k => u k+w k) = d49 x x' u+d49 x x' w. Proof. unfold d49,facR. rewrite ?p48. ring. Qed.
Lemma p50 x x' u w : d50 x x' (fun k => u k+w k) = d50 x x' u+d50 x x' w. Proof. unfold d50,facR. rewrite ?p43. ring. Qed.
Lemma p51 x x' u w : d51 x x' (fun k => u k+w k) = d51 x x' u+d51 x x' w. Proof. unfold d51,facR. rewrite ?p50. ring. Qed.
Lemma p52 x x' u w : d52 x x' (fun k => u k+w k) = d52 x x' u+d52 x x' w. Proof. unfold d52,facR. rewrite ?p49. rewrite ?p51. ring. Qed.
Lemma p53 x x' u w : d53 x x' (fun k => u k+w k) = d53 x x' u+d53 x x' w. Proof. unfold d53,facR. rewrite ?p4. ring. Qed.
Lemma p54 x x' u w : d54 x x' (fun k => u k+w k) = d54 x x' u+d54 x x' w. Proof. unfold d54,facR. rewrite ?p44. rewrite ?p9. ring. Qed.
Lemma p55 x x' u w : d55 x x' (fun k => u k+w k) = d55 x x' u+d55 x x' w. Proof. unfold d55,facR. rewrite ?p9. rewrite ?p54. ring. Qed.
Lemma p56 x x' u w : d56 x x' (fun k => u k+w k) = d56 x x' u+d56 x x' w. Proof. unfold d56,facR. rewrite ?p55. ring. Qed.
Lemma p57 x x' u w : d57 x x' (fun k => u k+w k) = d57 x x' u+d57 x x' w. Proof. unfold d57,facR. rewrite ?p53. rewrite ?p56. ring. Qed.
Lemma p58 x x' u w : d58 x x' (fun k => u k+w k) = d58 x x' u+d58 x x' w. Proof. unfold d58,facR. rewrite ?p39. rewrite ?p57. ring. Qed.
Lemma p59 x x' u w : d59 x x' (fun k => u k+w k) = d59 x x' u+d59 x x' w. Proof. unfold d59,facR. rewrite ?p44. rewrite ?p8. ring. Qed.
Lemma p60 x x' u w : d60 x x' (fun k => u k+w k) = d60 x x' u+d60 x x' w. Proof. unfold d60,facR. rewrite ?p8. rewrite ?p59. ring. Qed.
Lemma p61 x x' u w : d61 x x' (fun k => u k+w k) = d61 x x' u+d61 x x' w. Proof. unfold d61,facR. rewrite ?p60. ring. Qed.
Lemma p62 x x' u w : d62 x x' (fun k => u k+w k) = d62 x x' u+d62 x x' w. Proof. unfold d62,facR. rewrite ?p53. rewrite ?p61. ring. Qed.
Lemma p63 x x' u w : d63 x x' (fun k => u k+w k) = d63 x x' u+d63 x x' w. Proof. unfold d63,facR. rewrite ?p42. rewrite ?p62. ring. Qed.
Lemma p64 x x' u w : d64 x x' (fun k => u k+w k) = d64 x x' u+d64 x x' w. Proof. unfold d64,facR. rewrite ?p4. rewrite ?p28. ring. Qed.
Lemma p65 x x' u w : d65 x x' (fun k => u k+w k) = d65 x x' u+d65 x x' w. Proof. unfold d65,facR. rewrite ?p64. ring. Qed.
Lemma p66 x x' u w : d66 x x' (fun k => u k+w k) = d66 x x' u+d66 x x' w. Proof. unfold d66,facR. rewrite ?p8. rewrite ?p29. ring. Qed.
Lemma p67 x x' u w : d67 x x' (fun k => u k+w k) = d67 x x' u+d67 x x' w. Proof. unfold d67,facR. rewrite ?p9. rewrite ?p31. ring. Qed.
Lemma p68 x x' u w : d68 x x' (fun k => u k+w k) = d68 x x' u+d68 x x' w. Proof. unfold d68,facR. rewrite ?p66. rewrite ?p67. ring. Qed.
Lemma p69 x x' u w : d69 x x' (fun k => u k+w k) = d69 x x' u+d69 x x' w. Proof. unfold d69,facR. rewrite ?p65. rewrite ?p68. ring. Qed.
Lemma p70 x x' u w : d70 x x' (fun k => u k+w k) = d70 x x' u+d70 x x' w. Proof. unfold d70,facR. rewrite ?p4. rewrite ?p10. ring. Qed.
Lemma p71 x x' u w : d71 x x' (fun k => u k+w k) = d71 x x' u+d71 x x' w. Proof. unfold d71,facR. rewrite ?p70. ring. Qed.
Lemma p72 x x' u w : d72 x x' (fun k => u k+w k) = d72 x x' u+d72 x x' w. Proof. unfold d72,facR. rewrite ?p27. ring. Qed.
Lemma p73 x x' u w : d73 x x' (fun k => u k+w k) = d73 x x' u+d73 x x' w. Proof. unfold d73,facR. rewrite ?p71. rewrite ?p72. ring. Qed.
Lemma p74 x x' u w : d74 x x' (fun k => u k+w k) = d74 x x' u+d74 x x' w. Proof. unfold d74,facR. rewrite ?p25. ring. Qed.
Lemma p75 x x' u w : d75 x x' (fun k => u k+w k) = d75 x x' u+d75 x x' w. Proof. unfold d75,facR. rewrite ?p73. rewrite ?p74. ring. Qed.
Lemma p76 x x' u w : d76 x x' (fun k => u k+w k) = d76 x x' u+d76 x x' w. Proof. unfold d76,facR. rewrite ?p75. ring. Qed.
Lemma p77 x x' u w : d77 x x' (fun k => u k+w k) = d77 x x' u+d77 x x' w. Proof. unfold d77,facR. rewrite ?p76. ring. Qed.
Lemma p78 x x' u w : d78 x x' (fun k => u k+w k) = d78 x x' u+d78 x x' w. Proof. unfold d78,facR. rewrite ?p26. ring. Qed.
Lemma p79 x x' u w : d79 x x' (fun k => u k+w k) = d79 x x' u+d79 x x' w. Proof. unfold d79,facR. rewrite ?p8. rewrite ?p10. ring. Qed.
Lemma p80 x x' u w : d80 x x' (fun k => u k+w k) = d80 x x' u+d80 x x' w. Proof. unfold d80,facR. rewrite ?p79. ring. Qed.
Lemma p81 x x' u w : d81 x x' (fun k => u k+w k) = d81 x x' u+d81 x x' w. Proof. unfold d81,facR. rewrite ?p25. ring. Qed.
Lemma p82 x x' u w : d82 x x' (fun k => u k+w k) = d82 x x' u+d82 x x' w. Proof. unfold d82,facR. rewrite ?p80. rewrite ?p81. ring. Qed.
Lemma p83 x x' u w : d83 x x' (fun k => u k+w k) = d83 x x' u+d83 x x' w. Proof. unfold d83,facR. rewrite ?p78. rewrite ?p82. ring. Qed.
Lemma p84 x x' u w : d84 x x' (fun k => u k+w k) = d84 x x' u+d84 x x' w. Proof. unfold d84,facR. rewrite ?p83. ring. Qed.
Lemma p85 x x' u w : d85 x x' (fun k => u k+w k) = d85 x x' u+d85 x x' w. Proof. unfold d85,facR. rewrite ?p24. ring. Qed.
Lemma p86 x x' u w : d86 x x' (fun k => u k+w k) = d86 x x' u+d86 x x' w. Proof. unfold d86,facR. rewrite ?p23. ring. Qed.
Lemma p87 x x' u w : d87 x x' (fun k => u k+w k) = d87 x x' u+d87 x x' w. Proof. unfold d87,facR. rewrite ?p85. rewrite ?p86. ring. Qed.
Lemma p88 x x' u w : d88 x x' (fun k => u k+w k) = d88 x x' u+d88 x x' w. Proof. unfold d88,facR. rewrite ?p9. rewrite ?p10. ring. Qed.
Lemma p89 x x' u w : d89 x x' (fun k => u k+w k) = d89 x x' u+d89 x x' w. Proof. unfold d89,facR. rewrite ?p88. ring. Qed.
Lemma p90 x x' u w : d90 x x' (fun k => u k+w k) = d90 x x' u+d90 x x' w. Proof. unfold d90,facR. rewrite ?p87. rewrite ?p89. ring. Qed.
Lemma p91 x x' u w : d91 x x' (fun k => u k+w k) = d91 x x' u+d91 x x' w. Proof. unfold d91,facR. rewrite ?p90. ring. Qed.
Lemma p92 x x' u w : d92 x x' (fun k => u k+w k) = d92 x x' u+d92 x x' w. Proof. unfold d92,facR. rewrite ?p63. rewrite ?p69. ring. Qed.
Lemma p93 x x' u w : d93 x x' (fun k => u k+w k) = d93 x x' u+d93 x x' w. Proof. unfold d93,facR. rewrite ?p58. rewrite ?p92. ring. Qed.
Lemma p94 x x' u w : d94 x x' (fun k => u k+w k) = d94 x x' u+d94 x x' w. Proof. unfold d94,facR. rewrite ?p93. ring. Qed.
Lemma p95 x x' u w : d95 x x' (fun k => u k+w k) = d95 x x' u+d95 x x' w. Proof. unfold d95,facR. rewrite ?p27. ring. Qed.
Lemma p96 x x' u w : d96 x x' (fun k => u k+w k) = d96 x x' u+d96 x x' w. Proof. unfold d96,facR. rewrite ?p25. ring. Qed.
Lemma p97 x x' u w : d97 x x' (fun k => u k+w k) = d97 x x' u+d97 x x' w. Proof. unfold d97,facR. rewrite ?p95. rewrite ?p96. ring. Qed.
Lemma p98 x x' u w : d98 x x' (fun k => u k+w k) = d98 x x' u+d98 x x' w. Proof. unfold d98,facR. rewrite ?p94. rewrite ?p97. ring. Qed.
Lemma p99 x x' u w : d99 x x' (fun k => u k+w k) = d99 x x' u+d99 x x' w. Proof. unfold d99,facR. rewrite ?p98. ring. Qed.
Lemma p100 x x' u w : d100 x x' (fun k => u k+w k) = d100 x x' u+d100 x x' w. Proof. unfold d100,facR. rewrite ?p92. ring. Qed.
Lemma p101 x x' u w : d101 x x' (fun k => u k+w k) = d101 x x' u+d101 x x' w. Proof. unfold d101,facR. rewrite ?p52. rewrite ?p100. ring. Qed.
Lemma p102 x x' u w : d102 x x' (fun k => u k+w k) = d102 x x' u+d102 x x' w. Proof. unfold d102,facR. rewrite ?p101. ring. Qed.
Lemma p103 x x' u w : d103 x x' (fun k => u k+w k) = d103 x x' u+d103 x x' w. Proof. unfold d103,facR. rewrite ?p25. ring. Qed.
Lemma p104 x x' u w : d104 x x' (fun k => u k+w k) = d104 x x' u+d104 x x' w. Proof. unfold d104,facR. rewrite ?p103. ring. Qed.
Lemma p105 x x' u w : d105 x x' (fun k => u k+w k) = d105 x x' u+d105 x x' w. Proof. unfold d105,facR. rewrite ?p26. ring. Qed.
Lemma p106 x x' u w : d106 x x' (fun k => u k+w k) = d106 x x' u+d106 x x' w. Proof. unfold d106,facR. rewrite ?p104. rewrite ?p105. ring. Qed.
Lemma p107 x x' u w : d107 x x' (fun k => u k+w k) = d107 x x' u+d107 x x' w. Proof. unfold d107,facR. rewrite ?p102. rewrite ?p106. ring. Qed.
Lemma p108 x x' u w : d108 x x' (fun k => u k+w k) = d108 x x' u+d108 x x' w. Proof. unfold d108,facR. rewrite ?p107. ring. Qed.
Lemma p109 x x' u w : d109 x x' (fun k => u k+w k) = d109 x x' u+d109 x x' w. Proof. unfold d109,facR. rewrite ?p58. rewrite ?p69. ring. Qed.
Lemma p110 x x' u w : d110 x x' (fun k => u k+w k) = d110 x x' u+d110 x x' w. Proof. unfold d110,facR. rewrite ?p109. ring. Qed.
Lemma p111 x x' u w : d111 x x' (fun k => u k+w k) = d111 x x' u+d111 x x' w. Proof. unfold d111,facR. rewrite ?p52. rewrite ?p110. ring. Qed.
Lemma p112 x x' u w : d112 x x' (fun k => u k+w k) = d112 x x' u+d112 x x' w. Proof. unfold d112,facR. rewrite ?p111. ring. Qed.
Lemma p113 x x' u w : d113 x x' (fun k => u k+w k) = d113 x x' u+d113 x x' w. Proof. unfold d113,facR. rewrite ?p23. ring. Qed.
Lemma p114 x x' u w : d114 x x' (fun k => u k+w k) = d114 x x' u+d114 x x' w. Proof. unfold d114,facR. rewrite ?p24. ring. Qed.
Lemma p115 x x' u w : d115 x x' (fun k => u k+w k) = d115 x x' u+d115 x x' w. Proof. unfold d115,facR. rewrite ?p114. ring. Qed.
Lemma p116 x x' u w : d116 x x' (fun k => u k+w k) = d116 x x' u+d116 x x' w. Proof. unfold d116,facR. rewrite ?p113. rewrite ?p115. ring. Qed.
Lemma p117 x x' u w : d117 x x' (fun k => u k+w k) = d117 x x' u+d117 x x' w. Proof. unfold d117,facR. rewrite ?p112. rewrite ?p116. ring. Qed.
Lemma p118 x x' u w : d118 x x' (fun k => u k+w k) = d118 x x' u+d118 x x' w. Proof. unfold d118,facR. rewrite ?p117. ring. Qed.
Lemma c0 x x' a u : d0 x x' (fun k => a*u k) = a*d0 x x' u. Proof. unfold d0,facR. ring. Qed.
Lemma c1 x x' a u : d1 x x' (fun k => a*u k) = a*d1 x x' u. Proof. unfold d1,facR. rewrite ?c0. ring. Qed.
Lemma c2 x x' a u : d2 x x' (fun k => a*u k) = a*d2 x x' u. Proof. unfold d2,facR. ring. Qed.
Lemma c3 x x' a u : d3 x x' (fun k => a*u k) = a*d3 x x' u. Proof. unfold d3,facR. rewrite ?c2. rewrite ?c1. ring. Qed.
Lemma c4 x x' a u : d4 x x' (fun k => a*u k) = a*d4 x x' u. Proof. unfold d4,facR. rewrite ?c3. ring. Qed.
Lemma c5 x x' a u : d5 x x' (fun k => a*u k) = a*d5 x x' u. Proof. unfold d5,facR. rewrite ?c1. ring. Qed.
Lemma c6 x x' a u : d6 x x' (fun k => a*u k) = a*d6 x x' u. Proof. unfold d6,facR. rewrite ?c2. ring. Qed.
Lemma c7 x x' a u : d7 x x' (fun k => a*u k) = a*d7 x x' u. Proof. unfold d7,facR. ring. Qed.
Lemma c8 x x' a u : d8 x x' (fun k => a*u k) = a*d8 x x' u. Proof. unfold d8,facR. rewrite ?c7. rewrite ?c5. ring. Qed.
Lemma c9 x x' a u : d9 x x' (fun k => a*u k) = a*d9 x x' u. Proof. unfold d9,facR. rewrite ?c7. rewrite ?c6. ring. Qed.
Lemma c10 x x' a u : d10 x x' (fun k => a*u k) = a*d10 x x' u. Proof. unfold d10,facR. rewrite ?c7. rewrite ?c4. ring. Qed.
Lemma c11 x x' a u : d11 x x' (fun k => a*u k) = a*d11 x x' u. Proof. unfold d11,facR. ring. Qed.
Lemma c12 x x' a u : d12 x x' (fun k => a*u k) = a*d12 x x' u. Proof. unfold d12,facR. ring. Qed.
Lemma c13 x x' a u : d13 x x' (fun k => a*u k) = a*d13 x x' u. Proof. unfold d13,facR. rewrite ?c11. rewrite ?c12. ring. Qed.
Lemma c14 x x' a u : d14 x x' (fun k => a*u k) = a*d14 x x' u. Proof. unfold d14,facR. ring. Qed.
Lemma c15 x x' a u : d15 x x' (fun k => a*u k) = a*d15 x x' u. Proof. unfold d15,facR. ring. Qed.
Lemma c16 x x' a u : d16 x x' (fun k => a*u k) = a*d16 x x' u. Proof. unfold d16,facR. rewrite ?c15. ring. Qed.
Lemma c17 x x' a u : d17 x x' (fun k => a*u k) = a*d17 x x' u. Proof. unfold d17,facR. rewrite ?c14. rewrite ?c16. ring. Qed.
Lemma c18 x x' a u : d18 x x' (fun k => a*u k) = a*d18 x x' u. Proof. unfold d18,facR. ring. Qed.
Lemma c19 x x' a u : d19 x x' (fun k => a*u k) = a*d19 x x' u. Proof. unfold d19,facR. rewrite ?c18. ring. Qed.
Lemma c20 x x' a u : d20 x x' (fun k => a*u k) = a*d20 x x' u. Proof. unfold d20,facR. ring. Qed.
Lemma c21 x x' a u : d21 x x' (fun k => a*u k) = a*d21 x x' u. Proof. unfold d21,facR. rewrite ?c19. rewrite ?c20. ring. Qed.
Lemma c22 x x' a u : d22 x x' (fun k => a*u k) = a*d22 x x' u. Proof. unfold d22,facR. rewrite ?c4. rewrite ?c13. ring. Qed.
Lemma c23 x x' a u : d23 x x' (fun k => a*u k) = a*d23 x x' u. Proof. unfold d23,facR. rewrite ?c22. ring. Qed.
Lemma c24 x x' a u : d24 x x' (fun k => a*u k) = a*d24 x x' u. Proof. unfold d24,facR. rewrite ?c8. rewrite ?c17. ring. Qed.
Lemma c25 x x' a u : d25 x x' (fun k => a*u k) = a*d25 x x' u. Proof. unfold d25,facR. rewrite ?c9. rewrite ?c21. ring. Qed.
Lemma c26 x x' a u : d26 x x' (fun k => a*u k) = a*d26 x x' u. Proof. unfold d26,facR. rewrite ?c23. ring. Qed.
Lemma c27 x x' a u : d27 x x' (fun k => a*u k) = a*d27 x x' u. Proof. unfold d27,facR. rewrite ?c24. ring. Qed.
Lemma c28 x x' a u : d28 x x' (fun k => a*u k) = a*d28 x x' u. Proof. unfold d28,facR. ring. Qed.
Lemma c29 x x' a u : d29 x x' (fun k => a*u k) = a*d29 x x' u. Proof. unfold d29,facR. ring. Qed.
Lemma c30 x x' a u : d30 x x' (fun k => a*u k) = a*d30 x x' u. Proof. unfold d30,facR. ring. Qed.
Lemma c31 x x' a u : d31 x x' (fun k => a*u k) = a*d31 x x' u. Proof. unfold d31,facR. rewrite ?c30. ring. Qed.
Lemma c32 x x' a u : d32 x x' (fun k => a*u k) = a*d32 x x' u. Proof. unfold d32,facR. rewrite ?c13. ring. Qed.
Lemma c33 x x' a u : d33 x x' (fun k => a*u k) = a*d33 x x' u. Proof. unfold d33,facR. rewrite ?c32. ring. Qed.
Lemma c34 x x' a u : d34 x x' (fun k => a*u k) = a*d34 x x' u. Proof. unfold d34,facR. rewrite ?c10. rewrite ?c28. ring. Qed.
Lemma c35 x x' a u : d35 x x' (fun k => a*u k) = a*d35 x x' u. Proof. unfold d35,facR. rewrite ?c33. rewrite ?c34. ring. Qed.
Lemma c36 x x' a u : d36 x x' (fun k => a*u k) = a*d36 x x' u. Proof. unfold d36,facR. rewrite ?c17. ring. Qed.
Lemma c37 x x' a u : d37 x x' (fun k => a*u k) = a*d37 x x' u. Proof. unfold d37,facR. rewrite ?c36. ring. Qed.
Lemma c38 x x' a u : d38 x x' (fun k => a*u k) = a*d38 x x' u. Proof. unfold d38,facR. rewrite ?c10. rewrite ?c29. ring. Qed.
Lemma c39 x x' a u : d39 x x' (fun k => a*u k) = a*d39 x x' u. Proof. unfold d39,facR. rewrite ?c37. rewrite ?c38. ring. Qed.
Lemma c40 x x' a u : d40 x x' (fun k => a*u k) = a*d40 x x' u. Proof. unfold d40,facR. rewrite ?c21. ring. Qed.
Lemma c41 x x' a u : d41 x x' (fun k => a*u k) = a*d41 x x' u. Proof. unfold d41,facR. rewrite ?c10. rewrite ?c31. ring. Qed.
Lemma c42 x x' a u : d42 x x' (fun k => a*u k) = a*d42 x x' u. Proof. unfold d42,facR. rewrite ?c40. rewrite ?c41. ring. Qed.
Lemma c43 x x' a u : d43 x x' (fun k => a*u k) = a*d43 x x' u. Proof. unfold d43,facR. rewrite ?c8. rewrite ?c9. ring. Qed.
Lemma c44 x x' a u : d44 x x' (fun k => a*u k) = a*d44 x x' u. Proof. unfold d44,facR. rewrite ?c3. ring. Qed.
Lemma c45 x x' a u : d45 x x' (fun k => a*u k) = a*d45 x x' u. Proof. unfold d45,facR. rewrite ?c35. ring. Qed.
Lemma c46 x x' a u : d46 x x' (fun k => a*u k) = a*d46 x x' u. Proof. unfold d46,facR. rewrite ?c8. rewrite ?c9. ring. Qed.
Lemma c47 x x' a u : d47 x x' (fun k => a*u k) = a*d47 x x' u. Proof. unfold d47,facR. rewrite ?c46. ring. Qed.
Lemma c48 x x' a u : d48 x x' (fun k => a*u k) = a*d48 x x' u. Proof. unfold d48,facR. rewrite ?c45. rewrite ?c47. ring. Qed.
Lemma c49 x x' a u : d49 x x' (fun k => a*u k) = a*d49 x x' u. Proof. unfold d49,facR. rewrite ?c48. ring. Qed.
Lemma c50 x x' a u : d50 x x' (fun k => a*u k) = a*d50 x x' u. Proof. unfold d50,facR. rewrite ?c43. ring. Qed.
Lemma c51 x x' a u : d51 x x' (fun k => a*u k) = a*d51 x x' u. Proof. unfold d51,facR. rewrite ?c50. ring. Qed.
Lemma c52 x x' a u : d52 x x' (fun k => a*u k) = a*d52 x x' u. Proof. unfold d52,facR. rewrite ?c49. rewrite ?c51. ring. Qed.
Lemma c53 x x' a u : d53 x x' (fun k => a*u k) = a*d53 x x' u. Proof. unfold d53,facR. rewrite ?c4. ring. Qed.
Lemma c54 x x' a u : d54 x x' (fun k => a*u k) = a*d54 x x' u. Proof. unfold d54,facR. rewrite ?c44. rewrite ?c9. ring. Qed.
Lemma c55 x x' a u : d55 x x' (fun k => a*u k) = a*d55 x x' u. Proof. unfold d55,facR. rewrite ?c9. rewrite ?c54. ring. Qed.
Lemma c56 x x' a u : d56 x x' (fun k => a*u k) = a*d56 x x' u. Proof. unfold d56,facR. rewrite ?c55. ring. Qed.
Lemma c57 x x' a u : d57 x x' (fun k => a*u k) = a*d57 x x' u. Proof. unfold d57,facR. rewrite ?c53. rewrite ?c56. ring. Qed.
Lemma c58 x x' a u : d58 x x' (fun k => a*u k) = a*d58 x x' u. Proof. unfold d58,facR. rewrite ?c39. rewrite ?c57. ring. Qed.
Lemma c59 x x' a u : d59 x x' (fun k => a*u k) = a*d59 x x' u. Proof. unfold d59,facR. rewrite ?c44. rewrite ?c8. ring. Qed.
Lemma c60 x x' a u : d60 x x' (fun k => a*u k) = a*d60 x x' u. Proof. unfold d60,facR. rewrite ?c8. rewrite ?c59. ring. Qed.
Lemma c61 x x' a u : d61 x x' (fun k => a*u k) = a*d61 x x' u. Proof. unfold d61,facR. rewrite ?c60. ring. Qed.
Lemma c62 x x' a u : d62 x x' (fun k => a*u k) = a*d62 x x' u. Proof. unfold d62,facR. rewrite ?c53. rewrite ?c61. ring. Qed.
Lemma c63 x x' a u : d63 x x' (fun k => a*u k) = a*d63 x x' u. Proof. unfold d63,facR. rewrite ?c42. rewrite ?c62. ring. Qed.
Lemma c64 x x' a u : d64 x x' (fun k => a*u k) = a*d64 x x' u. Proof. unfold d64,facR. rewrite ?c4. rewrite ?c28. ring. Qed.
Lemma c65 x x' a u : d65 x x' (fun k => a*u k) = a*d65 x x' u. Proof. unfold d65,facR. rewrite ?c64. ring. Qed.
Lemma c66 x x' a u : d66 x x' (fun k => a*u k) = a*d66 x x' u. Proof. unfold d66,facR. rewrite ?c8. rewrite ?c29. ring. Qed.
Lemma c67 x x' a u : d67 x x' (fun k => a*u k) = a*d67 x x' u. Proof. unfold d67,facR. rewrite ?c9. rewrite ?c31. ring. Qed.
Lemma c68 x x' a u : d68 x x' (fun k => a*u k) = a*d68 x x' u. Proof. unfold d68,facR. rewrite ?c66. rewrite ?c67. ring. Qed.
Lemma c69 x x' a u : d69 x x' (fun k => a*u k) = a*d69 x x' u. Proof. unfold d69,facR. rewrite ?c65. rewrite ?c68. ring. Qed.
Lemma c70 x x' a u : d70 x x' (fun k => a*u k) = a*d70 x x' u. Proof. unfold d70,facR. rewrite ?c4. rewrite ?c10. ring. Qed.
Lemma c71 x x' a u : d71 x x' (fun k => a*u k) = a*d71 x x' u. Proof. unfold d71,facR. rewrite ?c70. ring. Qed.
Lemma c72 x x' a u : d72 x x' (fun k => a*u k) = a*d72 x x' u. Proof. unfold d72,facR. rewrite ?c27. ring. Qed.
Lemma c73 x x' a u : d73 x x' (fun k => a*u k) = a*d73 x x' u. Proof. unfold d73,facR. rewrite ?c71. rewrite ?c72. ring. Qed.
Lemma c74 x x' a u : d74 x x' (fun k => a*u k) = a*d74 x x' u. Proof. unfold d74,facR. rewrite ?c25. ring. Qed.
Lemma c75 x x' a u : d75 x x' (fun k => a*u k) = a*d75 x x' u. Proof. unfold d75,facR. rewrite ?c73. rewrite ?c74. ring. Qed.
Lemma c76 x x' a u : d76 x x' (fun k => a*u k) = a*d76 x x' u. Proof. unfold d76,facR. rewrite ?c75. ring. Qed.
Lemma c77 x x' a u : d77 x x' (fun k => a*u k) = a*d77 x x' u. Proof. unfold d77,facR. rewrite ?c76. ring. Qed.
Lemma c78 x x' a u : d78 x x' (fun k => a*u k) = a*d78 x x' u. Proof. unfold d78,facR. rewrite ?c26. ring. Qed.
Lemma c79 x x' a u : d79 x x' (fun k => a*u k) = a*d79 x x' u. Proof. unfold d79,facR. rewrite ?c8. rewrite ?c10. ring. Qed.
Lemma c80 x x' a u : d80 x x' (fun k => a*u k) = a*d80 x x' u. Proof. unfold d80,facR. rewrite ?c79. ring. Qed.
Lemma c81 x x' a u : d81 x x' (fun k => a*u k) = a*d81 x x' u. Proof. unfold d81,facR. rewrite ?c25. ring. Qed.
Lemma c82 x x' a u : d82 x x' (fun k => a*u k) = a*d82 x x' u. Proof. unfold d82,facR. rewrite ?c80. rewrite ?c81. ring. Qed.
Lemma c83 x x' a u : d83 x x' (fun k => a*u k) = a*d83 x x' u. Proof. unfold d83,facR. rewrite ?c78. rewrite ?c82. ring. Qed.
Lemma c84 x x' a u : d84 x x' (fun k => a*u k) = a*d84 x x' u. Proof. unfold d84,facR. rewrite ?c83. ring. Qed.
Lemma c85 x x' a u : d85 x x' (fun k => a*u k) = a*d85 x x' u. Proof. unfold d85,facR. rewrite ?c24. ring. Qed.
Lemma c86 x x' a u : d86 x x' (fun k => a*u k) = a*d86 x x' u. Proof. unfold d86,facR. rewrite ?c23. ring. Qed.
Lemma c87 x x' a u : d87 x x' (fun k => a*u k) = a*d87 x x' u. Proof. unfold d87,facR. rewrite ?c85. rewrite ?c86. ring. Qed.
Lemma c88 x x' a u : d88 x x' (fun k => a*u k) = a*d88 x x' u. Proof. unfold d88,facR. rewrite ?c9. rewrite ?c10. ring. Qed.
Lemma c89 x x' a u : d89 x x' (fun k => a*u k) = a*d89 x x' u. Proof. unfold d89,facR. rewrite ?c88. ring. Qed.
Lemma c90 x x' a u : d90 x x' (fun k => a*u k) = a*d90 x x' u. Proof. unfold d90,facR. rewrite ?c87. rewrite ?c89. ring. Qed.
Lemma c91 x x' a u : d91 x x' (fun k => a*u k) = a*d91 x x' u. Proof. unfold d91,facR. rewrite ?c90. ring. Qed.
Lemma c92 x x' a u : d92 x x' (fun k => a*u k) = a*d92 x x' u. Proof. unfold d92,facR. rewrite ?c63. rewrite ?c69. ring. Qed.
Lemma c93 x x' a u : d93 x x' (fun k => a*u k) = a*d93 x x' u. Proof. unfold d93,facR. rewrite ?c58. rewrite ?c92. ring. Qed.
Lemma c94 x x' a u : d94 x x' (fun k => a*u k) = a*d94 x x' u. Proof. unfold d94,facR. rewrite ?c93. ring. Qed.
Lemma c95 x x' a u : d95 x x' (fun k => a*u k) = a*d95 x x' u. Proof. unfold d95,facR. rewrite ?c27. ring. Qed.
Lemma c96 x x' a u : d96 x x' (fun k => a*u k) = a*d96 x x' u. Proof. unfold d96,facR. rewrite ?c25. ring. Qed.
Lemma c97 x x' a u : d97 x x' (fun k => a*u k) = a*d97 x x' u. Proof. unfold d97,facR. rewrite ?c95. rewrite ?c96. ring. Qed.
Lemma c98 x x' a u : d98 x x' (fun k => a*u k) = a*d98 x x' u. Proof. unfold d98,facR. rewrite ?c94. rewrite ?c97. ring. Qed.
Lemma c99 x x' a u : d99 x x' (fun k => a*u k) = a*d99 x x' u. Proof. unfold d99,facR. rewrite ?c98. ring. Qed.
Lemma c100 x x' a u : d100 x x' (fun k => a*u k) = a*d100 x x' u. Proof. unfold d100,facR. rewrite ?c92. ring. Qed.
Lemma c101 x x' a u : d101 x x' (fun k => a*u k) = a*d101 x x' u. Proof. unfold d101,facR. rewrite ?c52. rewrite ?c100. ring. Qed.
Lemma c102 x x' a u : d102 x x' (fun k => a*u k) = a*d102 x x' u. Proof. unfold d102,facR. rewrite ?c101. ring. Qed.
Lemma c103 x x' a u : d103 x x' (fun k => a*u k) = a*d103 x x' u. Proof. unfold d103,facR. rewrite ?c25. ring. Qed.
Lemma c104 x x' a u : d104 x x' (fun k => a*u k) = a*d104 x x' u. Proof. unfold d104,facR. rewrite ?c103. ring. Qed.
Lemma c105 x x' a u : d105 x x' (fun k => a*u k) = a*d105 x x' u. Proof. unfold d105,facR. rewrite ?c26. ring. Qed.
Lemma c106 x x' a u : d106 x x' (fun k => a*u k) = a*d106 x x' u. Proof. unfold d106,facR. rewrite ?c104. rewrite ?c105. ring. Qed.
Lemma c107 x x' a u : d107 x x' (fun k => a*u k) = a*d107 x x' u. Proof. unfold d107,facR. rewrite ?c102. rewrite ?c106. ring. Qed.
Lemma c108 x x' a u : d108 x x' (fun k => a*u k) = a*d108 x x' u. Proof. unfold d108,facR. rewrite ?c107. ring. Qed.
Lemma c109 x x' a u : d109 x x' (fun k => a*u k) = a*d109 x x' u. Proof. unfold d109,facR. rewrite ?c58. rewrite ?c69. ring. Qed.
Lemma c110 x x' a u : d110 x x' (fun k => a*u k) = a*d110 x x' u. Proof. unfold d110,facR. rewrite ?c109. ring. Qed.
Lemma c111 x x' a u : d111 x x' (fun k => a*u k) = a*d111 x x' u. Proof. unfold d111,facR. rewrite ?c52. rewrite ?c110. ring. Qed.
Lemma c112 x x' a u : d112 x x' (fun k => a*u k) = a*d112 x x' u. Proof. unfold d112,facR. rewrite ?c111. ring. Qed.
Lemma c113 x x' a u : d113 x x' (fun k => a*u k) = a*d113 x x' u. Proof. unfold d113,facR. rewrite ?c23. ring. Qed.
Lemma c114 x x' a u : d114 x x' (fun k => a*u k) = a*d114 x x' u. Proof. unfold d114,facR. rewrite ?c24. ring. Qed.
Lemma c115 x x' a u : d115 x x' (fun k => a*u k) = a*d115 x x' u. Proof. unfold d115,facR. rewrite ?c114. ring. Qed.
Lemma c116 x x' a u : d116 x x' (fun k => a*u k) = a*d116 x x' u. Proof. unfold d116,facR. rewrite ?c113. rewrite ?c115. ring. Qed.
Lemma c117 x x' a u : d117 x x' (fun k => a*u k) = a*d117 x x' u. Proof. unfold d117,facR. rewrite ?c112. rewrite ?c116. ring. Qed.
Lemma c118 x x' a u : d118 x x' (fun k => a*u k) = a*d118 x x' u. Proof. unfold d118,facR. rewrite ?c117. ring. Qed.
Lemma t0 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d0 x x' u = d0 x x' w. Proof. intro H. unfold d0. rewrite ?H by lia. reflexivity. Qed.
Lemma t1 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d1 x x' u = d1 x x' w. Proof. intro H. unfold d1. rewrite ?H by lia. rewrite ?(t0 x x' u w H). reflexivity. Qed.
Lemma t2 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d2 x x' u = d2 x x' w. Proof. intro H. unfold d2. rewrite ?H by lia. reflexivity. Qed.
Lemma t3 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d3 x x' u = d3 x x' w. Proof. intro H. unfold d3. rewrite ?H by lia. rewrite ?(t2 x x' u w H). rewrite ?(t1 x x' u w H). reflexivity. Qed.
Lemma t4 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d4 x x' u = d4 x x' w. Proof. intro H. unfold d4. rewrite ?H by lia. rewrite ?(t3 x x' u w H). reflexivity. Qed.
Lemma t5 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d5 x x' u = d5 x x' w. Proof. intro H. unfold d5. rewrite ?H by lia. rewrite ?(t1 x x' u w H). reflexivity. Qed.
Lemma t6 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d6 x x' u = d6 x x' w. Proof. intro H. unfold d6. rewrite ?H by lia. rewrite ?(t2 x x' u w H). reflexivity. Qed.
Lemma t7 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d7 x x' u = d7 x x' w. Proof. intro H. unfold d7. rewrite ?H by lia. reflexivity. Qed.
Lemma t8 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d8 x x' u = d8 x x' w. Proof. intro H. unfold d8. rewrite ?H by lia. rewrite ?(t7 x x' u w H). rewrite ?(t5 x x' u w H). reflexivity. Qed.
Lemma t9 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d9 x x' u = d9 x x' w. Proof. intro H. unfold d9. rewrite ?H by lia. rewrite ?(t7 x x' u w H). rewrite ?(t6 x x' u w H). reflexivity. Qed.
Lemma t10 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d10 x x' u = d10 x x' w. Proof. intro H. unfold d10. rewrite ?H by lia. rewrite ?(t7 x x' u w H). rewrite ?(t4 x x' u w H). reflexivity. Qed.
Lemma t11 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d11 x x' u = d11 x x' w. Proof. intro H. unfold d11. rewrite ?H by lia. reflexivity. Qed.
Lemma t12 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d12 x x' u = d12 x x' w. Proof. intro H. unfold d12. rewrite ?H by lia. reflexivity. Qed.
Lemma t13 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d13 x x' u = d13 x x' w. Proof. intro H. unfold d13. rewrite ?H by lia. rewrite ?(t11 x x' u w H). rewrite ?(t12 x x' u w H). reflexivity. Qed.
Lemma t14 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d14 x x' u = d14 x x' w. Proof. intro H. unfold d14. rewrite ?H by lia. reflexivity. Qed.
Lemma t15 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d15 x x' u = d15 x x' w. Proof. intro H. unfold d15. rewrite ?H by lia. reflexivity. Qed.
Lemma t16 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d16 x x' u = d16 x x' w. Proof. intro H. unfold d16. rewrite ?H by lia. rewrite ?(t15 x x' u w H). reflexivity. Qed.
Lemma t17 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d17 x x' u = d17 x x' w. Proof. intro H. unfold d17. rewrite ?H by lia. rewrite ?(t14 x x' u w H). rewrite ?(t16 x x' u w H). reflexivity. Qed.
Lemma t18 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d18 x x' u = d18 x x' w. Proof. intro H. unfold d18. rewrite ?H by lia. reflexivity. Qed.
Lemma t19 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d19 x x' u = d19 x x' w. Proof. intro H. unfold d19. rewrite ?H by lia. rewrite ?(t18 x x' u w H). reflexivity. Qed.
Lemma t20 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d20 x x' u = d20 x x' w. Proof. intro H. unfold d20. rewrite ?H by lia. reflexivity. Qed.
Lemma t21 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d21 x x' u = d21 x x' w. Proof. intro H. unfold d21. rewrite ?H by lia. rewrite ?(t19 x x' u w H). rewrite ?(t20 x x' u w H). reflexivity. Qed.
Lemma t22 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d22 x x' u = d22 x x' w. Proof. intro H. unfold d22. rewrite ?H by lia. rewrite ?(t4 x x' u w H). rewrite ?(t13 x x' u w H). reflexivity. Qed.
Lemma t23 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d23 x x' u = d23 x x' w. Proof. intro H. unfold d23. rewrite ?H by lia. rewrite ?(t22 x x' u w H). reflexivity. Qed.
Lemma t24 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d24 x x' u = d24 x x' w. Proof. intro H. unfold d24. rewrite ?H by lia. rewrite ?(t8 x x' u w H). rewrite ?(t17 x x' u w H). reflexivity. Qed.
Lemma t25 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d25 x x' u = d25 x x' w. Proof. intro H. unfold d25. rewrite ?H by lia. rewrite ?(t9 x x' u w H). rewrite ?(t21 x x' u w H). reflexivity. Qed.
Lemma t26 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d26 x x' u = d26 x x' w. Proof. intro H. unfold d26. rewrite ?H by lia. rewrite ?(t23 x x' u w H). reflexivity. Qed.
Lemma t27 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d27 x x' u = d27 x x' w. Proof. intro H. unfold d27. rewrite ?H by lia. rewrite ?(t24 x x' u w H). reflexivity. Qed.
Lemma t28 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d28 x x' u = d28 x x' w. Proof. intro H. unfold d28. rewrite ?H by lia. reflexivity. Qed.
Lemma t29 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d29 x x' u = d29 x x' w. Proof. intro H. unfold d29. rewrite ?H by lia. reflexivity. Qed.
Lemma t30 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d30 x x' u = d30 x x' w. Proof. intro H. unfold d30. rewrite ?H by lia. reflexivity. Qed.
Lemma t31 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d31 x x' u = d31 x x' w. Proof. intro H. unfold d31. rewrite ?H by lia. rewrite ?(t30 x x' u w H). reflexivity. Qed.
Lemma t32 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d32 x x' u = d32 x x' w. Proof. intro H. unfold d32. rewrite ?H by lia. rewrite ?(t13 x x' u w H). reflexivity. Qed.
Lemma t33 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d33 x x' u = d33 x x' w. Proof. intro H. unfold d33. rewrite ?H by lia. rewrite ?(t32 x x' u w H). reflexivity. Qed.
Lemma t34 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d34 x x' u = d34 x x' w. Proof. intro H. unfold d34. rewrite ?H by lia. rewrite ?(t10 x x' u w H). rewrite ?(t28 x x' u w H). reflexivity. Qed.
Lemma t35 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d35 x x' u = d35 x x' w. Proof. intro H. unfold d35. rewrite ?H by lia. rewrite ?(t33 x x' u w H). rewrite ?(t34 x x' u w H). reflexivity. Qed.
Lemma t36 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d36 x x' u = d36 x x' w. Proof. intro H. unfold d36. rewrite ?H by lia. rewrite ?(t17 x x' u w H). reflexivity. Qed.
Lemma t37 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d37 x x' u = d37 x x' w. Proof. intro H. unfold d37. rewrite ?H by lia. rewrite ?(t36 x x' u w H). reflexivity. Qed.
Lemma t38 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d38 x x' u = d38 x x' w. Proof. intro H. unfold d38. rewrite ?H by lia. rewrite ?(t10 x x' u w H). rewrite ?(t29 x x' u w H). reflexivity. Qed.
Lemma t39 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d39 x x' u = d39 x x' w. Proof. intro H. unfold d39. rewrite ?H by lia. rewrite ?(t37 x x' u w H). rewrite ?(t38 x x' u w H). reflexivity. Qed.
Lemma t40 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d40 x x' u = d40 x x' w. Proof. intro H. unfold d40. rewrite ?H by lia. rewrite ?(t21 x x' u w H). reflexivity. Qed.
Lemma t41 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d41 x x' u = d41 x x' w. Proof. intro H. unfold d41. rewrite ?H by lia. rewrite ?(t10 x x' u w H). rewrite ?(t31 x x' u w H). reflexivity. Qed.
Lemma t42 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d42 x x' u = d42 x x' w. Proof. intro H. unfold d42. rewrite ?H by lia. rewrite ?(t40 x x' u w H). rewrite ?(t41 x x' u w H). reflexivity. Qed.
Lemma t43 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d43 x x' u = d43 x x' w. Proof. intro H. unfold d43. rewrite ?H by lia. rewrite ?(t8 x x' u w H). rewrite ?(t9 x x' u w H). reflexivity. Qed.
Lemma t44 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d44 x x' u = d44 x x' w. Proof. intro H. unfold d44. rewrite ?H by lia. rewrite ?(t3 x x' u w H). reflexivity. Qed.
Lemma t45 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d45 x x' u = d45 x x' w. Proof. intro H. unfold d45. rewrite ?H by lia. rewrite ?(t35 x x' u w H). reflexivity. Qed.
Lemma t46 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d46 x x' u = d46 x x' w. Proof. intro H. unfold d46. rewrite ?H by lia. rewrite ?(t8 x x' u w H). rewrite ?(t9 x x' u w H). reflexivity. Qed.
Lemma t47 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d47 x x' u = d47 x x' w. Proof. intro H. unfold d47. rewrite ?H by lia. rewrite ?(t46 x x' u w H). reflexivity. Qed.
Lemma t48 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d48 x x' u = d48 x x' w. Proof. intro H. unfold d48. rewrite ?H by lia. rewrite ?(t45 x x' u w H). rewrite ?(t47 x x' u w H). reflexivity. Qed.
Lemma t49 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d49 x x' u = d49 x x' w. Proof. intro H. unfold d49. rewrite ?H by lia. rewrite ?(t48 x x' u w H). reflexivity. Qed.
Lemma t50 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d50 x x' u = d50 x x' w. Proof. intro H. unfold d50. rewrite ?H by lia. rewrite ?(t43 x x' u w H). reflexivity. Qed.
Lemma t51 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d51 x x' u = d51 x x' w. Proof. intro H. unfold d51. rewrite ?H by lia. rewrite ?(t50 x x' u w H). reflexivity. Qed.
Lemma t52 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d52 x x' u = d52 x x' w. Proof. intro H. unfold d52. rewrite ?H by lia. rewrite ?(t49 x x' u w H). rewrite ?(t51 x x' u w H). reflexivity. Qed.
Lemma t53 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d53 x x' u = d53 x x' w. Proof. intro H. unfold d53. rewrite ?H by lia. rewrite ?(t4 x x' u w H). reflexivity. Qed.
Lemma t54 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d54 x x' u = d54 x x' w. Proof. intro H. unfold d54. rewrite ?H by lia. rewrite ?(t44 x x' u w H). rewrite ?(t9 x x' u w H). reflexivity. Qed.
Lemma t55 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d55 x x' u = d55 x x' w. Proof. intro H. unfold d55. rewrite ?H by lia. rewrite ?(t9 x x' u w H). rewrite ?(t54 x x' u w H). reflexivity. Qed.
Lemma t56 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d56 x x' u = d56 x x' w. Proof. intro H. unfold d56. rewrite ?H by lia. rewrite ?(t55 x x' u w H). reflexivity. Qed.
Lemma t57 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d57 x x' u = d57 x x' w. Proof. intro H. unfold d57. rewrite ?H by lia. rewrite ?(t53 x x' u w H). rewrite ?(t56 x x' u w H). reflexivity. Qed.
Lemma t58 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d58 x x' u = d58 x x' w. Proof. intro H. unfold d58. rewrite ?H by lia. rewrite ?(t39 x x' u w H). rewrite ?(t57 x x' u w H). reflexivity. Qed.
Lemma t59 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d59 x x' u = d59 x x' w. Proof. intro H. unfold d59. rewrite ?H by lia. rewrite ?(t44 x x' u w H). rewrite ?(t8 x x' u w H). reflexivity. Qed.
Lemma t60 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d60 x x' u = d60 x x' w. Proof. intro H. unfold d60. rewrite ?H by lia. rewrite ?(t8 x x' u w H). rewrite ?(t59 x x' u w H). reflexivity. Qed.
Lemma t61 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d61 x x' u = d61 x x' w. Proof. intro H. unfold d61. rewrite ?H by lia. rewrite ?(t60 x x' u w H). reflexivity. Qed.
Lemma t62 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d62 x x' u = d62 x x' w. Proof. intro H. unfold d62. rewrite ?H by lia. rewrite ?(t53 x x' u w H). rewrite ?(t61 x x' u w H). reflexivity. Qed.
Lemma t63 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d63 x x' u = d63 x x' w. Proof. intro H. unfold d63. rewrite ?H by lia. rewrite ?(t42 x x' u w H). rewrite ?(t62 x x' u w H). reflexivity. Qed.
Lemma t64 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d64 x x' u = d64 x x' w. Proof. intro H. unfold d64. rewrite ?H by lia. rewrite ?(t4 x x' u w H). rewrite ?(t28 x x' u w H). reflexivity. Qed.
Lemma t65 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d65 x x' u = d65 x x' w. Proof. intro H. unfold d65. rewrite ?H by lia. rewrite ?(t64 x x' u w H). reflexivity. Qed.
Lemma t66 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d66 x x' u = d66 x x' w. Proof. intro H. unfold d66. rewrite ?H by lia. rewrite ?(t8 x x' u w H). rewrite ?(t29 x x' u w H). reflexivity. Qed.
Lemma t67 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d67 x x' u = d67 x x' w. Proof. intro H. unfold d67. rewrite ?H by lia. rewrite ?(t9 x x' u w H). rewrite ?(t31 x x' u w H). reflexivity. Qed.
Lemma t68 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d68 x x' u = d68 x x' w. Proof. intro H. unfold d68. rewrite ?H by lia. rewrite ?(t66 x x' u w H). rewrite ?(t67 x x' u w H). reflexivity. Qed.
Lemma t69 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d69 x x' u = d69 x x' w. Proof. intro H. unfold d69. rewrite ?H by lia. rewrite ?(t65 x x' u w H). rewrite ?(t68 x x' u w H). reflexivity. Qed.
Lemma t70 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d70 x x' u = d70 x x' w. Proof. intro H. unfold d70. rewrite ?H by lia. rewrite ?(t4 x x' u w H). rewrite ?(t10 x x' u w H). reflexivity. Qed.
Lemma t71 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d71 x x' u = d71 x x' w. Proof. intro H. unfold d71. rewrite ?H by lia. rewrite ?(t70 x x' u w H). reflexivity. Qed.
Lemma t72 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d72 x x' u = d72 x x' w. Proof. intro H. unfold d72. rewrite ?H by lia. rewrite ?(t27 x x' u w H). reflexivity. Qed.
Lemma t73 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d73 x x' u = d73 x x' w. Proof. intro H. unfold d73. rewrite ?H by lia. rewrite ?(t71 x x' u w H). rewrite ?(t72 x x' u w H). reflexivity. Qed.
Lemma t74 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d74 x x' u = d74 x x' w. Proof. intro H. unfold d74. rewrite ?H by lia. rewrite ?(t25 x x' u w H). reflexivity. Qed.
Lemma t75 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d75 x x' u = d75 x x' w. Proof. intro H. unfold d75. rewrite ?H by lia. rewrite ?(t73 x x' u w H). rewrite ?(t74 x x' u w H). reflexivity. Qed.
Lemma t76 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d76 x x' u = d76 x x' w. Proof. intro H. unfold d76. rewrite ?H by lia. rewrite ?(t75 x x' u w H). reflexivity. Qed.
Lemma t77 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d77 x x' u = d77 x x' w. Proof. intro H. unfold d77. rewrite ?H by lia. rewrite ?(t76 x x' u w H). reflexivity. Qed.
Lemma t78 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d78 x x' u = d78 x x' w. Proof. intro H. unfold d78. rewrite ?H by lia. rewrite ?(t26 x x' u w H). reflexivity. Qed.
Lemma t79 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d79 x x' u = d79 x x' w. Proof. intro H. unfold d79. rewrite ?H by lia. rewrite ?(t8 x x' u w H). rewrite ?(t10 x x' u w H). reflexivity. Qed.
Lemma t80 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d80 x x' u = d80 x x' w. Proof. intro H. unfold d80. rewrite ?H by lia. rewrite ?(t79 x x' u w H). reflexivity. Qed.
Lemma t81 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d81 x x' u = d81 x x' w. Proof. intro H. unfold d81. rewrite ?H by lia. rewrite ?(t25 x x' u w H). reflexivity. Qed.
Lemma t82 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d82 x x' u = d82 x x' w. Proof. intro H. unfold d82. rewrite ?H by lia. rewrite ?(t80 x x' u w H). rewrite ?(t81 x x' u w H). reflexivity. Qed.
Lemma t83 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d83 x x' u = d83 x x' w. Proof. intro H. unfold d83. rewrite ?H by lia. rewrite ?(t78 x x' u w H). rewrite ?(t82 x x' u w H). reflexivity. Qed.
Lemma t84 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d84 x x' u = d84 x x' w. Proof. intro H. unfold d84. rewrite ?H by lia. rewrite ?(t83 x x' u w H). reflexivity. Qed.
Lemma t85 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d85 x x' u = d85 x x' w. Proof. intro H. unfold d85. rewrite ?H by lia. rewrite ?(t24 x x' u w H). reflexivity. Qed.
Lemma t86 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d86 x x' u = d86 x x' w. Proof. intro H. unfold d86. rewrite ?H by lia. rewrite ?(t23 x x' u w H). reflexivity. Qed.
Lemma t87 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d87 x x' u = d87 x x' w. Proof. intro H. unfold d87. rewrite ?H by lia. rewrite ?(t85 x x' u w H). rewrite ?(t86 x x' u w H). reflexivity. Qed.
Lemma t88 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d88 x x' u = d88 x x' w. Proof. intro H. unfold d88. rewrite ?H by lia. rewrite ?(t9 x x' u w H). rewrite ?(t10 x x' u w H). reflexivity. Qed.
Lemma t89 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d89 x x' u = d89 x x' w. Proof. intro H. unfold d89. rewrite ?H by lia. rewrite ?(t88 x x' u w H). reflexivity. Qed.
Lemma t90 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d90 x x' u = d90 x x' w. Proof. intro H. unfold d90. rewrite ?H by lia. rewrite ?(t87 x x' u w H). rewrite ?(t89 x x' u w H). reflexivity. Qed.
Lemma t91 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d91 x x' u = d91 x x' w. Proof. intro H. unfold d91. rewrite ?H by lia. rewrite ?(t90 x x' u w H). reflexivity. Qed.
Lemma t92 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d92 x x' u = d92 x x' w. Proof. intro H. unfold d92. rewrite ?H by lia. rewrite ?(t63 x x' u w H). rewrite ?(t69 x x' u w H). reflexivity. Qed.
Lemma t93 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d93 x x' u = d93 x x' w. Proof. intro H. unfold d93. rewrite ?H by lia. rewrite ?(t58 x x' u w H). rewrite ?(t92 x x' u w H). reflexivity. Qed.
Lemma t94 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d94 x x' u = d94 x x' w. Proof. intro H. unfold d94. rewrite ?H by lia. rewrite ?(t93 x x' u w H). reflexivity. Qed.
Lemma t95 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d95 x x' u = d95 x x' w. Proof. intro H. unfold d95. rewrite ?H by lia. rewrite ?(t27 x x' u w H). reflexivity. Qed.
Lemma t96 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d96 x x' u = d96 x x' w. Proof. intro H. unfold d96. rewrite ?H by lia. rewrite ?(t25 x x' u w H). reflexivity. Qed.
Lemma t97 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d97 x x' u = d97 x x' w. Proof. intro H. unfold d97. rewrite ?H by lia. rewrite ?(t95 x x' u w H). rewrite ?(t96 x x' u w H). reflexivity. Qed.
Lemma t98 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d98 x x' u = d98 x x' w. Proof. intro H. unfold d98. rewrite ?H by lia. rewrite ?(t94 x x' u w H). rewrite ?(t97 x x' u w H). reflexivity. Qed.
Lemma t99 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d99 x x' u = d99 x x' w. Proof. intro H. unfold d99. rewrite ?H by lia. rewrite ?(t98 x x' u w H). reflexivity. Qed.
Lemma t100 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d100 x x' u = d100 x x' w. Proof. intro H. unfold d100. rewrite ?H by lia. rewrite ?(t92 x x' u w H). reflexivity. Qed.
Lemma t101 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d101 x x' u = d101 x x' w. Proof. intro H. unfold d101. rewrite ?H by lia. rewrite ?(t52 x x' u w H). rewrite ?(t100 x x' u w H). reflexivity. Qed.
Lemma t102 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d102 x x' u = d102 x x' w. Proof. intro H. unfold d102. rewrite ?H by lia. rewrite ?(t101 x x' u w H). reflexivity. Qed.
Lemma t103 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d103 x x' u = d103 x x' w. Proof. intro H. unfold d103. rewrite ?H by lia. rewrite ?(t25 x x' u w H). reflexivity. Qed.
Lemma t104 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d104 x x' u = d104 x x' w. Proof. intro H. unfold d104. rewrite ?H by lia. rewrite ?(t103 x x' u w H). reflexivity. Qed.
Lemma t105 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d105 x x' u = d105 x x' w. Proof. intro H. unfold d105. rewrite ?H by lia. rewrite ?(t26 x x' u w H). reflexivity. Qed.
Lemma t106 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d106 x x' u = d106 x x' w. Proof. intro H. unfold d106. rewrite ?H by lia. rewrite ?(t104 x x' u w H). rewrite ?(t105 x x' u w H). reflexivity. Qed.
Lemma t107 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d107 x x' u = d107 x x' w. Proof. intro H. unfold d107. rewrite ?H by lia. rewrite ?(t102 x x' u w H). rewrite ?(t106 x x' u w H). reflexivity. Qed.
Lemma t108 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d108 x x' u = d108 x x' w. Proof. intro H. unfold d108. rewrite ?H by lia. rewrite ?(t107 x x' u w H). reflexivity. Qed.
Lemma t109 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d109 x x' u = d109 x x' w. Proof. intro H. unfold d109. rewrite ?H by lia. rewrite ?(t58 x x' u w H). rewrite ?(t69 x x' u w H). reflexivity. Qed.
Lemma t110 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d110 x x' u = d110 x x' w. Proof. intro H. unfold d110. rewrite ?H by lia. rewrite ?(t109 x x' u w H). reflexivity. Qed.
Lemma t111 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d111 x x' u = d111 x x' w. Proof. intro H. unfold d111. rewrite ?H by lia. rewrite ?(t52 x x' u w H). rewrite ?(t110 x x' u w H). reflexivity. Qed.
Lemma t112 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d112 x x' u = d112 x x' w. Proof. intro H. unfold d112. rewrite ?H by lia. rewrite ?(t111 x x' u w H). reflexivity. Qed.
Lemma t113 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d113 x x' u = d113 x x' w. Proof. intro H. unfold d113. rewrite ?H by lia. rewrite ?(t23 x x' u w H). reflexivity. Qed.
Lemma t114 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d114 x x' u = d114 x x' w. Proof. intro H. unfold d114. rewrite ?H by lia. rewrite ?(t24 x x' u w H). reflexivity. Qed.
Lemma t115 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d115 x x' u = d115 x x' w. Proof. intro H. unfold d115. rewrite ?H by lia. rewrite ?(t114 x x' u w H). reflexivity. Qed.
Lemma t116 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d116 x x' u = d116 x x' w. Proof. intro H. unfold d116. rewrite ?H by lia. rewrite ?(t113 x x' u w H). rewrite ?(t115 x x' u w H). reflexivity. Qed.
Lemma t117 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d117 x x' u = d117 x x' w. Proof. intro H. unfold d117. rewrite ?H by lia. rewrite ?(t112 x x' u w H). rewrite ?(t116 x x' u w H). reflexivity. Qed.
Lemma t118 x x' u w : (forall k, (k<6)%nat -> u k = w k) -> d118 x x' u = d118 x x' w. Proof. intro H. unfold d118. rewrite ?H by lia. rewrite ?(t117 x x' u w H). reflexivity. Qed.
Lemma w0 x y : (forall k, (k<9)%nat -> x k = y k) -> v0 x = v0 y. Proof. intro H. unfold v0. rewrite ?H by lia. reflexivity. Qed.
Lemma w1 x y : (forall k, (k<9)%nat -> x k = y k) -> v1 x = v1 y. Proof. intro H. unfold v1. rewrite ?H by lia. rewrite ?(w0 x y H). reflexivity. Qed.
Lemma w2 x y : (forall k, (k<9)%nat -> x k = y k) -> v2 x = v2 y. Proof. intro H. unfold v2. rewrite ?H by lia. reflexivity. Qed.
Lemma w3 x y : (forall k, (k<9)%nat -> x k = y k) -> v3 x = v3 y. Proof. intro H. unfold v3. rewrite ?H by lia. rewrite ?(w2 x y H). rewrite ?(w1 x y H). reflexivity. Qed.
Lemma w4 x y : (forall k, (k<9)%nat -> x k = y k) -> v4 x = v4 y. Proof. intro H. unfold v4. rewrite ?H by lia. rewrite ?(w3 x y H). reflexivity. Qed.
Lemma w5 x y : (forall k, (k<9)%nat -> x k = y k) -> v5 x = v5 y. Proof. intro H. unfold v5. rewrite ?H by lia. rewrite ?(w1 x y H). reflexivity. Qed.
Lemma w6 x y : (forall k, (k<9)%nat -> x k = y k) -> v6 x = v6 y. Proof. intro H. unfold v6. rewrite ?H by lia. rewrite ?(w2 x y H). reflexivity. Qed.
Lemma w7 x y : (forall k, (k<9)%nat -> x k = y k) -> v7 x = v7 y. Proof. intro H. unfold v7. rewrite ?H by lia. reflexivity. Qed.
Lemma w8 x y : (forall k, (k<9)%nat -> x k = y k) -> v8 x = v8 y. Proof. intro H. unfold v8. rewrite ?H by lia. rewrite ?(w7 x y H). rewrite ?(w5 x y H). reflexivity. Qed.
Lemma w9 x y : (forall k, (k<9)%nat -> x k = y k) -> v9 x = v9 y. Proof. intro H. unfold v9. rewrite ?H by lia. rewrite ?(w7 x y H). rewrite ?(w6 x y H). reflexivity. Qed.
Lemma w10 x y : (forall k, (k<9)%nat -> x k = y k) -> v10 x = v10 y. Proof. intro H. unfold v10. rewrite ?H by lia. rewrite ?(w7 x y H). rewrite ?(w4 x y H). reflexivity. Qed.
Lemma w11 x y : (forall k, (k<9)%nat -> x k = y k) -> v11 x = v11 y. Proof. intro H. unfold v11. rewrite ?H by lia. reflexivity. Qed.
Lemma w12 x y : (forall k, (k<9)%nat -> x k = y k) -> v12 x = v12 y. Proof. intro H. unfold v12. rewrite ?H by lia. reflexivity. Qed.
Lemma w13 x y : (forall k, (k<9)%nat -> x k = y k) -> v13 x = v13 y. Proof. intro H. unfold v13. rewrite ?H by lia. rewrite ?(w11 x y H). rewrite ?(w12 x y H). reflexivity. Qed.
Lemma w14 x y : (forall k, (k<9)%nat -> x k = y k) -> v14 x = v14 y. Proof. intro H. unfold v14. rewrite ?H by lia. reflexivity. Qed.
Lemma w15 x y : (forall k, (k<9)%nat -> x k = y k) -> v15 x = v15 y. Proof. intro H. unfold v15. rewrite ?H by lia. reflexivity. Qed.
Lemma w16 x y : (forall k, (k<9)%nat -> x k = y k) -> v16 x = v16 y. Proof. intro H. unfold v16. rewrite ?H by lia. rewrite ?(w15 x y H). reflexivity. Qed.
Lemma w17 x y : (forall k, (k<9)%nat -> x k = y k) -> v17 x = v17 y. Proof. intro H. unfold v17. rewrite ?H by lia. rewrite ?(w14 x y H). rewrite ?(w16 x y H). reflexivity. Qed.
Lemma w18 x y : (forall k, (k<9)%nat -> x k = y k) -> v18 x = v18 y. Proof. intro H. unfold v18. rewrite ?H by lia. reflexivity. Qed.
Lemma w19 x y : (forall k, (k<9)%nat -> x k = y k) -> v19 x = v19 y. Proof. intro H. unfold v19. rewrite ?H by lia. rewrite ?(w18 x y H). reflexivity. Qed.
Lemma w20 x y : (forall k, (k<9)%nat -> x k = y k) -> v20 x = v20 y. Proof. intro H. unfold v20. rewrite ?H by lia. reflexivity. Qed.
Lemma w21 x y : (forall k, (k<9)%nat -> x k = y k) -> v21 x = v21 y. Proof. intro H. unfold v21. rewrite ?H by lia. rewrite ?(w19 x y H). rewrite ?(w20 x y H). reflexivity. Qed.
Lemma w22 x y : (forall k, (k<9)%nat -> x k = y k) -> v22 x = v22 y. Proof. intro H. unfold v22. rewrite ?H by lia. rewrite ?(w4 x y H). rewrite ?(w13 x y H). reflexivity. Qed.
Lemma w23 x y : (forall k, (k<9)%nat -> x k = y k) -> v23 x = v23 y. Proof. intro H. unfold v23. rewrite ?H by lia. rewrite ?(w22 x y H). reflexivity. Qed.
Lemma w24 x y : (forall k, (k<9)%nat -> x k = y k) -> v24 x = v24 y. Proof. intro H. unfold v24. rewrite ?H by lia. rewrite ?(w8 x y H). rewrite ?(w17 x y H). reflexivity. Qed.
Lemma w25 x y : (forall k, (k<9)%nat -> x k = y k) -> v25 x = v25 y. Proof. intro H. unfold v25. rewrite ?H by lia. rewrite ?(w9 x y H). rewrite ?(w21 x y H). reflexivity. Qed.
Lemma w26 x y : (forall k, (k<9)%nat -> x k = y k) -> v26 x = v26 y. Proof. intro H. unfold v26. rewrite ?H by lia. rewrite ?(w23 x y H). reflexivity. Qed.
Lemma w27 x y : (forall k, (k<9)%nat -> x k = y k) -> v27 x = v27 y. Proof. intro H. unfold v27. rewrite ?H by lia. rewrite ?(w24 x y H). reflexivity. Qed.
Lemma w28 x y : (forall k, (k<9)%nat -> x k = y k) -> v28 x = v28 y. Proof. intro H. unfold v28. rewrite ?H by lia. reflexivity. Qed.
Lemma w29 x y : (forall k, (k<9)%nat -> x k = y k) -> v29 x = v29 y. Proof. intro H. unfold v29. rewrite ?H by lia. reflexivity. Qed.
Lemma w30 x y : (forall k, (k<9)%nat -> x k = y k) -> v30 x = v30 y. Proof. intro H. unfold v30. rewrite ?H by lia. reflexivity. Qed.
Lemma w31 x y : (forall k, (k<9)%nat -> x k = y k) -> v31 x = v31 y. Proof. intro H. unfold v31. rewrite ?H by lia. rewrite ?(w30 x y H). reflexivity. Qed.
Lemma w32 x y : (forall k, (k<9)%nat -> x k = y k) -> v32 x = v32 y. Proof. intro H. unfold v32. rewrite ?H by lia. rewrite ?(w13 x y H). reflexivity. Qed.
Lemma w33 x y : (forall k, (k<9)%nat -> x k = y k) -> v33 x = v33 y. Proof. intro H. unfold v33. rewrite ?H by lia. rewrite ?(w32 x y H). reflexivity. Qed.
Lemma w34 x y : (forall k, (k<9)%nat -> x k = y k) -> v34 x = v34 y. Proof. intro H. unfold v34. rewrite ?H by lia. rewrite ?(w10 x y H). rewrite ?(w28 x y H). reflexivity. Qed.
Lemma w35 x y : (forall k, (k<9)%nat -> x k = y k) -> v35 x = v35 y. Proof. intro H. unfold v35. rewrite ?H by lia. rewrite ?(w33 x y H). rewrite ?(w34 x y H). reflexivity. Qed.
Lemma w36 x y : (forall k, (k<9)%nat -> x k = y k) -> v36 x = v36 y. Proof. intro H. unfold v36. rewrite ?H by lia. rewrite ?(w17 x y H). reflexivity. Qed.
Lemma w37 x y : (forall k, (k<9)%nat -> x k = y k) -> v37 x = v37 y. Proof. intro H. unfold v37. rewrite ?H by lia. rewrite ?(w36 x y H). reflexivity. Qed.
Lemma w38 x y : (forall k, (k<9)%nat -> x k = y k) -> v38 x = v38 y. Proof. intro H. unfold v38. rewrite ?H by lia. rewrite ?(w10 x y H). rewrite ?(w29 x y H). reflexivity. Qed.
Lemma w39 x y : (forall k, (k<9)%nat -> x k = y k) -> v39 x = v39 y. Proof. intro H. unfold v39. rewrite ?H by lia. rewrite ?(w37 x y H). rewrite ?(w38 x y H). reflexivity. Qed.
Lemma w40 x y : (forall k, (k<9)%nat -> x k = y k) -> v40 x = v40 y. Proof. intro H. unfold v40. rewrite ?H by lia. rewrite ?(w21 x y H). reflexivity. Qed.
Lemma w41 x y : (forall k, (k<9)%nat -> x k = y k) -> v41 x = v41 y. Proof. intro H. unfold v41. rewrite ?H by lia. rewrite ?(w10 x y H). rewrite ?(w31 x y H). reflexivity. Qed.
Lemma w42 x y : (forall k, (k<9)%nat -> x k = y k) -> v42 x = v42 y. Proof. intro H. unfold v42. rewrite ?H by lia. rewrite ?(w40 x y H). rewrite ?(w41 x y H). reflexivity. Qed.
Lemma w43 x y : (forall k, (k<9)%nat -> x k = y k) -> v43 x = v43 y. Proof. intro H. unfold v43. rewrite ?H by lia. rewrite ?(w8 x y H). rewrite ?(w9 x y H). reflexivity. Qed.
Lemma w44 x y : (forall k, (k<9)%nat -> x k = y k) -> v44 x = v44 y. Proof. intro H. unfold v44. rewrite ?H by lia. rewrite ?(w3 x y H). reflexivity. Qed.
Lemma w45 x y : (forall k, (k<9)%nat -> x k = y k) -> v45 x = v45 y. Proof. intro H. unfold v45. rewrite ?H by lia. rewrite ?(w35 x y H). reflexivity. Qed.
Lemma w46 x y : (forall k, (k<9)%nat -> x k = y k) -> v46 x = v46 y. Proof. intro H. unfold v46. rewrite ?H by lia. rewrite ?(w8 x y H). rewrite ?(w9 x y H). reflexivity. Qed.
Lemma w47 x y : (forall k, (k<9)%nat -> x k = y k) -> v47 x = v47 y. Proof. intro H. unfold v47. rewrite ?H by lia. rewrite ?(w46 x y H). reflexivity. Qed.
Lemma w48 x y : (forall k, (k<9)%nat -> x k = y k) -> v48 x = v48 y. Proof. intro H. unfold v48. rewrite ?H by lia. rewrite ?(w45 x y H). rewrite ?(w47 x y H). reflexivity. Qed.
Lemma w49 x y : (forall k, (k<9)%nat -> x k = y k) -> v49 x = v49 y. Proof. intro H. unfold v49. rewrite ?H by lia. rewrite ?(w48 x y H). reflexivity. Qed.
Lemma w50 x y : (forall k, (k<9)%nat -> x k = y k) -> v50 x = v50 y. Proof. intro H. unfold v50. rewrite ?H by lia. rewrite ?(w43 x y H). reflexivity. Qed.
Lemma w51 x y : (forall k, (k<9)%nat -> x k = y k) -> v51 x = v51 y. Proof. intro H. unfold v51. rewrite ?H by lia. rewrite ?(w50 x y H). reflexivity. Qed.
Lemma w52 x y : (forall k, (k<9)%nat -> x k = y k) -> v52 x = v52 y. Proof. intro H. unfold v52. rewrite ?H by lia. rewrite ?(w49 x y H). rewrite ?(w51 x y H). reflexivity. Qed.
Lemma w53 x y : (forall k, (k<9)%nat -> x k = y k) -> v53 x = v53 y. Proof. intro H. unfold v53. rewrite ?H by lia. rewrite ?(w4 x y H). reflexivity. Qed.
Lemma w54 x y : (forall k, (k<9)%nat -> x k = y k) -> v54 x = v54 y. Proof. intro H. unfold v54. rewrite ?H by lia. rewrite ?(w44 x y H). rewrite ?(w9 x y H). reflexivity. Qed.
Lemma w55 x y : (forall k, (k<9)%nat -> x k = y k) -> v55 x = v55 y. Proof. intro H. unfold v55. rewrite ?H by lia. rewrite ?(w9 x y H). rewrite ?(w54 x y H). reflexivity. Qed.
Lemma w56 x y : (forall k, (k<9)%nat -> x k = y k) -> v56 x = v56 y. Proof. intro H. unfold v56. rewrite ?H by lia. rewrite ?(w55 x y H). reflexivity. Qed.
Lemma w57 x y : (forall k, (k<9)%nat -> x k = y k) -> v57 x = v57 y. Proof. intro H. unfold v57. rewrite ?H by lia. rewrite ?(w53 x y H). rewrite ?(w56 x y H). reflexivity. Qed.
Lemma w58 x y : (forall k, (k<9)%nat -> x k = y k) -> v58 x = v58 y. Proof. intro H. unfold v58. rewrite ?H by lia. rewrite ?(w39 x y H). rewrite ?(w57 x y H). reflexivity. Qed.
Lemma w59 x y : (forall k, (k<9)%nat -> x k = y k) -> v59 x = v59 y. Proof. intro H. unfold v59. rewrite ?H by lia. rewrite ?(w44 x y H). rewrite ?(w8 x y H). reflexivity. Qed.
Lemma w60 x y : (forall k, (k<9)%nat -> x k = y k) -> v60 x = v60 y. Proof. intro H. unfold v60. rewrite ?H by lia. rewrite ?(w8 x y H). rewrite ?(w59 x y H). reflexivity. Qed.
Lemma w61 x y : (forall k, (k<9)%nat -> x k = y k) -> v61 x = v61 y. Proof. intro H. unfold v61. rewrite ?H by lia. rewrite ?(w60 x y H). reflexivity. Qed.
Lemma w62 x y : (forall k, (k<9)%nat -> x k = y k) -> v62 x = v62 y. Proof. intro H. unfold v62. rewrite ?H by lia. rewrite ?(w53 x y H). rewrite ?(w61 x y H). reflexivity. Qed.
Lemma w63 x y : (forall k, (k<9)%nat -> x k = y k) -> v63 x = v63 y. Proof. intro H. unfold v63. rewrite ?H by lia. rewrite ?(w42 x y H). rewrite ?(w62 x y H). reflexivity. Qed.
Lemma w64 x y : (forall k, (k<9)%nat -> x k = y k) -> v64 x = v64 y. Proof. intro H. unfold v64. rewrite ?H by lia. rewrite ?(w4 x y H). rewrite ?(w28 x y H). reflexivity. Qed.
Lemma w65 x y : (forall k, (k<9)%nat -> x k = y k) -> v65 x = v65 y. Proof. intro H. unfold v65. rewrite ?H by lia. rewrite ?(w64 x y H). reflexivity. Qed.
Lemma w66 x y : (forall k, (k<9)%nat -> x k = y k) -> v66 x = v66 y. Proof. intro H. unfold v66. rewrite ?H by lia. rewrite ?(w8 x y H). rewrite ?(w29 x y H). reflexivity. Qed.
Lemma w67 x y : (forall k, (k<9)%nat -> x k = y k) -> v67 x = v67 y. Proof. intro H. unfold v67. rewrite ?H by lia. rewrite ?(w9 x y H). rewrite ?(w31 x y H). reflexivity. Qed.
Lemma w68 x y : (forall k, (k<9)%nat -> x k = y k) -> v68 x = v68 y. Proof. intro H. unfold v68. rewrite ?H by lia. rewrite ?(w66 x y H). rewrite ?(w67 x y H). reflexivity. Qed.
Lemma w69 x y : (forall k, (k<9)%nat -> x k = y k) -> v69 x = v69 y. Proof. intro H. unfold v69. rewrite ?H by lia. rewrite ?(w65 x y H). rewrite ?(w68 x y H). reflexivity. Qed.
Lemma w70 x y : (forall k, (k<9)%nat -> x k = y k) -> v70 x = v70 y. Proof. intro H. unfold v70. rewrite ?H by lia. rewrite ?(w4 x y H). rewrite ?(w10 x y H). reflexivity. Qed.
Lemma w71 x y : (forall k, (k<9)%nat -> x k = y k) -> v71 x = v71 y. Proof. intro H. unfold v71. rewrite ?H by lia. rewrite ?(w70 x y H). reflexivity. Qed.
Lemma w72 x y : (forall k, (k<9)%nat -> x k = y k) -> v72 x = v72 y. Proof. intro H. unfold v72. rewrite ?H by lia. rewrite ?(w27 x y H). reflexivity. Qed.
Lemma w73 x y : (forall k, (k<9)%nat -> x k = y k) -> v73 x = v73 y. Proof. intro H. unfold v73. rewrite ?H by lia. rewrite ?(w71 x y H). rewrite ?(w72 x y H). reflexivity. Qed.
Lemma w74 x y : (forall k, (k<9)%nat -> x k = y k) -> v74 x = v74 y. Proof. intro H. unfold v74. rewrite ?H by lia. rewrite ?(w25 x y H). reflexivity. Qed.
Lemma w75 x y : (forall k, (k<9)%nat -> x k = y k) -> v75 x = v75 y. Proof. intro H. unfold v75. rewrite ?H by lia. rewrite ?(w73 x y H). rewrite ?(w74 x y H). reflexivity. Qed.
Lemma w76 x y : (forall k, (k<9)%nat -> x k = y k) -> v76 x = v76 y. Proof. intro H. unfold v76. rewrite ?H by lia. rewrite ?(w75 x y H). reflexivity. Qed.
Lemma w77 x y : (forall k, (k<9)%nat -> x k = y k) -> v77 x = v77 y. Proof. intro H. unfold v77. rewrite ?H by lia. rewrite ?(w76 x y H). reflexivity. Qed.
Lemma w78 x y : (forall k, (k<9)%nat -> x k = y k) -> v78 x = v78 y. Proof. intro H. unfold v78. rewrite ?H by lia. rewrite ?(w26 x y H). reflexivity. Qed.
Lemma w79 x y : (forall k, (k<9)%nat -> x k = y k) -> v79 x = v79 y. Proof. intro H. unfold v79. rewrite ?H by lia. rewrite ?(w8 x y H). rewrite ?(w10 x y H). reflexivity. Qed.
Lemma w80 x y : (forall k, (k<9)%nat -> x k = y k) -> v80 x = v80 y. Proof. intro H. unfold v80. rewrite ?H by lia. rewrite ?(w79 x y H). reflexivity. Qed.
Lemma w81 x y : (forall k, (k<9)%nat -> x k = y k) -> v81 x = v81 y. Proof. intro H. unfold v81. rewrite ?H by lia. rewrite ?(w25 x y H). reflexivity. Qed.
Lemma w82 x y : (forall k, (k<9)%nat -> x k = y k) -> v82 x = v82 y. Proof. intro H. unfold v82. rewrite ?H by lia. rewrite ?(w80 x y H). rewrite ?(w81 x y H). reflexivity. Qed.
Lemma w83 x y : (forall k, (k<9)%nat -> x k = y k) -> v83 x = v83 y. Proof. intro H. unfold v83. rewrite ?H by lia. rewrite ?(w78 x y H). rewrite ?(w82 x y H). reflexivity. Qed.
Lemma w84 x y : (forall k, (k<9)%nat -> x k = y k) -> v84 x = v84 y. Proof. intro H. unfold v84. rewrite ?H by lia. rewrite ?(w83 x y H). reflexivity. Qed.
Lemma w85 x y : (forall k, (k<9)%nat -> x k = y k) -> v85 x = v85 y. Proof. intro H. unfold v85. rewrite ?H by lia. rewrite ?(w24 x y H). reflexivity. Qed.
Lemma w86 x y : (forall k, (k<9)%nat -> x k = y k) -> v86 x = v86 y. Proof. intro H. unfold v86. rewrite ?H by lia. rewrite ?(w23 x y H). reflexivity. Qed.
Lemma w87 x y : (forall k, (k<9)%nat -> x k = y k) -> v87 x = v87 y. Proof. intro H. unfold v87. rewrite ?H by lia. rewrite ?(w85 x y H). rewrite ?(w86 x y H). reflexivity. Qed.
Lemma w88 x y : (forall k, (k<9)%nat -> x k = y k) -> v88 x = v88 y. Proof. intro H. unfold v88. rewrite ?H by lia. rewrite ?(w9 x y H). rewrite ?(w10 x y H). reflexivity. Qed.
Lemma w89 x y : (forall k, (k<9)%nat -> x k = y k) -> v89 x = v89 y. Proof. intro H. unfold v89. rewrite ?H by lia. rewrite ?(w88 x y H). reflexivity. Qed.
Lemma w90 x y : (forall k, (k<9)%nat -> x k = y k) -> v90 x = v90 y. Proof. intro H. unfold v90. rewrite ?H by lia. rewrite ?(w87 x y H). rewrite ?(w89 x y H). reflexivity. Qed.
Lemma w91 x y : (forall k, (k<9)%nat -> x k = y k) -> v91 x = v91 y. Proof. intro H. unfold v91. rewrite ?H by lia. rewrite ?(w90 x y H). reflexivity. Qed.
Lemma w92 x y : (forall k, (k<9)%nat -> x k = y k) -> v92 x = v92 y. Proof. intro H. unfold v92. rewrite ?H by lia. rewrite ?(w63 x y H). rewrite ?(w69 x y H). reflexivity. Qed.
Lemma w93 x y : (forall k, (k<9)%nat -> x k = y k) -> v93 x = v93 y. Proof. intro H. unfold v93. rewrite ?H by lia. rewrite ?(w58 x y H). rewrite ?(w92 x y H). reflexivity. Qed.
Lemma w94 x y : (forall k, (k<9)%nat -> x k = y k) -> v94 x = v94 y. Proof. intro H. unfold v94. rewrite ?H by lia. rewrite ?(w93 x y H). reflexivity. Qed.
Lemma w95 x y : (forall k, (k<9)%nat -> x k = y k) -> v95 x = v95 y. Proof. intro H. unfold v95. rewrite ?H by lia. rewrite ?(w27 x y H). reflexivity. Qed.
Lemma w96 x y : (forall k, (k<9)%nat -> x k = y k) -> v96 x = v96 y. Proof. intro H. unfold v96. rewrite ?H by lia. rewrite ?(w25 x y H). reflexivity. Qed.
Lemma w97 x y : (forall k, (k<9)%nat -> x k = y k) -> v97 x = v97 y. Proof. intro H. unfold v97. rewrite ?H by lia. rewrite ?(w95 x y H). rewrite ?(w96 x y H). reflexivity. Qed.
Lemma w98 x y : (forall k, (k<9)%nat -> x k = y k) -> v98 x = v98 y. Proof. intro H. unfold v98. rewrite ?H by lia. rewrite ?(w94 x y H). rewrite ?(w97 x y H). reflexivity. Qed.
Lemma w99 x y : (forall k, (k<9)%nat -> x k = y k) -> v99 x = v99 y. Proof. intro H. unfold v99. rewrite ?H by lia. rewrite ?(w98 x y H). reflexivity. Qed.
Lemma w100 x y : (forall k, (k<9)%nat -> x k = y k) -> v100 x = v100 y. Proof. intro H. unfold v100. rewrite ?H by lia. rewrite ?(w92 x y H). reflexivity. Qed.
Lemma w101 x y : (forall k, (k<9)%nat -> x k = y k) -> v101 x = v101 y. Proof. intro H. unfold v101. rewrite ?H by lia. rewrite ?(w52 x y H). rewrite ?(w100 x y H). reflexivity. Qed.
Lemma w102 x y : (forall k, (k<9)%nat -> x k = y k) -> v102 x = v102 y. Proof. intro H. unfold v102. rewrite ?H by lia. rewrite ?(w101 x y H). reflexivity. Qed.
Lemma w103 x y : (forall k, (k<9)%nat -> x k = y k) -> v103 x = v103 y. Proof. intro H. unfold v103. rewrite ?H by lia. rewrite ?(w25 x y H). reflexivity. Qed.
Lemma w104 x y : (forall k, (k<9)%nat -> x k = y k) -> v104 x = v104 y. Proof. intro H. unfold v104. rewrite ?H by lia. rewrite ?(w103 x y H). reflexivity. Qed.
Lemma w105 x y : (forall k, (k<9)%nat -> x k = y k) -> v105 x = v105 y. Proof. intro H. unfold v105. rewrite ?H by lia. rewrite ?(w26 x y H). reflexivity. Qed.
Lemma w106 x y : (forall k, (k<9)%nat -> x k = y k) -> v106 x = v106 y. Proof. intro H. unfold v106. rewrite ?H by lia. rewrite ?(w104 x y H). rewrite ?(w105 x y H). reflexivity. Qed.
Lemma w107 x y : (forall k, (k<9)%nat -> x k = y k) -> v107 x = v107 y. Proof. intro H. unfold v107. rewrite ?H by lia. rewrite ?(w102 x y H). rewrite ?(w106 x y H). reflexivity. Qed.
Lemma w108 x y : (forall k, (k<9)%nat -> x k = y k) -> v108 x = v108 y. Proof. intro H. unfold v108. rewrite ?H by lia. rewrite ?(w107 x y H). reflexivity. Qed.
Lemma w109 x y : (forall k, (k<9)%nat -> x k = y k) -> v109 x = v109 y. Proof. intro H. unfold v109. rewrite ?H by lia. rewrite ?(w58 x y H). rewrite ?(w69 x y H). reflexivity. Qed.
Lemma w110 x y : (forall k, (k<9)%nat -> x k = y k) -> v110 x = v110 y. Proof. intro H. unfold v110. rewrite ?H by lia. rewrite ?(w109 x y H). reflexivity. Qed.
Lemma w111 x y : (forall k, (k<9)%nat -> x k = y k) -> v111 x = v111 y. Proof. intro H. unfold v111. rewrite ?H by lia. rewrite ?(w52 x y H). rewrite ?(w110 x y H). reflexivity. Qed.
Lemma w112 x y : (forall k, (k<9)%nat -> x k = y k) -> v112 x = v112 y. Proof. intro H. unfold v112. rewrite ?H by lia. rewrite ?(w111 x y H). reflexivity. Qed.
Lemma w113 x y : (forall k, (k<9)%nat -> x k = y k) -> v113 x = v113 y. Proof. intro H. unfold v113. rewrite ?H by lia. rewrite ?(w23 x y H). reflexivity. Qed.
Lemma w114 x y : (forall k, (k<9)%nat -> x k = y k) -> v114 x = v114 y. Proof. intro H. unfold v114. rewrite ?H by lia. rewrite ?(w24 x y H). reflexivity. Qed.
Lemma w115 x y : (forall k, (k<9)%nat -> x k = y k) -> v115 x = v115 y. Proof. intro H. unfold v115. rewrite ?H by lia. rewrite ?(w114 x y H). reflexivity. Qed.
Lemma w116 x y : (forall k, (k<9)%nat -> x k = y k) -> v116 x = v116 y. Proof. intro H. unfold v116. rewrite ?H by lia. rewrite ?(w113 x y H). rewrite ?(w115 x y H). reflexivity. Qed.
Lemma w117 x y : (forall k, (k<9)%nat -> x k = y k) -> v117 x = v117 y. Proof. intro H. unfold v117. rewrite ?H by lia. rewrite ?(w112 x y H). rewrite ?(w116 x y H). reflexivity. Qed.
Lemma w118 x y : (forall k, (k<9)%nat -> x k = y k) -> v118 x = v118 y. Proof. intro H. unfold v118. rewrite ?H by lia. rewrite ?(w117 x y H). reflexivity. Qed.
Lemma w119 x y : (forall k, (k<9)%nat -> x k = y k) -> v119 x = v119 y. Proof. intro H. unfold v119. rewrite ?H by lia. reflexivity. Qed.
Lemma z0 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d0 x x' u = d0 y y' u. Proof. intros H K. unfold d0. rewrite ?H,?K by lia. reflexivity. Qed.
Lemma z1 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d1 x x' u = d1 y y' u. Proof. intros H K. unfold d1. rewrite ?H,?K by lia. rewrite ?(w0 x y H),?(w0 x' y' K). rewrite ?(z0 x x' y y' u H K). reflexivity. Qed.
Lemma z2 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d2 x x' u = d2 y y' u. Proof. intros H K. unfold d2. rewrite ?H,?K by lia. reflexivity. Qed.
Lemma z3 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d3 x x' u = d3 y y' u. Proof. intros H K. unfold d3. rewrite ?H,?K by lia. rewrite ?(w2 x y H),?(w2 x' y' K). rewrite ?(z2 x x' y y' u H K). rewrite ?(w1 x y H),?(w1 x' y' K). rewrite ?(z1 x x' y y' u H K). reflexivity. Qed.
Lemma z4 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d4 x x' u = d4 y y' u. Proof. intros H K. unfold d4. rewrite ?H,?K by lia. rewrite ?(w3 x y H),?(w3 x' y' K). rewrite ?(z3 x x' y y' u H K). reflexivity. Qed.
Lemma z5 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d5 x x' u = d5 y y' u. Proof. intros H K. unfold d5. rewrite ?H,?K by lia. rewrite ?(w1 x y H),?(w1 x' y' K). rewrite ?(z1 x x' y y' u H K). reflexivity. Qed.
Lemma z6 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d6 x x' u = d6 y y' u. Proof. intros H K. unfold d6. rewrite ?H,?K by lia. rewrite ?(w2 x y H),?(w2 x' y' K). rewrite ?(z2 x x' y y' u H K). reflexivity. Qed.
Lemma z7 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d7 x x' u = d7 y y' u. Proof. intros H K. unfold d7. rewrite ?H,?K by lia. reflexivity. Qed.
Lemma z8 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d8 x x' u = d8 y y' u. Proof. intros H K. unfold d8. rewrite ?H,?K by lia. rewrite ?(w7 x y H),?(w7 x' y' K). rewrite ?(z7 x x' y y' u H K). rewrite ?(w5 x y H),?(w5 x' y' K). rewrite ?(z5 x x' y y' u H K). reflexivity. Qed.
Lemma z9 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d9 x x' u = d9 y y' u. Proof. intros H K. unfold d9. rewrite ?H,?K by lia. rewrite ?(w7 x y H),?(w7 x' y' K). rewrite ?(z7 x x' y y' u H K). rewrite ?(w6 x y H),?(w6 x' y' K). rewrite ?(z6 x x' y y' u H K). reflexivity. Qed.
Lemma z10 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d10 x x' u = d10 y y' u. Proof. intros H K. unfold d10. rewrite ?H,?K by lia. rewrite ?(w7 x y H),?(w7 x' y' K). rewrite ?(z7 x x' y y' u H K). rewrite ?(w4 x y H),?(w4 x' y' K). rewrite ?(z4 x x' y y' u H K). reflexivity. Qed.
Lemma z11 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d11 x x' u = d11 y y' u. Proof. intros H K. unfold d11. rewrite ?H,?K by lia. reflexivity. Qed.
Lemma z12 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d12 x x' u = d12 y y' u. Proof. intros H K. unfold d12. rewrite ?H,?K by lia. reflexivity. Qed.
Lemma z13 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d13 x x' u = d13 y y' u. Proof. intros H K. unfold d13. rewrite ?H,?K by lia. rewrite ?(w11 x y H),?(w11 x' y' K). rewrite ?(z11 x x' y y' u H K). rewrite ?(w12 x y H),?(w12 x' y' K). rewrite ?(z12 x x' y y' u H K). reflexivity. Qed.
Lemma z14 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d14 x x' u = d14 y y' u. Proof. intros H K. unfold d14. rewrite ?H,?K by lia. reflexivity. Qed.
Lemma z15 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d15 x x' u = d15 y y' u. Proof. intros H K. unfold d15. rewrite ?H,?K by lia. reflexivity. Qed.
Lemma z16 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d16 x x' u = d16 y y' u. Proof. intros H K. unfold d16. rewrite ?H,?K by lia. rewrite ?(w15 x y H),?(w15 x' y' K). rewrite ?(z15 x x' y y' u H K). reflexivity. Qed.
Lemma z17 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d17 x x' u = d17 y y' u. Proof. intros H K. unfold d17. rewrite ?H,?K by lia. rewrite ?(w14 x y H),?(w14 x' y' K). rewrite ?(z14 x x' y y' u H K). rewrite ?(w16 x y H),?(w16 x' y' K). rewrite ?(z16 x x' y y' u H K). reflexivity. Qed.
Lemma z18 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d18 x x' u = d18 y y' u. Proof. intros H K. unfold d18. rewrite ?H,?K by lia. reflexivity. Qed.
Lemma z19 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d19 x x' u = d19 y y' u. Proof. intros H K. unfold d19. rewrite ?H,?K by lia. rewrite ?(w18 x y H),?(w18 x' y' K). rewrite ?(z18 x x' y y' u H K). reflexivity. Qed.
Lemma z20 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d20 x x' u = d20 y y' u. Proof. intros H K. unfold d20. rewrite ?H,?K by lia. reflexivity. Qed.
Lemma z21 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d21 x x' u = d21 y y' u. Proof. intros H K. unfold d21. rewrite ?H,?K by lia. rewrite ?(w19 x y H),?(w19 x' y' K). rewrite ?(z19 x x' y y' u H K). rewrite ?(w20 x y H),?(w20 x' y' K). rewrite ?(z20 x x' y y' u H K). reflexivity. Qed.
Lemma z22 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d22 x x' u = d22 y y' u. Proof. intros H K. unfold d22. rewrite ?H,?K by lia. rewrite ?(w4 x y H),?(w4 x' y' K). rewrite ?(z4 x x' y y' u H K). rewrite ?(w13 x y H),?(w13 x' y' K). rewrite ?(z13 x x' y y' u H K). reflexivity. Qed.
Lemma z23 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d23 x x' u = d23 y y' u. Proof. intros H K. unfold d23. rewrite ?H,?K by lia. rewrite ?(w22 x y H),?(w22 x' y' K). rewrite ?(z22 x x' y y' u H K). reflexivity. Qed.
Lemma z24 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d24 x x' u = d24 y y' u. Proof. intros H K. unfold d24. rewrite ?H,?K by lia. rewrite ?(w8 x y H),?(w8 x' y' K). rewrite ?(z8 x x' y y' u H K). rewrite ?(w17 x y H),?(w17 x' y' K). rewrite ?(z17 x x' y y' u H K). reflexivity. Qed.
Lemma z25 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d25 x x' u = d25 y y' u. Proof. intros H K. unfold d25. rewrite ?H,?K by lia. rewrite ?(w9 x y H),?(w9 x' y' K). rewrite ?(z9 x x' y y' u H K). rewrite ?(w21 x y H),?(w21 x' y' K). rewrite ?(z21 x x' y y' u H K). reflexivity. Qed.
Lemma z26 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d26 x x' u = d26 y y' u. Proof. intros H K. unfold d26. rewrite ?H,?K by lia. rewrite ?(w23 x y H),?(w23 x' y' K). rewrite ?(z23 x x' y y' u H K). reflexivity. Qed.
Lemma z27 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d27 x x' u = d27 y y' u. Proof. intros H K. unfold d27. rewrite ?H,?K by lia. rewrite ?(w24 x y H),?(w24 x' y' K). rewrite ?(z24 x x' y y' u H K). reflexivity. Qed.
Lemma z28 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d28 x x' u = d28 y y' u. Proof. intros H K. unfold d28. rewrite ?H,?K by lia. reflexivity. Qed.
Lemma z29 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d29 x x' u = d29 y y' u. Proof. intros H K. unfold d29. rewrite ?H,?K by lia. reflexivity. Qed.
Lemma z30 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d30 x x' u = d30 y y' u. Proof. intros H K. unfold d30. rewrite ?H,?K by lia. reflexivity. Qed.
Lemma z31 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d31 x x' u = d31 y y' u. Proof. intros H K. unfold d31. rewrite ?H,?K by lia. rewrite ?(w30 x y H),?(w30 x' y' K). rewrite ?(z30 x x' y y' u H K). reflexivity. Qed.
Lemma z32 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d32 x x' u = d32 y y' u. Proof. intros H K. unfold d32. rewrite ?H,?K by lia. rewrite ?(w13 x y H),?(w13 x' y' K). rewrite ?(z13 x x' y y' u H K). reflexivity. Qed.
Lemma z33 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d33 x x' u = d33 y y' u. Proof. intros H K. unfold d33. rewrite ?H,?K by lia. rewrite ?(w32 x y H),?(w32 x' y' K). rewrite ?(z32 x x' y y' u H K). reflexivity. Qed.
Lemma z34 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d34 x x' u = d34 y y' u. Proof. intros H K. unfold d34. rewrite ?H,?K by lia. rewrite ?(w10 x y H),?(w10 x' y' K). rewrite ?(z10 x x' y y' u H K). rewrite ?(w28 x y H),?(w28 x' y' K). rewrite ?(z28 x x' y y' u H K). reflexivity. Qed.
Lemma z35 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d35 x x' u = d35 y y' u. Proof. intros H K. unfold d35. rewrite ?H,?K by lia. rewrite ?(w33 x y H),?(w33 x' y' K). rewrite ?(z33 x x' y y' u H K). rewrite ?(w34 x y H),?(w34 x' y' K). rewrite ?(z34 x x' y y' u H K). reflexivity. Qed.
Lemma z36 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d36 x x' u = d36 y y' u. Proof. intros H K. unfold d36. rewrite ?H,?K by lia. rewrite ?(w17 x y H),?(w17 x' y' K). rewrite ?(z17 x x' y y' u H K). reflexivity. Qed.
Lemma z37 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d37 x x' u = d37 y y' u. Proof. intros H K. unfold d37. rewrite ?H,?K by lia. rewrite ?(w36 x y H),?(w36 x' y' K). rewrite ?(z36 x x' y y' u H K). reflexivity. Qed.
Lemma z38 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d38 x x' u = d38 y y' u. Proof. intros H K. unfold d38. rewrite ?H,?K by lia. rewrite ?(w10 x y H),?(w10 x' y' K). rewrite ?(z10 x x' y y' u H K). rewrite ?(w29 x y H),?(w29 x' y' K). rewrite ?(z29 x x' y y' u H K). reflexivity. Qed.
Lemma z39 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d39 x x' u = d39 y y' u. Proof. intros H K. unfold d39. rewrite ?H,?K by lia. rewrite ?(w37 x y H),?(w37 x' y' K). rewrite ?(z37 x x' y y' u H K). rewrite ?(w38 x y H),?(w38 x' y' K). rewrite ?(z38 x x' y y' u H K). reflexivity. Qed.
Lemma z40 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d40 x x' u = d40 y y' u. Proof. intros H K. unfold d40. rewrite ?H,?K by lia. rewrite ?(w21 x y H),?(w21 x' y' K). rewrite ?(z21 x x' y y' u H K). reflexivity. Qed.
Lemma z41 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d41 x x' u = d41 y y' u. Proof. intros H K. unfold d41. rewrite ?H,?K by lia. rewrite ?(w10 x y H),?(w10 x' y' K). rewrite ?(z10 x x' y y' u H K). rewrite ?(w31 x y H),?(w31 x' y' K). rewrite ?(z31 x x' y y' u H K). reflexivity. Qed.
Lemma z42 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d42 x x' u = d42 y y' u. Proof. intros H K. unfold d42. rewrite ?H,?K by lia. rewrite ?(w40 x y H),?(w40 x' y' K). rewrite ?(z40 x x' y y' u H K). rewrite ?(w41 x y H),?(w41 x' y' K). rewrite ?(z41 x x' y y' u H K). reflexivity. Qed.
Lemma z43 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d43 x x' u = d43 y y' u. Proof. intros H K. unfold d43. rewrite ?H,?K by lia. rewrite ?(w8 x y H),?(w8 x' y' K). rewrite ?(z8 x x' y y' u H K). rewrite ?(w9 x y H),?(w9 x' y' K). rewrite ?(z9 x x' y y' u H K). reflexivity. Qed.
Lemma z44 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d44 x x' u = d44 y y' u. Proof. intros H K. unfold d44. rewrite ?H,?K by lia. rewrite ?(w3 x y H),?(w3 x' y' K). rewrite ?(z3 x x' y y' u H K). reflexivity. Qed.
Lemma z45 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d45 x x' u = d45 y y' u. Proof. intros H K. unfold d45. rewrite ?H,?K by lia. rewrite ?(w35 x y H),?(w35 x' y' K). rewrite ?(z35 x x' y y' u H K). reflexivity. Qed.
Lemma z46 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d46 x x' u = d46 y y' u. Proof. intros H K. unfold d46. rewrite ?H,?K by lia. rewrite ?(w8 x y H),?(w8 x' y' K). rewrite ?(z8 x x' y y' u H K). rewrite ?(w9 x y H),?(w9 x' y' K). rewrite ?(z9 x x' y y' u H K). reflexivity. Qed.
Lemma z47 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d47 x x' u = d47 y y' u. Proof. intros H K. unfold d47. rewrite ?H,?K by lia. rewrite ?(w46 x y H),?(w46 x' y' K). rewrite ?(z46 x x' y y' u H K). reflexivity. Qed.
Lemma z48 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d48 x x' u = d48 y y' u. Proof. intros H K. unfold d48. rewrite ?H,?K by lia. rewrite ?(w45 x y H),?(w45 x' y' K). rewrite ?(z45 x x' y y' u H K). rewrite ?(w47 x y H),?(w47 x' y' K). rewrite ?(z47 x x' y y' u H K). reflexivity. Qed.
Lemma z49 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d49 x x' u = d49 y y' u. Proof. intros H K. unfold d49. rewrite ?H,?K by lia. rewrite ?(w48 x y H),?(w48 x' y' K). rewrite ?(z48 x x' y y' u H K). reflexivity. Qed.
Lemma z50 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d50 x x' u = d50 y y' u. Proof. intros H K. unfold d50. rewrite ?H,?K by lia. rewrite ?(w43 x y H),?(w43 x' y' K). rewrite ?(z43 x x' y y' u H K). reflexivity. Qed.
Lemma z51 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d51 x x' u = d51 y y' u. Proof. intros H K. unfold d51. rewrite ?H,?K by lia. rewrite ?(w50 x y H),?(w50 x' y' K). rewrite ?(z50 x x' y y' u H K). reflexivity. Qed.
Lemma z52 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d52 x x' u = d52 y y' u. Proof. intros H K. unfold d52. rewrite ?H,?K by lia. rewrite ?(w49 x y H),?(w49 x' y' K). rewrite ?(z49 x x' y y' u H K). rewrite ?(w51 x y H),?(w51 x' y' K). rewrite ?(z51 x x' y y' u H K). reflexivity. Qed.
Lemma z53 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d53 x x' u = d53 y y' u. Proof. intros H K. unfold d53. rewrite ?H,?K by lia. rewrite ?(w4 x y H),?(w4 x' y' K). rewrite ?(z4 x x' y y' u H K). reflexivity. Qed.
Lemma z54 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d54 x x' u = d54 y y' u. Proof. intros H K. unfold d54. rewrite ?H,?K by lia. rewrite ?(w44 x y H),?(w44 x' y' K). rewrite ?(z44 x x' y y' u H K). rewrite ?(w9 x y H),?(w9 x' y' K). rewrite ?(z9 x x' y y' u H K). reflexivity. Qed.
Lemma z55 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d55 x x' u = d55 y y' u. Proof. intros H K. unfold d55. rewrite ?H,?K by lia. rewrite ?(w9 x y H),?(w9 x' y' K). rewrite ?(z9 x x' y y' u H K). rewrite ?(w54 x y H),?(w54 x' y' K). rewrite ?(z54 x x' y y' u H K). reflexivity. Qed.
Lemma z56 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d56 x x' u = d56 y y' u. Proof. intros H K. unfold d56. rewrite ?H,?K by lia. rewrite ?(w55 x y H),?(w55 x' y' K). rewrite ?(z55 x x' y y' u H K). reflexivity. Qed.
Lemma z57 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d57 x x' u = d57 y y' u. Proof. intros H K. unfold d57. rewrite ?H,?K by lia. rewrite ?(w53 x y H),?(w53 x' y' K). rewrite ?(z53 x x' y y' u H K). rewrite ?(w56 x y H),?(w56 x' y' K). rewrite ?(z56 x x' y y' u H K). reflexivity. Qed.
Lemma z58 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d58 x x' u = d58 y y' u. Proof. intros H K. unfold d58. rewrite ?H,?K by lia. rewrite ?(w39 x y H),?(w39 x' y' K). rewrite ?(z39 x x' y y' u H K). rewrite ?(w57 x y H),?(w57 x' y' K). rewrite ?(z57 x x' y y' u H K). reflexivity. Qed.
Lemma z59 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d59 x x' u = d59 y y' u. Proof. intros H K. unfold d59. rewrite ?H,?K by lia. rewrite ?(w44 x y H),?(w44 x' y' K). rewrite ?(z44 x x' y y' u H K). rewrite ?(w8 x y H),?(w8 x' y' K). rewrite ?(z8 x x' y y' u H K). reflexivity. Qed.
Lemma z60 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d60 x x' u = d60 y y' u. Proof. intros H K. unfold d60. rewrite ?H,?K by lia. rewrite ?(w8 x y H),?(w8 x' y' K). rewrite ?(z8 x x' y y' u H K). rewrite ?(w59 x y H),?(w59 x' y' K). rewrite ?(z59 x x' y y' u H K). reflexivity. Qed.
Lemma z61 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d61 x x' u = d61 y y' u. Proof. intros H K. unfold d61. rewrite ?H,?K by lia. rewrite ?(w60 x y H),?(w60 x' y' K). rewrite ?(z60 x x' y y' u H K). reflexivity. Qed.
Lemma z62 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d62 x x' u = d62 y y' u. Proof. intros H K. unfold d62. rewrite ?H,?K by lia. rewrite ?(w53 x y H),?(w53 x' y' K). rewrite ?(z53 x x' y y' u H K). rewrite ?(w61 x y H),?(w61 x' y' K). rewrite ?(z61 x x' y y' u H K). reflexivity. Qed.
Lemma z63 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d63 x x' u = d63 y y' u. Proof. intros H K. unfold d63. rewrite ?H,?K by lia. rewrite ?(w42 x y H),?(w42 x' y' K). rewrite ?(z42 x x' y y' u H K). rewrite ?(w62 x y H),?(w62 x' y' K). rewrite ?(z62 x x' y y' u H K). reflexivity. Qed.
Lemma z64 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d64 x x' u = d64 y y' u. Proof. intros H K. unfold d64. rewrite ?H,?K by lia. rewrite ?(w4 x y H),?(w4 x' y' K). rewrite ?(z4 x x' y y' u H K). rewrite ?(w28 x y H),?(w28 x' y' K). rewrite ?(z28 x x' y y' u H K). reflexivity. Qed.
Lemma z65 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d65 x x' u = d65 y y' u. Proof. intros H K. unfold d65. rewrite ?H,?K by lia. rewrite ?(w64 x y H),?(w64 x' y' K). rewrite ?(z64 x x' y y' u H K). reflexivity. Qed.
Lemma z66 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d66 x x' u = d66 y y' u. Proof. intros H K. unfold d66. rewrite ?H,?K by lia. rewrite ?(w8 x y H),?(w8 x' y' K). rewrite ?(z8 x x' y y' u H K). rewrite ?(w29 x y H),?(w29 x' y' K). rewrite ?(z29 x x' y y' u H K). reflexivity. Qed.
Lemma z67 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d67 x x' u = d67 y y' u. Proof. intros H K. unfold d67. rewrite ?H,?K by lia. rewrite ?(w9 x y H),?(w9 x' y' K). rewrite ?(z9 x x' y y' u H K). rewrite ?(w31 x y H),?(w31 x' y' K). rewrite ?(z31 x x' y y' u H K). reflexivity. Qed.
Lemma z68 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d68 x x' u = d68 y y' u. Proof. intros H K. unfold d68. rewrite ?H,?K by lia. rewrite ?(w66 x y H),?(w66 x' y' K). rewrite ?(z66 x x' y y' u H K). rewrite ?(w67 x y H),?(w67 x' y' K). rewrite ?(z67 x x' y y' u H K). reflexivity. Qed.
Lemma z69 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d69 x x' u = d69 y y' u. Proof. intros H K. unfold d69. rewrite ?H,?K by lia. rewrite ?(w65 x y H),?(w65 x' y' K). rewrite ?(z65 x x' y y' u H K). rewrite ?(w68 x y H),?(w68 x' y' K). rewrite ?(z68 x x' y y' u H K). reflexivity. Qed.
Lemma z70 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d70 x x' u = d70 y y' u. Proof. intros H K. unfold d70. rewrite ?H,?K by lia. rewrite ?(w4 x y H),?(w4 x' y' K). rewrite ?(z4 x x' y y' u H K). rewrite ?(w10 x y H),?(w10 x' y' K). rewrite ?(z10 x x' y y' u H K). reflexivity. Qed.
Lemma z71 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d71 x x' u = d71 y y' u. Proof. intros H K. unfold d71. rewrite ?H,?K by lia. rewrite ?(w70 x y H),?(w70 x' y' K). rewrite ?(z70 x x' y y' u H K). reflexivity. Qed.
Lemma z72 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d72 x x' u = d72 y y' u. Proof. intros H K. unfold d72. rewrite ?H,?K by lia. rewrite ?(w27 x y H),?(w27 x' y' K). rewrite ?(z27 x x' y y' u H K). reflexivity. Qed.
Lemma z73 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d73 x x' u = d73 y y' u. Proof. intros H K. unfold d73. rewrite ?H,?K by lia. rewrite ?(w71 x y H),?(w71 x' y' K). rewrite ?(z71 x x' y y' u H K). rewrite ?(w72 x y H),?(w72 x' y' K). rewrite ?(z72 x x' y y' u H K). reflexivity. Qed.
Lemma z74 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d74 x x' u = d74 y y' u. Proof. intros H K. unfold d74. rewrite ?H,?K by lia. rewrite ?(w25 x y H),?(w25 x' y' K). rewrite ?(z25 x x' y y' u H K). reflexivity. Qed.
Lemma z75 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d75 x x' u = d75 y y' u. Proof. intros H K. unfold d75. rewrite ?H,?K by lia. rewrite ?(w73 x y H),?(w73 x' y' K). rewrite ?(z73 x x' y y' u H K). rewrite ?(w74 x y H),?(w74 x' y' K). rewrite ?(z74 x x' y y' u H K). reflexivity. Qed.
Lemma z76 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d76 x x' u = d76 y y' u. Proof. intros H K. unfold d76. rewrite ?H,?K by lia. rewrite ?(w75 x y H),?(w75 x' y' K). rewrite ?(z75 x x' y y' u H K). reflexivity. Qed.
Lemma z77 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d77 x x' u = d77 y y' u. Proof. intros H K. unfold d77. rewrite ?H,?K by lia. rewrite ?(w76 x y H),?(w76 x' y' K). rewrite ?(z76 x x' y y' u H K). reflexivity. Qed.
Lemma z78 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d78 x x' u = d78 y y' u. Proof. intros H K. unfold d78. rewrite ?H,?K by lia. rewrite ?(w26 x y H),?(w26 x' y' K). rewrite ?(z26 x x' y y' u H K). reflexivity. Qed.
Lemma z79 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d79 x x' u = d79 y y' u. Proof. intros H K. unfold d79. rewrite ?H,?K by lia. rewrite ?(w8 x y H),?(w8 x' y' K). rewrite ?(z8 x x' y y' u H K). rewrite ?(w10 x y H),?(w10 x' y' K). rewrite ?(z10 x x' y y' u H K). reflexivity. Qed.
Lemma z80 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d80 x x' u = d80 y y' u. Proof. intros H K. unfold d80. rewrite ?H,?K by lia. rewrite ?(w79 x y H),?(w79 x' y' K). rewrite ?(z79 x x' y y' u H K). reflexivity. Qed.
Lemma z81 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d81 x x' u = d81 y y' u. Proof. intros H K. unfold d81. rewrite ?H,?K by lia. rewrite ?(w25 x y H),?(w25 x' y' K). rewrite ?(z25 x x' y y' u H K). reflexivity. Qed.
Lemma z82 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d82 x x' u = d82 y y' u. Proof. intros H K. unfold d82. rewrite ?H,?K by lia. rewrite ?(w80 x y H),?(w80 x' y' K). rewrite ?(z80 x x' y y' u H K). rewrite ?(w81 x y H),?(w81 x' y' K). rewrite ?(z81 x x' y y' u H K). reflexivity. Qed.
Lemma z83 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d83 x x' u = d83 y y' u. Proof. intros H K. unfold d83. rewrite ?H,?K by lia. rewrite ?(w78 x y H),?(w78 x' y' K). rewrite ?(z78 x x' y y' u H K). rewrite ?(w82 x y H),?(w82 x' y' K). rewrite ?(z82 x x' y y' u H K). reflexivity. Qed.
Lemma z84 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d84 x x' u = d84 y y' u. Proof. intros H K. unfold d84. rewrite ?H,?K by lia. rewrite ?(w83 x y H),?(w83 x' y' K). rewrite ?(z83 x x' y y' u H K). reflexivity. Qed.
Lemma z85 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d85 x x' u = d85 y y' u. Proof. intros H K. unfold d85. rewrite ?H,?K by lia. rewrite ?(w24 x y H),?(w24 x' y' K). rewrite ?(z24 x x' y y' u H K). reflexivity. Qed.
Lemma z86 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d86 x x' u = d86 y y' u. Proof. intros H K. unfold d86. rewrite ?H,?K by lia. rewrite ?(w23 x y H),?(w23 x' y' K). rewrite ?(z23 x x' y y' u H K). reflexivity. Qed.
Lemma z87 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d87 x x' u = d87 y y' u. Proof. intros H K. unfold d87. rewrite ?H,?K by lia. rewrite ?(w85 x y H),?(w85 x' y' K). rewrite ?(z85 x x' y y' u H K). rewrite ?(w86 x y H),?(w86 x' y' K). rewrite ?(z86 x x' y y' u H K). reflexivity. Qed.
Lemma z88 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d88 x x' u = d88 y y' u. Proof. intros H K. unfold d88. rewrite ?H,?K by lia. rewrite ?(w9 x y H),?(w9 x' y' K). rewrite ?(z9 x x' y y' u H K). rewrite ?(w10 x y H),?(w10 x' y' K). rewrite ?(z10 x x' y y' u H K). reflexivity. Qed.
Lemma z89 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d89 x x' u = d89 y y' u. Proof. intros H K. unfold d89. rewrite ?H,?K by lia. rewrite ?(w88 x y H),?(w88 x' y' K). rewrite ?(z88 x x' y y' u H K). reflexivity. Qed.
Lemma z90 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d90 x x' u = d90 y y' u. Proof. intros H K. unfold d90. rewrite ?H,?K by lia. rewrite ?(w87 x y H),?(w87 x' y' K). rewrite ?(z87 x x' y y' u H K). rewrite ?(w89 x y H),?(w89 x' y' K). rewrite ?(z89 x x' y y' u H K). reflexivity. Qed.
Lemma z91 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d91 x x' u = d91 y y' u. Proof. intros H K. unfold d91. rewrite ?H,?K by lia. rewrite ?(w90 x y H),?(w90 x' y' K). rewrite ?(z90 x x' y y' u H K). reflexivity. Qed.
Lemma z92 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d92 x x' u = d92 y y' u. Proof. intros H K. unfold d92. rewrite ?H,?K by lia. rewrite ?(w63 x y H),?(w63 x' y' K). rewrite ?(z63 x x' y y' u H K). rewrite ?(w69 x y H),?(w69 x' y' K). rewrite ?(z69 x x' y y' u H K). reflexivity. Qed.
Lemma z93 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d93 x x' u = d93 y y' u. Proof. intros H K. unfold d93. rewrite ?H,?K by lia. rewrite ?(w58 x y H),?(w58 x' y' K). rewrite ?(z58 x x' y y' u H K). rewrite ?(w92 x y H),?(w92 x' y' K). rewrite ?(z92 x x' y y' u H K). reflexivity. Qed.
Lemma z94 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d94 x x' u = d94 y y' u. Proof. intros H K. unfold d94. rewrite ?H,?K by lia. rewrite ?(w93 x y H),?(w93 x' y' K). rewrite ?(z93 x x' y y' u H K). reflexivity. Qed.
Lemma z95 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d95 x x' u = d95 y y' u. Proof. intros H K. unfold d95. rewrite ?H,?K by lia. rewrite ?(w27 x y H),?(w27 x' y' K). rewrite ?(z27 x x' y y' u H K). reflexivity. Qed.
Lemma z96 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d96 x x' u = d96 y y' u. Proof. intros H K. unfold d96. rewrite ?H,?K by lia. rewrite ?(w25 x y H),?(w25 x' y' K). rewrite ?(z25 x x' y y' u H K). reflexivity. Qed.
Lemma z97 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d97 x x' u = d97 y y' u. Proof. intros H K. unfold d97. rewrite ?H,?K by lia. rewrite ?(w95 x y H),?(w95 x' y' K). rewrite ?(z95 x x' y y' u H K). rewrite ?(w96 x y H),?(w96 x' y' K). rewrite ?(z96 x x' y y' u H K). reflexivity. Qed.
Lemma z98 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d98 x x' u = d98 y y' u. Proof. intros H K. unfold d98. rewrite ?H,?K by lia. rewrite ?(w94 x y H),?(w94 x' y' K). rewrite ?(z94 x x' y y' u H K). rewrite ?(w97 x y H),?(w97 x' y' K). rewrite ?(z97 x x' y y' u H K). reflexivity. Qed.
Lemma z99 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d99 x x' u = d99 y y' u. Proof. intros H K. unfold d99. rewrite ?H,?K by lia. rewrite ?(w98 x y H),?(w98 x' y' K). rewrite ?(z98 x x' y y' u H K). reflexivity. Qed.
Lemma z100 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d100 x x' u = d100 y y' u. Proof. intros H K. unfold d100. rewrite ?H,?K by lia. rewrite ?(w92 x y H),?(w92 x' y' K). rewrite ?(z92 x x' y y' u H K). reflexivity. Qed.
Lemma z101 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d101 x x' u = d101 y y' u. Proof. intros H K. unfold d101. rewrite ?H,?K by lia. rewrite ?(w52 x y H),?(w52 x' y' K). rewrite ?(z52 x x' y y' u H K). rewrite ?(w100 x y H),?(w100 x' y' K). rewrite ?(z100 x x' y y' u H K). reflexivity. Qed.
Lemma z102 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d102 x x' u = d102 y y' u. Proof. intros H K. unfold d102. rewrite ?H,?K by lia. rewrite ?(w101 x y H),?(w101 x' y' K). rewrite ?(z101 x x' y y' u H K). reflexivity. Qed.
Lemma z103 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d103 x x' u = d103 y y' u. Proof. intros H K. unfold d103. rewrite ?H,?K by lia. rewrite ?(w25 x y H),?(w25 x' y' K). rewrite ?(z25 x x' y y' u H K). reflexivity. Qed.
Lemma z104 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d104 x x' u = d104 y y' u. Proof. intros H K. unfold d104. rewrite ?H,?K by lia. rewrite ?(w103 x y H),?(w103 x' y' K). rewrite ?(z103 x x' y y' u H K). reflexivity. Qed.
Lemma z105 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d105 x x' u = d105 y y' u. Proof. intros H K. unfold d105. rewrite ?H,?K by lia. rewrite ?(w26 x y H),?(w26 x' y' K). rewrite ?(z26 x x' y y' u H K). reflexivity. Qed.
Lemma z106 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d106 x x' u = d106 y y' u. Proof. intros H K. unfold d106. rewrite ?H,?K by lia. rewrite ?(w104 x y H),?(w104 x' y' K). rewrite ?(z104 x x' y y' u H K). rewrite ?(w105 x y H),?(w105 x' y' K). rewrite ?(z105 x x' y y' u H K). reflexivity. Qed.
Lemma z107 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d107 x x' u = d107 y y' u. Proof. intros H K. unfold d107. rewrite ?H,?K by lia. rewrite ?(w102 x y H),?(w102 x' y' K). rewrite ?(z102 x x' y y' u H K). rewrite ?(w106 x y H),?(w106 x' y' K). rewrite ?(z106 x x' y y' u H K). reflexivity. Qed.
Lemma z108 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d108 x x' u = d108 y y' u. Proof. intros H K. unfold d108. rewrite ?H,?K by lia. rewrite ?(w107 x y H),?(w107 x' y' K). rewrite ?(z107 x x' y y' u H K). reflexivity. Qed.
Lemma z109 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d109 x x' u = d109 y y' u. Proof. intros H K. unfold d109. rewrite ?H,?K by lia. rewrite ?(w58 x y H),?(w58 x' y' K). rewrite ?(z58 x x' y y' u H K). rewrite ?(w69 x y H),?(w69 x' y' K). rewrite ?(z69 x x' y y' u H K). reflexivity. Qed.
Lemma z110 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d110 x x' u = d110 y y' u. Proof. intros H K. unfold d110. rewrite ?H,?K by lia. rewrite ?(w109 x y H),?(w109 x' y' K). rewrite ?(z109 x x' y y' u H K). reflexivity. Qed.
Lemma z111 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d111 x x' u = d111 y y' u. Proof. intros H K. unfold d111. rewrite ?H,?K by lia. rewrite ?(w52 x y H),?(w52 x' y' K). rewrite ?(z52 x x' y y' u H K). rewrite ?(w110 x y H),?(w110 x' y' K). rewrite ?(z110 x x' y y' u H K). reflexivity. Qed.
Lemma z112 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d112 x x' u = d112 y y' u. Proof. intros H K. unfold d112. rewrite ?H,?K by lia. rewrite ?(w111 x y H),?(w111 x' y' K). rewrite ?(z111 x x' y y' u H K). reflexivity. Qed.
Lemma z113 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d113 x x' u = d113 y y' u. Proof. intros H K. unfold d113. rewrite ?H,?K by lia. rewrite ?(w23 x y H),?(w23 x' y' K). rewrite ?(z23 x x' y y' u H K). reflexivity. Qed.
Lemma z114 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d114 x x' u = d114 y y' u. Proof. intros H K. unfold d114. rewrite ?H,?K by lia. rewrite ?(w24 x y H),?(w24 x' y' K). rewrite ?(z24 x x' y y' u H K). reflexivity. Qed.
Lemma z115 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d115 x x' u = d115 y y' u. Proof. intros H K. unfold d115. rewrite ?H,?K by lia. rewrite ?(w114 x y H),?(w114 x' y' K). rewrite ?(z114 x x' y y' u H K). reflexivity. Qed.
Lemma z116 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d116 x x' u = d116 y y' u. Proof. intros H K. unfold d116. rewrite ?H,?K by lia. rewrite ?(w113 x y H),?(w113 x' y' K). rewrite ?(z113 x x' y y' u H K). rewrite ?(w115 x y H),?(w115 x' y' K). rewrite ?(z115 x x' y y' u H K). reflexivity. Qed.
Lemma z117 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d117 x x' u = d117 y y' u. Proof. intros H K. unfold d117. rewrite ?H,?K by lia. rewrite ?(w112 x y H),?(w112 x' y' K). rewrite ?(z112 x x' y y' u H K). rewrite ?(w116 x y H),?(w116 x' y' K). rewrite ?(z116 x x' y y' u H K). reflexivity. Qed.
Lemma z118 x x' y y' u : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> d118 x x' u = d118 y y' u. Proof. intros H K. unfold d118. rewrite ?H,?K by lia. rewrite ?(w117 x y H),?(w117 x' y' K). rewrite ?(z117 x x' y y' u H K). reflexivity. Qed.
Definition F (x:vec) (i:nat) : R := match i with 0 => v77 x | 1 => v99 x | 2 => v84 x | 3 => v108 x | 4 => v91 x | 5 => v118 x | 6 => v119 x | 7 => v119 x | 8 => v119 x | _ => R0 end%nat.
Definition L (x x' d:vec) (i:nat) : R := match i with 0 => d77 x x' d | 1 => d99 x x' d | 2 => d84 x x' d | 3 => d108 x x' d | 4 => d91 x x' d | 5 => d118 x x' d | _ => R0 end%nat.
Ltac cas i n := match n with O => idtac | S ?m => destruct i as [|i]; [|cas i m] end.
Notation chB := (champ p_base (oo o_base)). Notation chU := (champ p_un (oo o_un)). Notation chP := (champ p_plein (oo o_plein)).
Lemma champ_base z i s : (i<9)%nat -> chB z i s = F (fun k => z k s) i. Proof. intro H. cas i 9%nat; try lia; reflexivity. Qed.
Lemma champ_un0 z i s : (i<9)%nat -> chU z i s = F (fun k => z k s) i. Proof. intro H. cas i 9%nat; try lia; reflexivity. Qed.
Lemma champ_un1 z i s : (i<6)%nat -> chU z (9+i)%nat s = L (fun k => z k false) (fun k => z k true) (fun k => z (9+k)%nat s) i. Proof. intro H. cas i 6%nat; try lia; reflexivity. Qed.
Lemma champ_plein0 z i s : (i<9)%nat -> chP z i s = F (fun k => z k s) i. Proof. intro H. cas i 9%nat; try lia; reflexivity. Qed.
Lemma champ_plein1 z j i s : (j<6)%nat -> (i<6)%nat -> chP z (9+6*j+i)%nat s = L (fun k => z k false) (fun k => z k true) (fun k => z (9+6*j+k)%nat s) i.
Proof. intros J H. cas j 6%nat; try lia; (cas i 6%nat; try lia; reflexivity). Qed.
Lemma F_L x x' i : par x x' -> F x i-F x' i = L x x' (fun k => x k-x' k) i.
Proof. intro H. cas i 9%nat; cbn [F L]. exact (f77 x x' H). exact (f99 x x' H). exact (f84 x x' H). exact (f108 x x' H). exact (f91 x x' H). exact (f118 x x' H). all: unfold v119,facR; ring. Qed.
Lemma L_plus x x' u w i : L x x' (fun k => u k+w k) i = L x x' u i+L x x' w i.
Proof. cas i 6%nat; cbn [L]; [apply p77|apply p99|apply p84|apply p108|apply p91|apply p118|ring]. Qed.
Lemma L_scal x x' a u i : L x x' (fun k => a*u k) i = a*L x x' u i.
Proof. cas i 6%nat; cbn [L]; [apply c77|apply c99|apply c84|apply c108|apply c91|apply c118|ring]. Qed.
Lemma L_ext x x' u w i : (forall k, (k<6)%nat -> u k = w k) -> L x x' u i = L x x' w i.
Proof. intro H. cas i 6%nat; cbn [L]; [now apply t77|now apply t99|now apply t84|now apply t108|now apply t91|now apply t118|reflexivity]. Qed.
Lemma F_ext x y i : (forall k, (k<9)%nat -> x k = y k) -> F x i = F y i.
Proof. intro H. cas i 9%nat; cbn [F]; [now apply w77|now apply w99|now apply w84|now apply w108|now apply w91|now apply w118|now apply w119|now apply w119|now apply w119|reflexivity]. Qed.
Lemma L_ext2 x x' y y' u i : (forall k, (k<9)%nat -> x k = y k) -> (forall k, (k<9)%nat -> x' k = y' k) -> L x x' u i = L y y' u i.
Proof. intros H K. cas i 6%nat; cbn [L]; [now apply z77|now apply z99|now apply z84|now apply z108|now apply z91|now apply z118|reflexivity]. Qed.
Lemma okB : okpb 9 p_base = true /\ length o_base = 9%nat /\ forallb (fun o => Nat.ltb o (length p_base+9)) o_base = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma okU : okpb 15 p_un = true /\ length o_un = 15%nat /\ forallb (fun o => Nat.ltb o (length p_un+15)) o_un = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma okP : okpb 45 p_plein = true /\ length o_plein = 45%nat /\ forallb (fun o => Nat.ltb o (length p_plein+45)) o_plein = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma oo_ok (p:list op) (outs:list nat) d : length outs = d -> forallb (fun o => Nat.ltb o (length p+d)) outs = true -> forall i, (i<d)%nat -> (oo outs i<length p+d)%nat.
Proof. intros Lo Oo i Hi. rewrite forallb_forall in Oo. apply Nat.ltb_lt,Oo,nth_In. lia. Qed.
End Nd.
Notation F := Nd.F. Notation L := Nd.L. Notation par := Nd.par. Notation chB := (champ p_base (oo o_base)). Notation chU := (champ p_un (oo o_un)). Notation chP := (champ p_plein (oo o_plein)).
Definition champ_base := Nd.champ_base. Definition champ_un0 := Nd.champ_un0. Definition champ_un1 := Nd.champ_un1. Definition champ_plein0 := Nd.champ_plein0. Definition champ_plein1 := Nd.champ_plein1.
Definition F_L := Nd.F_L. Definition L_plus := Nd.L_plus. Definition L_scal := Nd.L_scal. Definition L_ext := Nd.L_ext. Definition F_ext := Nd.F_ext. Definition L_ext2 := Nd.L_ext2.
Definition okB := Nd.okB. Definition okU := Nd.okU. Definition okP := Nd.okP. Definition oo_ok := Nd.oo_ok.
Ltac cas i n := match n with O => idtac | S ?m => destruct i as [|i]; [|cas i m] end.
