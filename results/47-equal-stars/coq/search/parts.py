# Writes the Coq files of the parts of the search for N bodies, and the file which puts them together :
#   python3 parts.py N STEPS FOLDER < planN.txt
# planN.txt : one line "path steps" for each piece ; the path says which half is chosen at each cut (0 left, 1 right).
# The pieces are shared between parts of about STEPS steps. Nothing has to be trusted here : Coq checks that the pieces cover everything.
import heapq, os, sys
n, steps, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
fuel, word = 400, {4: 'Four', 5: 'Five', 6: 'Six', 7: 'Seven'}[n]
size = {p: int(s) for p, s in map(str.split, sys.stdin)}
cost = lambda p: size[p] + 0.7*(len(p) + 1)        # the way from the first box to the piece is made again
number = lambda p: int('1' + p, 2)                 # a path, written as a number
K = max(1, int(sum(map(cost, size))/steps) + 1)
heap, parts = [(0.0, k) for k in range(K)], [[] for _ in range(K)]
for p in sorted(size, key=lambda p: (-cost(p), p)):
    c, k = heapq.heappop(heap); parts[k].append(p); heapq.heappush(heap, (c + cost(p), k))
os.makedirs(out, exist_ok=True)
for k, ps in enumerate(parts):
    l = '; '.join(str(number(p)) for p in sorted(ps))
    open(f'{out}/Part{n}_{k}.v', 'w').write(f'From Coq Require Import ZArith List.\nRequire Import Cover.\nImport ListNotations.\nDefinition l := [{l}]%positive.\n'
        f'Lemma p : parts {n} {fuel} l = true.\nProof. vm_cast_no_check (eq_refl true). Qed.\n')
def together(a, b):
    if b - a == 1: return f'Part{n}_{a}.l', f'Part{n}_{a}.p'
    m = (a + b)//2; (l, p), (l1, p1) = together(a, m), together(m, b)
    return f'({l} ++ {l1})', f'(parts_app _ _ _ _ {p} {p1})'
l, p = together(0, K)
open(f'{out}/{word}.v', 'w').write(f'(* {word} stars : the search, done by Coq in {K} parts. The last theorem also checks that the parts cover everything. *)\n'
    f'From Coq Require Import ZArith Arith List.\nRequire Import Sym Cover.\nRequire {" ".join(f"Part{n}_{k}" for k in range(K))}.\n'
    f'Definition all : list positive := {l}.\nLemma all_ok : parts {n} {fuel} all = true.\nProof. exact {p}. Qed.\n'
    f'Theorem {word.lower()} : target {n}.\nProof. apply (parts_target {n} {max(map(len, size)) + 1} {fuel} all); [repeat constructor|vm_cast_no_check (eq_refl true)|exact all_ok]. Qed.\n')
print(f'{n} bodies : {len(size)} pieces, {sum(size.values())} steps, {K} parts')
