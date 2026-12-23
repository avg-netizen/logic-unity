import re
hdr='''import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.List.Forall2
import Mathlib.SetTheory.Ordinal.Basic
/-!
# The gap theorem for finite ordered trees

A self-contained file over mathlib. **The theorem is known**: I. Kříž, *Well-quasiordering finite trees with gap-condition. Proof of Harvey Friedman's conjecture*, Annals of Mathematics
130 (1989). The proof follows the minimality principle of Kříž in the version of A. Freund (*Reverse mathematics of a uniform Kruskal-Friedman theorem*, arXiv 2112.08727, section 3),
with changes that are described in `lanes/main/agents-2026-12-23/gap-package/README.md`. No novelty is claimed, neither for the theorem nor for its formalization.

**Statement** (`gap_theorem`). Finite ordered trees carry a mark at each vertex. The marks are well-quasi-ordered by `r`, and each mark `a` has a label `ℓ a` in a linear well-order. Then in
every infinite sequence of trees there are an earlier tree `t` and a later tree `s` with a map `f` of the vertices of `t` to those of `s` such that
* the root goes to the root, and the mark of `p` is `r`-related to the mark of `f p`;
* different children of `p` go above different children of `f p`, in the same order;
* **gap condition**: if `q` is a child of `p`, all vertices after `f p` on the way to `f q`, and `f q` itself, have at least the label of `q`.

`WellQuasiOrdered r` is mathlib's notion: every infinite sequence has a good pair. It does not ask that `r` is transitive.

**Contents.**
1. Sequences: Ramsey's argument (`exists_good_subseq`), least choices one after the other (`exists_least_bad`).
2. **The minimality principle** (`minimality`), for any relation with labels and parts.
3. Higman's lemma (`higman`), from the principle.
4. Trees (`Tree`), vertices as addresses (`Tree.mark?`), embeddings (`Embedding`, `GapEmbedding`) and what they keep: ancestors in both directions, preorder, greatest common ancestors
   (`Embedding.prefix_iff`, `lt`, `meet`). They can be composed (`GapEmbedding.comp`).
5. The theorem: `fits_wqo` (strong gap condition, the root may go higher) and **`gap_theorem`** (root to root).
6. Special cases: `kruskal`, `higman_of_kruskal`, `gap_finite` (finitely many labels, which are kept), `gap_nat`, `gap_ordinal`; a linear order of labels has to be a well-order
   (`wellFounded_of_gap`); the conditions are not empty (`fork_not_into_path`, `gap_bites`).
-/
set_option autoImplicit false
universe u v
'''
out=hdr
for n in '1234':
    s=open(f'P{n}.lean').read()
    s=re.sub(r'^import .*\n','',s,flags=re.M)
    s=re.sub(r'^set_option autoImplicit false\n','',s,flags=re.M); s=re.sub(r'^universe u v\n','',s,flags=re.M)
    s=re.sub(r'^#print axioms.*\n','',s,flags=re.M)
    a=s.index('namespace TreeGap\n')+len('namespace TreeGap\n'); b=s.rindex('end TreeGap')
    s=s[a:b]
    if n=='1': out+='namespace TreeGap\n'
    if n in '34':
        s=s.replace('open Tree\n','',1).replace('variable {α : Type u} {Λ : Type v}\n','',1)
    out+=s.rstrip('\n')+'\n'
    if n!='4': out+='\n'
out+='end TreeGap\n\n'+''.join(f'#print axioms TreeGap.{x}\n' for x in ['minimality','gap_theorem','kruskal','higman_of_kruskal','gap_finite','gap_finite_marks','gap_ordinal'])
out=out.replace('theorem _root_.WellQuasiOrdered.and_comap','theorem wqo_and_comap').replace('hr.and_comap','wqo_and_comap hr').replace('((Finite.wellQuasiOrdered Eq).and_comap hr','(wqo_and_comap (Finite.wellQuasiOrdered Eq) hr')
open('TreeGap.lean','w').write(out)
