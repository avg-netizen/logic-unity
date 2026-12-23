# A proof in words of the gap theorem for finite ordered trees with edge labels in ω ∪ {⊤}

Audit 17, 23 December 2026. The proof is that of `RoadCrossRootWqoGap{Seq,Code,Der,Nest,Top,Map}` (commit d3d55ff); the Lean name of each step is in brackets. The statement is a case of published theorems (see `NOTE.md`, part 3). Remarks on where the words do less than Lean are marked **(!)**.

**Theorem [`gap_thm`].** Let t₀, t₁, … be finite ordered trees whose edges carry labels in ℕ ∪ {⊤}. Then there are i < j and a map f from the vertices of tᵢ to those of tⱼ that is strictly increasing in preorder, sends the root to the root and the parent of each v to a proper ancestor of f(v), such that all edges between the images of the parent of v and of v have at least the label of the edge below v.

## 0. Good pairs

A relation ≤ is *wqo on P* if every infinite sequence in P has i < j with xᵢ ≤ xⱼ [`WqOn`, `Wq`]. Nothing else is asked of ≤, not even transitivity. By Ramsey's argument there is then a subsequence with xᵢ ≤ xⱼ for all i < j [`WqOn.hom`]. So finite unions and products of wqo's are wqo [`WqOn.union`, `WqOn.list`, `WqOn.prod`].

*Residues* [`Bar`, `WqOn.bar`]. If ≤ is wqo on P, a property of sets holds for P as soon as it passes from all sets P_x = {y ∈ P : x ≰ y}, x ∈ P, to P, for every P. Otherwise it fails for P, then for some P_x, then for some (P_x)_x′, …, and x, x′, … has no good pair. This is called induction on P.

*Minimal bad sequence* [`min_bad`]. If ≤ is not wqo on P and the elements have sizes in ℕ, there is a sequence (f_k) in P without good pair such that ≤ is wqo on the set of those a ∈ P for which there is a k with size a < size f_k and: f_i ≤ a implies f_i ≤ f_k, for all i. (Choose f₀, f₁, … of least size one after another. In a sequence of such a's without good pair take the term with the least k and start there. This could be put after f₀, …, f_{k−1}, against the choice of f_k.)

## 1. Shapes of nodes

A *code* is built from constants (a set P with a relation) and one symbol "hole" by sums, products, finite lists, and "forest" (`top`) [`Code`]. An element of e(Z) is an element of the shape e with an element of Z in each hole [`Ob`, `its`]; "forest" means finite ordered forests with inner vertices and with leaves that carry elements of Z [`Fo`]. A relation on Z gives one on e(Z) [`rel`]: lists by Higman's rule, forests by maps that are increasing in preorder, send leaves to leaves, inner vertices to inner vertices, and parents to proper ancestors [`FoR`, given by rules].

**Lemma 1 (residue)** [`der`, `bk`; `der_cover`, `der_rel`, `bk_its`]. Let K be an element of e, Y a set with a relation, i : Y → Z monotone, and call some elements of Z *full*. There is a code e_K = e_K(Y) and a monotone map from e_K(Z) to e(Z) which creates no holes that were not there: every hole of a is a hole of its image. If G ∈ e(Z) has all its holes that are not full in i(Y), then either G is in the image of this map, or K goes into G so that every hole of K goes to a full hole.

*Proof*, by induction on e. For a constant P take P_K. For a hole take the constant Y. For a sum take the residue in the summand of K. For a × b and K = (k,k′) take (a_k × b) + (a × b_k′). For lists and K = [k₁,…,k_m]: either all entries of G are in a_{k₁}, or there is a first entry that takes up k₁; after it stands a list that does not take up [k₂,…,k_m] [`derl_cover`].
For forests let w be the word of K: its vertices in preorder, 0 for a leaf and 1 for an inner vertex [`flat`]. Say that G *takes up* w if every forest with this word goes into G with all leaves at full leaves. We describe the G that do not take up w [`word`, `word_cover`]. For the empty word there is none. For w = 1w′: if a tree of G with an inner root had above it a forest that takes up w′, then G would take up w, because everything after the first vertex may go above the image of this vertex (only the order and the ancestors are to be kept). So G is a list of leaves and of inner vertices with forests that do not take up w′. For w = 0w′: if G has no full leaf, G is a forest with leaves in Y, and this set is one constant. Otherwise take the first full leaf z. At each level of the path to z, what stands left of the path has its leaves in Y, and what stands right of it does not take up w′; so G is a list of pairs (left, right), one for each vertex on the path, and a last triple (left, z, right). ∎

**(!)** The word forgets the depths, so the residue is a cover and not exact: it may contain elements above K (`scratch/Gaps.lean`, `der_not_exact`). Only the cover is used.

A code is *good* if all its residues e_K(Y) with Y wqo are good (inductive definition) [`Good`].

**Lemma 2.** All codes whose constants are wqo are good.
*Proof.* Constants: induction on P [`good_const`]. Hole: its residue is a constant [`good_hole`]. Sum: induction on both parts [`good_sum`]. Product: the residue is a sum of two products in each of which one factor is a residue [`good_prod`]. List: the residue is made from residues of a, from a itself and, for a shorter K, from a residue again by sums, products and lists; induction on a, then on the length of K [`good_list`]. Forest: by Lemma 1 the residue is made from the hole and the constant "forests with leaves in Y" [`good_word`, `good_top`]. That this constant is wqo for Y wqo is Kruskal's theorem; it follows from Theorem A for the code list(hole), which is good without this last case [`fo_wq`, `good_top'`]. So there is no circle. ∎

**Lemma 3** [`good_wq`]. If e is good and Z is wqo, then e(Z) is wqo.
*Proof*, by induction on "good". Let f₀, f₁, … be without good pair and K = f₀. Call z full if k ≤ z for all holes k of K, and let Y be the set of the z that are not full. K does not go into f_n, n ≥ 1, so by Lemma 1 f₁, f₂, … come from e_K(Z), which is wqo by induction. As the map is monotone, there is a good pair. ∎

## 2. Trees with finite labels

Fix a code e and a set R of leaves with a relation. A *tree* T has a node, an element of e; each hole holds a leaf r ∈ R or a pair (l,T′), a label l ∈ ℕ and a smaller tree T′. Define together [`IR`, `Sys`]
- r → r′ for leaves if r ≤ r′; (l,T) → (l′,T′) if l ≤ l′ and T ≤ T′;
- x → (l′,T′) if x → z for a hole z of the node of T′, and, if x is a pair, its label is at most l′;
- T ≤ T′ if the node of T is ≤ the node of T′ in the code, with → for the holes.

(In Lean T ≤ T′ may be any relation that contains the one given by these rules; this is the same theorem.) Write T ⇒_M w if w is reached from T by going into holes with labels ≥ M, in 0 or more steps [`Rch`]. By the second rule: **(a)** if T ⇒_c w and S ≤ w, then (c,S) → (c′,T) for every c′ ≥ c [`Rch.ir`]; **(b)** if a leaf r′ ≥ r stands somewhere in T, then r → (c,T) for every c [`Has.ir`].

**Theorem A** [`nest`]. If e is good and R is wqo, then ≤ is wqo on the trees.

*Proof.* Induction on "e is good", then on R by residues. So we may use: **(H1)** the theorem for each residue e_K(Y), Y wqo, with any wqo leaves; **(H2)** the theorem for e with leaves in R_r, r ∈ R.

For a tree S, a number M and a set L of pairs let D_M(S,L) be the set of the trees T such that T ⇒_M w implies that S ≰ w and that all pairs (c,T′) with c < M in the node of w are in L [`Dm`]. If T is in this set and T ⇒_M w, then so is w.

**Step 1** [`avoid_top`]. *If all labels in S are ≤ M and → is wqo on L, then D = D_M(S,L) is wqo.* Induction on the size of S.
Read T ∈ D as follows. A hole with a pair (l,T′), l ≥ M, stays a hole; then T′ ∈ D. What stands in the other holes, leaves and pairs of L with label < M, becomes a new kind of leaf. These form a set R′, wqo under → as a union of two.
Call a pair (l,T′), l ≥ M, T′ ∈ D, *full* if k → (l,T′) for all k in the holes of the node of S. Let Y be the set R′ together with the pairs that are not full, ordered by l ≤ l′ and T ≤ T′.
*Y is wqo.* It is enough to treat, for each of the finitely many k, the pairs with k ↛ (l,T′). If k is a leaf r, then by (b) no leaf of T′ is ≥ r; the trees with leaves in R_r are wqo by (H2) [`Nst.part`]. If k = (l₀,S₀), then T′ ∈ D_M(S₀,L): were S₀ ≤ w for some T′ ⇒_M w, then k → (l,T′) by (a), as l₀ ≤ M ≤ l. S₀ is smaller than S, so this set is wqo by induction. In both cases take the product with ℕ.
Now apply Lemma 1 to K = node of S. For T ∈ D the second case would give S ≤ T, against T ∈ D. So the nodes of all T ∈ D come from e_K(Y), and the T ∈ D are trees of the shape e_K(Y) with leaves in R′. By (H1) they are wqo for the relation ≤′ of these new trees. It remains to see that ≤′ implies ≤. The map of Lemma 1 is monotone and its holes are holes of the node of T. One point is new: an element of R′ may be a pair (c,T″) which as a leaf went deeper into a tree without a condition on labels. But c < M, and all labels passed are ≥ M, so the condition holds. ∎

**Step 2** [`avoid_down`]. *For every S, every b and every L on which → is wqo, D_b(S,L) is wqo.* Let M be the maximum of b and the labels in S. For M it is Step 1; we go from b+1 to b, for all L together.
Let D = D_b(S,L), and write T ⊑ T′ if T ≤ w for some w with T′ ⇒_b w. If ⊑ is wqo on a set B, then → is wqo on L ∪ {(b,T) : T ∈ B}, by (a).
*⊑ is wqo on D.* If not, take a minimal bad sequence (f_k) for ⊑ in D and the set B of smaller elements from part 0. Let L′ = L ∪ {(b,T) : T ∈ B}. Then f_k ∈ D_{b+1}(S,L′): if f_k ⇒_{b+1} w and (c,a) stands in the node of w with c ≤ b, then for c < b it is in L because f_k ∈ D. For c = b we have a ∈ D, a is smaller than f_k, and f_i ⊑ a implies f_i ⊑ f_k because f_k ⇒_b a; so a ∈ B. By the case b+1 there are i < j with f_i ≤ f_j, so f_i ⊑ f_j, a contradiction.
Now take B = D: the same argument gives D ⊆ D_{b+1}(S, L ∪ {(b,T) : T ∈ D}), which is wqo by the case b+1. ∎

**Step 3** [in `nest`: `pr`, `pw`]. *→ is wqo on all pairs (l,T).* It is enough to treat sequences (l_k,T_k) with l₀ ≤ l_k for all k (pass to a subsequence with increasing labels). Induction on n = l₀. By induction → is wqo on L = {(c,T) : c < n}. Suppose there is no good pair. If T_k ⇒_n w and T₀ ≤ w for a k ≥ 1, then (n,T₀) → (l_k,T_k) by (a), a good pair. So T_k ∈ D_n(T₀,L) for all k ≥ 1; by Step 2 and the product with ℕ there is a good pair, a contradiction.

**Step 4.** The leaves are wqo and the pairs are wqo, so the contents of holes are wqo. By Lemma 3 the nodes are wqo, and this is ≤ on trees. ∎

## 3. The theorem

Take the code "forest" and no leaves. A finite ordered forest with edge labels in ℕ ∪ {⊤} is a tree in the sense of part 2: its node is the part that is reached from below by edges ⊤ only; an edge with a finite label l and what stands above it is a hole with a pair (l,T′) [`Tr`, `toF`, `unF_toF`]. "Forest" is good by Lemma 2, so by Theorem A there are i < j with Fᵢ ≤ Fⱼ. It remains to read this as a map.

*From ≤ to rules* [`gp_wq`]. The rules for F ⊑ G [`Gp`]: the empty forest goes into each; if F = F₁F₂, F₁ goes into the forest above the first root of G and F₂ into the rest, then F goes into G, if the labels at the roots of F₁ are at most the label l′ of the first edge of G [`split`]; if the first tree of F has label l ≤ l′, it may go root to root to the first tree of G, and some of the trees after it may go above this root as well, if their labels are at most l′ [`chain`]. The relation → of part 2 follows the same paths: inside a node all edges are ⊤ and give no condition; at a hole the condition is that of →. So Fᵢ ≤ Fⱼ implies Fᵢ ⊑ Fⱼ.

*From rules to maps* [`gp_map`]. By induction on the rules one gets f with: increasing in preorder; the parent of v goes to a proper ancestor of f(v); all edges between them have at least the label of v; for v at a root of the forest all edges from the ground up to f(v) have at least the label of v. In `split` and `chain` the new edge at the bottom is allowed because of the condition on the labels at the roots. **(!)** Lean codes a forest by the list of the depths of its vertices [`Enc`, `enc_ex`], and most of `gp_map` is about indices in such lists. The words above do not replace that; they are enough if forests and vertices are taken as they are.

A tree with a root is the forest above the root; send the root to the root. The condition for the vertices at the ground is the condition for the children of the root. ∎ [`gap_thm`]

**Branches kept apart** [`gs_wq`]. With the code list(hole) and labels in ℕ, the relation of lists sends different trees of a forest to different trees, in order. So for labels in ℕ different children of v go above different children of f(v). The library has this for rules [`Gs`]; the passage to maps that keep greatest common ancestors is in `scratch/Gaps.lean` (`em_map`, `gs_maps`). For labels with ⊤ this proof does not give it, because the order of the code "forest" does not keep branches apart.

**Where the finiteness of labels is used.** Step 1 needs a number M above all labels of S that can be reached from b in finitely many steps downwards, and Step 3 is an induction on ℕ.
