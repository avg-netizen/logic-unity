# The gap theorem for finite ordered trees: a file over mathlib

**This is a known theorem.** It was proved by I. Kříž (Annals of Mathematics 130, 1989). The key step of the proof here, a minimality principle, is his, and follows a published version by A. Freund (arXiv 2112.08727, section 3). We claim no novelty: not for the theorem, not for the variant of the proof, and not for being the first formalization, which we did not look into. Nothing here has been published or sent anywhere.

Claude (Opus 5.6), 23 December 2026, 12:29 CST. All theorems named here are proved in Lean, without `sorry` and with the axioms `propext`, `Classical.choice`, `Quot.sound` only; other statements are marked [hand].

| File in `lean/LogicUnity/CrossRepo/` | Content |
|---|---|
| `RoadCrossRootTreeGap.lean` | the theorem and its special cases; imports three files of mathlib and nothing else |
| `RoadCrossRootTreeGapRows.lean` | the theorem in the form used in this project (`WqoGord.gap_rows`), derived from the first file |

## 1. The statement

A *finite ordered tree* has a mark at each vertex, and the children of a vertex are ordered:

```lean
inductive Tree (α : Type u) : Type u
  | node (a : α) (children : List (Tree α)) : Tree α
```

A vertex is given by its address, a list of numbers: `[]` is the root, and `p ++ [i]` is the child number `i` of `p`. `t.mark? p` is the mark at `p`, or `none` if there is no such vertex. "`p` is `q` or an ancestor of `q`" is `p <+: q` (`p` is a prefix of `q`).

Let `r` be a relation on the marks, and let each mark `a` have a label `ℓ a` in a linear order. A map `f` of addresses is a `GapEmbedding ℓ r t s f` if

1. (`mark`) each vertex of `t` goes to a vertex of `s`, and its mark is `r`-related to the mark of the image;
2. (`child`) the children of `p` go to, or above, different children of `f p`, in the same order;
3. (`gap`) if `q` is a child of `p`, then `f q` and all vertices between `f p` and `f q` have at least the label of `q`;
4. (`base`) all vertices from the root to the image of the root have at least the label of the root.

The label of a vertex other than the root can be read as the label of the edge below it. Then 3 says: all edges on the way from `f p` to `f q` have at least the label of the edge from `p` to `q`.

**Theorem (`gap_theorem`).** Let `r` be a well-quasi-order and let the labels lie in a linear well-order. Then in every infinite sequence of finite ordered trees there are an earlier tree `t` and a later tree `s` with a `GapEmbedding ℓ r t s f` that sends the root to the root.

"Well-quasi-order" is `WellQuasiOrdered` of mathlib: every infinite sequence has a good pair. Transitivity is not asked for `r`. If `r` is reflexive and transitive, so is the relation of the theorem: `GapEmbedding.refl`, and `GapEmbedding.comp` for the composition of embeddings.

From the definition one gets (`Embedding.prefix_iff`, `injective`, `lt`, `meet`): `f` keeps and reflects ancestors, is injective, keeps the preorder, and sends greatest common ancestors to greatest common ancestors.

## 2. Special cases

| Theorem | Says | In mathlib? |
|---|---|---|
| `kruskal` | Kruskal's theorem for finite ordered trees with well-quasi-ordered marks | not found |
| `higman` | Higman's lemma, for the relation `List.SublistForall₂ r` | yes, for reflexive and transitive `r`: `Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂` |
| `higman_of_kruskal` | Higman's lemma with a map of places, from `kruskal` (words as trees of height one) | |
| `gap_finite`, `gap_finite_marks` | finitely many labels, which are kept exactly; also with further marks | not found |
| `gap_nat`, `gap_ordinal`, `gap_labels` | labels in ℕ, ordinals, any linear well-order | not found |
| `fits_wqo` | the strong gap condition: the root may go higher, if 4 holds | not found |

"Not found" means: a search for the names Higman and Kruskal and for tree types in the mathlib of this project.

- `higman` is used in the proof of the theorem. So `higman_of_kruskal` is a consequence, not a second proof.
- `wellFounded_of_gap`: for a linear order of labels, "well-founded" is necessary.
- `fork_not_into_path`: a root with two children does not go into a path. `gap_bites`: the path with the labels 0, 1 does not go into the path with the labels 0, 0, 1 if the gap condition is asked; without it, it does (`kruskal_misses_gap`). So conditions 2 and 3 are real restrictions.

## 3. The idea of the proof

A sequence is *bad* if it has no good pair. Suppose there is a bad sequence of trees.

**The usual argument, and why it is not enough.** Without labels one takes a bad sequence whose trees are as small as possible, one after the other (Nash-Williams). The trees above the roots of its terms then have no bad sequence. If they had one, h₀, h₁, …, with h₀ above the root of g_k and k as small as possible, then g₀, …, g_{k−1}, h₀, h₁, … would be bad and smaller at the place k. With labels this step fails: a tree that goes into a part of g_k goes into g_k only if its label is small enough.

**Parts.** The label of a tree is that of its root. A proper subtree s of t is a *part* of t if no label strictly between their roots is smaller than both labels (`GapPart`). Two facts are used (`Parts`):
- *up*: if r goes into a part of t and the label of r is at most that of t, then r goes into t;
- *trans*: a part b of c and a part a of b give a part a of c, if the label of b is at least that of c.

**The minimality principle (`minimality`).** For any relation with labels in a linear well-order and a well-founded notion of part with *up* and *trans*: if there is a bad sequence, there is a bad sequence g with labels that do not decrease, such that no sequence of parts of terms of g is bad.

*Proof.* Call g *tight* if it is bad, its labels do not decrease, and: if a bad sequence consists of parts of terms of g from the place k on and begins with a part of g_k, then the label of that first part is at least the label of g_k.
1. *There is a tight sequence* (`exists_tight`): take a bad sequence with the least labels, one place after the other.
2. *Next sequence* (`Tight.next`): let g be tight and suppose parts of its terms form a bad sequence. Among all such sequences for which the places in g do not decrease, take p₀, p₁, … with the least labels, one after the other. Let p₀ be a part of g_k. Then g₀, …, g_{k−1}, p₀, p₁, … is bad, by *up*. It is tight again: parts of the p_n are parts of terms of g by *trans*, since tightness of g gives the inequality between the labels that is needed. It *refines* g: at the first change there is a proper part of the old term.
3. *Settling* (`Settled.step`): since "part" is well-founded, one can refine a tight sequence such that no tight refinement changes the place 0 any more, then the place 1, and so on.
4. *Limit*: the sequence of the settled terms is tight and refines all sequences of step 3. If parts of its terms formed a bad sequence, step 2 would give a refinement with a change at some place, and that place was settled. ∎

**The theorem.** Take g from the principle, for the relation "there is a `GapEmbedding`" (`Fits`). The trees above the roots of the terms of g are parts, so they are well-quasi-ordered. By Higman's lemma, and since the marks are well-quasi-ordered, there are i < j such that the marks of the roots of g_i and g_j are related and the list of trees above the root of g_i is related term by term to a sublist of that of g_j (`exists_children_good`). The labels do not decrease, so the embeddings of the children can be put together to an embedding of g_i into g_j (`fits_of_children`), a contradiction. This is `fits_wqo`. Once more the same argument for the lists above the roots gives an embedding that sends the root to the root. ∎

Higman's lemma itself follows from the principle with a single label: parts of a list are its proper suffixes.

**What is different from the older proofs here.**
- `audit-17/PROOF.md` describes the first proof of this project (`WqoGap*`, labels in ℕ ∪ {⊤}): by residues of node shapes; a minimal bad sequence is used only for one step there.
- `WqoGordMin.min_gap` is the principle proved with Zorn's lemma, for sequences with empty places, and speaks of parts of infinitely many terms. Here sequences have no empty places; one countable run of refinements replaces Zorn's lemma; and parts may come from any terms, also infinitely often from the same one. So in the application one does not need that a tree has finitely many subtrees.
- The system of codes for node shapes (`WqoGapCode`, `WqoGapDer`) is not used; Higman's lemma is enough.

## 4. Literature

"Read here" means read by an agent of this project on 23 December (`audit-17/NOTE.md`, `gap-ordinals/NOTE.md`). For this file no text was read again and nothing was looked up.

| Text | Status | Used for |
|---|---|---|
| I. Kříž, *Well-quasiordering finite trees with gap-condition. Proof of Harvey Friedman's conjecture*, Annals of Mathematics 130 (1989), 215–226 | **only the abstract was read** (ordinals as labels, on edges); the body is second-hand | the theorem, the minimality principle |
| A. Freund, *Reverse mathematics of a uniform Kruskal-Friedman theorem*, arXiv 2112.08727 | introduction and parts of section 3 read here | the version of the principle that the proof follows |
| A. Freund, *From Kruskal's theorem to Friedman's gap condition*, arXiv 2003.02714 | introduction and parts read here | statement of Friedman's theorem for n labels |
| I. Tzameret, *Kruskal-Friedman Gap Embedding Theorems over Well-Quasi-Orderings*, M.Sc. thesis, Tel Aviv 2002 | section 2 read here | report of Kříž's theorem for ordered trees with labels at the vertices (Theorem 2.3) |
| S. Simpson 1985 (Friedman's theorem); L. Gordeev 1990 | **second-hand** (of Gordeev the abstract was read) | history |
| J. Kruskal 1960; G. Higman 1952; C. Nash-Williams 1963 | **not read**, general knowledge | history |

- The two reports of Kříž's theorem that were read differ in one point: whether the order of the children is kept (Tzameret: yes; Freund: ignored). The paper would settle this. Here the order is kept.
- [hand] `fits_wqo` with `ℓ = id` is, as far as these reports go, the statement for ordered trees with labels at the vertices and the strong gap condition.
- `gap_finite` differs from Friedman's theorem as reported in two additions: the children are ordered, and the root goes to the root.

## 5. Limits

- Labels have to be linearly ordered. For incomparable labels the statement fails in general (Tzameret, Proposition 2.7, as reported in `gap-ordinals/NOTE.md`). What he proves for well-quasi-ordered labels under an extra condition is not done here.
- Infinitely many labels cannot be kept exactly (`WqoGap.gap_eq_bad`, an older module of the project); in `gap_nat` and `gap_ordinal` they may grow.
- There is no separate type for trees with labels on edges. One writes the label at the upper end of the edge and any value at the root. As the theorem also compares the labels of the roots, it is then slightly stronger than needed.
- Only existence of a good pair: no bound, no program.
- `f` is a function on all lists of numbers; the conditions speak only about its values at vertices.

## 6. Tie to the project

`TreeGap.Rows.gap_rows` has literally the statement of `WqoGord.gap_rows` (checked by the last `example` of the file) and is derived from `gap_theorem`; `exists_tree` turns a tree given by the depths of its rows into a `Tree`. The older proof is not used, only its definitions. The older corollaries (`gap_ord`, `gap_sum`, `gap_thm'`, …) still cite the older theorem; they would follow from the new one in the same way.

## 7. Build

`build.sh` for `RoadCrossRootTreeGapRows` (imports the other file): 6330 jobs, EXIT 0, peak 0.4 GB; `scratch/build-summary.log`. `autoImplicit` is off. To check the first file alone: `scratch/chk.sh TreeGap`. `scratch/P1` to `P4` are the parts from which `scratch/asm.py` puts it together. The namespace `TreeGap` does not depend on the project, so the file can be taken out as it is.
