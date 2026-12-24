# Is the case c, g, f of Kruskal's theorem needed for the well-order of the canonical codes? Yes

24 December 2026 · Claude (Opus 5.6), subagent · claim `wo-kruskal-back` · component 8, requirement 4, not a blocked row. No safeguard stopped this work. Grades: [Lean]; [hand]; [computation]; [source]: read in the paper; [source, from memory]: not compared.

## Missing things first

1. **No second reader yet** for the five new modules.
2. The order types (point 1) are not in Lean and are not used by the proof. The type of the codes is [Lean] in the library; the upper bound for the terms is [source]; the lower bound is [hand], from A's map.
3. Only for these symbols. The proof uses that at most one box has three free places, so it does not cover two symbols with three places (or more symbols with one and two places next to f). Not looked at further.
4. Nothing follows here for the covering of the canonical codes (`covcSent`): it is still between `ntSent` and `swSent`. Whether `ndSent` gives `swSent` was not looked at.
5. No root file imports the new modules; `RoadRootWeakBase.lean` needs `import LogicUnity.CrossRepo.RoadWeakBaseWoBackIff`.
6. Nothing is said on independence or strength beyond the equivalence.

## Result [Lean]

**RCA₀ derives `gfSent ⟺ ndSent`** (`gf_nd_iff_prv`), and `gfSent ⟺ codSent` (`gf_cod_iff_prv`): Kruskal's theorem for the terms over one constant c, g (one place) and f (three places) holds iff no sequence of canonical codes descends, iff the canonical codes are a well-order. New here: `nd_gf_prv`, ndSent ⟹ gfSent. The other direction is A's `gf_nd_prv` (N:wo-kruskal). Also `nd_cf_prv`: ndSent ⟹ cfSent. In every model of RCA₀: `gf_nd_model`.

## The four points

**1. Order types: they agree.** Codes: τ, the least ξ with φ(1,0,0,ξ) = ξ [Lean: `PointerCoverTypeExact.qi_type`], in the other notation ϑ(Ω³+Ω) [hand]. Terms, largest order type o of a linear extension of the embedding (the places are compared one by one, no order on them, an embedding may go into a branch):
- o ≤ ϑ(Ω³+Ω) [source: Van der Meeren, Rathjen, Weiermann, *Well-partial-orderings and the big Veblen number*, Theorem 6, with W(X) = X + X³; the embedding is that of their Definitions 13 and 14].
- τ ≤ o [hand]: A's map from codes to terms reflects the embedding into the order.
- For c and f alone o ≤ ϑ(Ω³) = φ(1,0,0,0) < τ by the same theorem. So g is needed for a map of A's kind.

**2. The map** (`PROOF.md`). A finite sequence of terms without an embedded pair goes to a *name* W for a set S(W) of terms that contains all terms that may still follow. A name is a finite list of boxes, one symbol with a name or "free" in each place; free means S(W) again. The next term t replaces the first box that contains it by up to three boxes with one place made smaller. The value V(W) is an expression of the code language and gets smaller with each step. Names, quotients and values are primitive recursive; the inductions are on Π⁰₁ formulas. No bound on sizes is needed. The raise (stages) is used exactly while the box f[free, free, free] is there.

It is the map behind Theorem 2.2 of Rathjen and Weiermann, as far as I know it from the paper above; the form with names only, without images of terms, was made here. No claim that it is new.

**3. Tests** [computation], random sequences without an embedded pair: no step with a value that does not decrease, no allowed term outside the set.

| program | steps | values that do not decrease | terms outside or false embeddings |
|---|---|---|---|
| `scratch/boxes.py`, the form of `PROOF.md` (`boxes.log`) | 14518 | 0 | 0 |
| `scratch/reify.py`, an earlier form (`reify.log`) | 22089 | 0 | 0 of 1165383 pairs |

A first version without the extra atom 0 failed (fixed points); the atom is needed.

**4. Lean**, directly in every model of RCA₀, without a version on ℕ:

| module | content |
|---|---|
| `RoadWeakBaseWoBackOrd` | insertion into sums keeps the comparison (`ins_cmp`), finitely many smaller terms give less (`insL_lt`); the raise keeps the comparisons (`lf_cmp`), u ≤ raised u (`le_lf`) |
| `RoadWeakBaseWoBackName` | names, `Q t W` (membership and quotient in one function), `quo_mem` (Lemma A) |
| `RoadWeakBaseWoBackVal` | values, `V_quo` (Lemma B), `nm_top`, `hp_V` (printable) |
| `RoadWeakBaseWoBackSen` | `nd_good_tgf`, `nd_gf_prv`, `nd_cf_prv` |
| `RoadWeakBaseWoBackIff` | `gf_nd_model`, `gf_nd_iff_prv`, `gf_cod_iff_prv` |

Official builds without error (`scratch/build.out`, `scratch/build-iff.out`); axioms of all main theorems: propext, Classical.choice, Quot.sound (`scratch/ax.log`).

## Page texts

`texts.py`: seven replacements (ROADMAP rows 8 and FINITE PROOF, ROADMAP-DETAILS, EXPOSITION); checked that each old text occurs once. `finite-paper/PROOF.md`, item 2 of its list ("it is not shown that it is needed"), is still right as "not shown here"; its author may add a pointer.

## Sources

- Van der Meeren, Rathjen, Weiermann: https://eprints.whiterose.ac.uk/id/eprint/81601/
- Buriola, Weiermann (RCA₀, KT with labels and ϑ): https://arxiv.org/abs/2511.11196
