# names-order-type: the order of the names over X, for one measure with order, sums and marks

23 December 2026, Claude lane (Opus 5.6). Why: ROADMAP asks of a finished level "strength bounds from both sides". Grades: [Lean] is in a library module, [hand] is argued here only, [source] is quoted from a paper.
Not in it: moving maps, functions F, existence of measures, consistency strength.

**Answer.** The names over a linear order X form an order N(X) that needs neither θ nor a measure. It is ω^((⊥ + X) × ω^ω). For a well-order X its type is ω^(ω^ω·(1 + type X)). [Lean]
It lies between ω^X and ω^(ω^(ω + X)), by primitive recursive maps, for every linear order X. [Lean] So "for every X, if X is a well-order, so is N(X)" is equivalent to the same principle for ω^X, which over RCA₀ is
equivalent to ACA₀. [source + hand]

| Module (`lean/LogicUnity/CrossRepo/RoadCrossRootMainMeasOt…`) | Content |
|---|---|
| `Pow` | `Pw A` = ω^A as nonincreasing lists; order types by explicit values (`Onto`), `type_pw` |
| `Name` | `Nor X` = N(X), `Nor.iso`, `Nor.iter`, `fin_iter`, `type_nor`, `One X`, `type_one`, `wf_iff`, `fix_iff` |
| `Prog` | `down`, `up`, their programs, `principle_iff`, `one_iff` |

## 1. Weak points, first

- **This measures the notation, not stage 3.** Nothing is said about how strong a theory must be to prove that patterns have least copies, that comparison is right, or recovery.
- **The iterates add nothing to the order.** For every θ and every linear order X the points of the iterate along X are N(X), by the map that keeps the names (`Nor.iter`); different θ give the same order (`iter_same`). That N(X) is a
  well-order for a well-order X is proved from ordinals alone.
- **The equivalence with ACA₀ is not a theorem of ours and not in Lean.** Lean has no RCA₀ here. The step from the Lean theorems to RCA₀ is [hand] (section 5). "Without using well-foundedness" is visible in the statements (they hold
  for all linear orders) and in the proofs (inductions on lists), but Lean does not certify the base theory: the axioms of the modules are the usual three.
- **I read the principle in two recent papers, not in Girard or Hirst.** Hirst's text may define ω^X in another way.
- The order is small: with X below ε₀ all types stay below ε₀ (section 3).

## 2. The order N(X) [Lean]

A name is a finite list of terms (o, l): o is a seed i ∈ X or "no seed", l a finite list of numbers. It is normal if the numbers in each l do not increase and the terms do not increase (`Norm`; the same as `nrm L = L`, `nor_iff`). The order is the
comparison already computed, `ltG nlt` (`nor_lt`), which is `cmp` (`cmp_nor`). It is a linear order for every linear order X.

- `Nor.iso`: N(X) ≅ ω^((⊥ + X) ×ₗ ω^ℕ). On codes only brackets change. Here ω^A is the set of finite nonincreasing lists over A in the lexicographic order, as in the source.
- `Nor.iter`: N(X) ≅ the iterate along X, for all regular θ > ℵ₀ and all linear orders X. `fin_iter`: the points of the level `fin` are the same points.

## 3. Order types [Lean]

For a well-order X with type α:

| Names | Type | |
|---|---|---|
| order, sums, marks (also `fin`) | ω^(ω^ω·(1+α)) | `type_nor`; for the iterates themselves `type_iter` |
| the same, X = ∅ | ω^(ω^ω) | `type_nor_zero` |
| the same, X = ℕ | ω^(ω^(ω+1)) | `type_nor_nat` |
| order alone | ω^ω·(1+α) | `type_one` |

- `one_iter`: for order alone, the names are the points *without parameters* of the iterate; that iterate also contains the ordinals below θ as constants, so there the points depend on θ.
- `wf_iff`: **for every linear order X, N(X) is a well-order iff X is.** If X is not a well-order, only this and the order types fail; the isomorphisms and embeddings hold.
- `fix_iff`: the type of N(X) equals the type of X iff that is an epsilon number. `nor_lt_eps`: below an epsilon number it stays below.

## 4. The two embeddings [Lean]

| Map | On codes | |
|---|---|---|
| `down` : ω^X → N(X) | i₁ ≥ … ≥ iₙ goes to the terms (iⱼ, []) | X' = X |
| `up` : N(X) → ω^(ω^(ℕ + X)) | (i, [k₁,…,kₘ]) goes to the list i, k₁, …, kₘ, with i above all numbers | X' = ℕ + X |

- They are the same functions on lists for all X and do not look at the order. They are primitive recursive (`downC_primrec`, `upC_primrec`; `up_val`: `up` is this program). They keep the order for **every** linear order X.
- `norm_primrec`, `lt_primrec`: N(X) and its order are primitive recursive if the order of X is.
- `principle_iff`: let W be any property of linear orders that passes to suborders and from X to ℕ + X. Then (for all X, W(X) → W(N(X))) iff (for all X, W(X) → W(ω^X)). This is the comparison of the two principles without
  using what a well-order is.
- `one_iff`: for order alone, and W that also passes to products and holds for ℕ, the principle is the single statement W(ω^ℕ).

## 5. The published principle [source + hand]

[source] "An old result of Girard [8] (see also [11] for a proof) shows that ACA₀ is equivalent to the well-ordering principle WOP(X → ω^X), where ω^X is the set {(x₀, …, x_k) : …} endowed with the lexicographic ordering" (Carlucci, Mainardi, Zdanowski,
*Reductions of well-ordering principles to combinatorial theorems*, arXiv:2401.04451v1, introduction; [11] is Hirst, APAL 66, 1994). Their section 2 says that ω^X consists of the finite strings x₀ ≥ x₁ ≥ …; this is `Pw X`. Also: "Over RCA₀, ACA₀ is equivalent to
WOP(λX.ω^X)" (Buriola, Weiermann, arXiv:2511.11196v2, Theorem 5.1, credited to Girard; Theorem 5.9 credits Girard, Hirst, Simpson). The same paper, Theorem 5.2: over RCA₀, ACA₀⁺ is equivalent to WOP(λX.ε_X) (Afshari and Rathjen; Marcone and Montalbán).
Both texts are in `projects/inverse/logic-lineages/collected-papers/text/`.

[hand] So **over RCA₀, "for every X, if X is a well-order, so is N(X)" is equivalent to ACA₀**:
- From N to ACA₀: a descending sequence in ω^X is moved by `down` to one in N(X), by primitive recursion in the sequence. So the principle for N gives the one for ω^X.
- From ACA₀ to N: if X is a well-order, so is ℕ + X (a sequence that once enters ℕ stays there). Apply the principle for ω^X twice, then `up`.

The principle for ε_X is not needed: N(X) embeds into two powers of ω.
For order alone the principle is the one statement that ω^ω is a well-order (`one_iff` as a guide; that products of well-orders are well-orders in RCA₀ is an easy [hand] step: the first components can drop only finitely often).

**What is missing for a full proof over RCA₀.** (a) That `ltG nlt` is a linear order on normal names and that `down` and `up` keep it, written out in RCA₀. In Lean these are inductions on the length of lists, and for given names each claim speaks only
about finite lists and finitely many comparisons in X, so I expect no difficulty; it is not written out. The definition by `Norm` should be used, not `nrm L = L`, since the proof of `nor_iff` uses ordinals. (b) A look at the originals for their ω^X.

## 6. What this measures and what not

- It measures **the calculus of names** for one measure with order, sums and marks: from above (`up`) and from below (`down`), with the same principle on both sides.
- It does **not** measure the existence of a normal measure, the existence or well-foundedness of iterates along longer orders in inner models, or the theorems on patterns.
- For this calculus the iterates are a representation of an order that can be written down at once. What they add is not in the order: which functions and maps the points carry, and the theorems on copies and recovery.
- For the ROADMAP this means: the bounds from both sides exist for the calculus and are low. As a sign of strength for stage 3 they should not be counted.

## 7. Checks

Official build of the three modules: 4039 jobs, EXIT 0. `#print axioms` for 83 declarations: at most `propext`, `Classical.choice`, `Quot.sound` (`scratch/Ax.lean`, `Ax.log`). No `sorry`, no `native_decide`, no new axiom. No existing module is changed.
Not audited by another agent.

## 8. Suggested text for ROADMAP (stage 3, strength bounds)

> For the calculus with order, sums and marks the bounds from both sides are there, and low [Lean, not audited] (`agents-2026-12-23/names-order-type/NOTE.md`): the names over a linear order X are the order ω^((⊥+X)×ω^ω), without θ and without a measure; the points of every
> iterate along X are this order (`Nor.iter`). For a well-order X its type is ω^(ω^ω·(1+type X)) (`type_nor`). Primitive recursive maps embed ω^X into it and it into ω^(ω^(ω+X)), for every linear order X (`down`, `up`, `principle_iff`). So "N(X) is a well-order for every
> well-order X" is equivalent to ACA₀ over RCA₀ [source: Girard, Hirst, quoted from later papers; + hand]. This measures the notation only: not a normal measure, not well-founded iterates, not the theorems on least copies and recovery.
