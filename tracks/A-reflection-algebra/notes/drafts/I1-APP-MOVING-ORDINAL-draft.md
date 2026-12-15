# Draft: ordinal transfer for the same-cap block (A-R1068 follow-up)

2026-12-15 · Claude subagent (Lean), Component 4 / Candidate A, moving-embedding gap.
Lean: `lean/LogicUnity/CrossRepo/AppMovingOrdinalTransfer.lean`,
`AppMovingOrdinalLaverSteel.lean`, `AppMovingOrdinalLimit.lean` (new files only).
Built with `lake build` on these three modules (3,677 jobs). Every printed declaration uses only
`propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, `native_decide` or `decide`.
No existing file was edited.

## Outcome

The transfer theorem is proved in three forms of increasing specificity. Each form ends in
`SameCapBlock H`, and under total Laver F in `∀ P, Valid P → Ranked P`. The first form is
**exactly equivalent** to `SameCapBlock`, so it is the minimal hypothesis. The third form
reduces the block to one property, the Laver–Steel property at the caps of a single limit
structure. That structure is the ω-th iterate of `u₂` conjectured in A-R1067. No reason was
found that an ordinal map cannot be monotone. The equivalence shows that no such reason can
exist independently of the block itself.

## 1. Minimal form: `OrdinalDepthRealization`  [PROVED]

Fields: a preorder `β` (the ordinals of `V_λ`), stage maps `T n : β → β` (the action of
`t_n = u_{n+2}`), and `ρ : State H → β` with:
* `ρ_next : ρ S.next = T S.stage (ρ S)`: ρ is induced by the actual application `t_n · word`;
* `ρ_local`: at the same stage and cap top, a smaller reverse depth gives a smaller ρ;
* direct limit: `π n : β → Ω`, each strictly monotone, with `π (n+1) ∘ T n = π n`, and `Ω` well-founded.

Results:
* `OrdinalDepthRealization.chart_lt`: `SameCapLess X Y → chart X < chart Y`. Hence `.wf`, `.block`,
  and `general_rank_of_F_and_realization`.
* **`block_iff_realization`:** `SameCapBlock H ↔ Nonempty (OrdinalDepthRealization H Ordinal Ordinal)`.
  For the converse, `wf_of_block` lifts the rail-wise block to all states (`under_some`,
  `under_of_sameCap`). `rk_next` shows that the `SameCapLess` rank is invariant under promotion,
  so ρ = rank with `T = π = id`.

So the content lies only in how a realization is supplied. A realization with trivial `T`
is just the block restated.

## 2. Laver–Steel form: `LaverSteelRealization`  [PROVED]

`ρ_local` is replaced by two embedding-natural clauses:
* `ρ_cong`: ρ depends only on (stage, top, depth), that is, on the word's class at the cap;
* `ρ_step`: every *active right multiplication* `S ↦ rmul S c` (same stage and cap, word `w·c`,
  still active) strictly lowers ρ.

`gen_step` (Lean) shows that right multiplication by the generator lowers the reverse depth by
exactly one and stays active when the depth is ≥ 2 (`p ⋆ 1 = p+1`). So same-cap depth order is the
active right-multiplication order, and `toRealization` follows. This is the shape of the
**Laver–Steel rank**: the rank of `a mod γ` in the tree of active chains `a, a·c₁, (a·c₁)·c₂, …`.
That tree is well-founded in an `I3` algebra by the Laver–Steel theorem.

## 3. Limit form: `LimitLaverSteel`  [PROVED]

No equivariant ordinal invariant is required. Instead there is one limit LD structure `L` with
homomorphisms `ι n` from the canonical words. Promotion is absorbed: `ι (n+1) (t_n·a) = ι n a`.
Limit cap labels `Γ n k` are absorbed in the same way. A congruence `Same γ` holds when Laver
values agree at the cap, and every realized capped word is `Active` at its limit cap. The one
substantive field is `laverSteel : ∀ γ, WellFounded (y is an active right multiple of x mod γ)`.
The chart is the Laver–Steel rank at the limit cap (`chart_next`, `rank_congr`, `chart_step`).
Results: `toLaverSteel`, `LimitLaverSteel.wf`, `.block`, `general_rank_of_F_and_limit`.

## 4. Distance from `I3`  [paper; citations from memory, to verify]

Let j : V_λ → V_λ, t_n = u_{n+2}, t_{n+1} = t_n·t_n, and let N be the direct limit of
(V_λ, t_n). Then:
* **Supplied by I3** (theorems in the literature): total F and the Laver-table quotients
  `A_j/≡_{γ_k} ≅ A_{2^k}` (Laver; this gives `same_of_eval` and the levels `Γ n k = t_{n,ω}(γ_k)`
  with `Γ_next`). `ι n = t_{n,ω}` acting on amenable embeddings of N; `ι_app` and `ι_next` follow
  because `t^+(a·b) = t^+a·t^+b` and `t_{n,ω} = t_{n+1,ω}∘t_n`. Activity is preserved. "c is
  elementary" is an ω-conjunction of Σ¹₀ statements, so it survives the limit.
* **Not supplied as stated:** `laverSteel` at N's caps. Laver–Steel is a theorem about genuine
  embeddings of V_λ, while N is only a well-founded model of Th(V_λ), if it is well-founded at all.
  CONJECTURE: Laver–Steel relativizes to amenable embeddings of a well-founded N. Restricting L to
  the images ⋃ₘ ιₘ[A_j] essentially restates the block (heuristic; not proved), so the extra
  embeddings of N carry the content.
* **Sufficient on paper (sketch):** if the t_n are Σ¹₁-elementary (Laver's E₁ class; I1 suffices),
  then t_n(D_γ) = D_{t_n γ}, where D_γ is the Σ¹₁ set of codes mod γ of I3 embeddings. The
  Laver–Steel rank over D_γ, which is an ordinal below λ, is then equivariant (`ρ_next`).
  Section 2 applies with β = λ, `T n = t_n↾λ`, and π the maps into N's ordinals, which are
  well-founded by iterability (Martin; my recollection is that iterability may itself be tied to
  Σ¹₁-elementarity). Under plain I3, only t[D_γ] ⊆ D_{tγ} is available. That inclusion gives the
  wrong inequality for ρ.

So the distance is exactly one clause: Laver–Steel at the limit, or equivalently Σ¹₁-correctness
of the stage maps on embedding codes. Everything else is either Lean-checked or a standard I3 fact.

## 5. Repository I3/G31 material

It does not supply this structure. G31 (`I1-G31-MASTER-PROOF.md`, the powerset-free supplier)
uses virtual or finitely iterable witnesses chosen per pattern: no I3 algebra, no Laver
quotient, no Laver–Steel and no ω-th iterate (component 7: "only finite critical orbits").
`CleanTwoLeafZFC` is a ZFC certificate for a narrow family and carries no depth data. Note
that G31 already gives rank existence on paper from ∀n n-iterable, which is far weaker than
Σ¹₁-I3. The value of this transfer is therefore **structural**: it identifies the block with
Laver–Steel in the iterate. It does not improve the upper bound.

## Next

(a) Check the Laver–Steel proof for relativization to amenable embeddings of a well-founded
model of Th(V_λ). (b) Check the iterability and E₁ citations. (c) In Lean, the finite shadow:
right-multiplication chains at a fixed cap in `canonicalAlgebra` are bounded by depth (FLS,
`Foundations.fls_chain_bound`). An infinite moving chain needs unbounded stages, as in A-R1068 §4.
