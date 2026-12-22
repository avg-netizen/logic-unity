# O10 — exact feed recurrence on ordinal presentations

[Lean] Created `lean/LogicUnity/CrossRepo/O10Gain2Dialogue.lean` (imports O9Gain2Action) and `lean/LogicUnity/CrossRepo/O10Gain2Power.lean` (imports O10Gain2Dialogue), namespace `LogicUnity.CrossRepo.O10Gain2`. Both passed `check_lean` with `build_olean:true`, individually in dependency order, zero integrity hits. No O1–O9 changes. Session scratch `lanes/openai/O10-gain2-feed-power/Probe.lean` was used for declaration lookup only, not imported; `lanes/openai/O10-gain2-feed-power/REPORT.md` is this report.

[Lean] S is a countable ordinal presentation (zero, successor, countable join), ht its ordinal. D adds an `ask : (S → D) → D`. `point` always answers with the fixed input; `copy` instead answers at the current application argument. In particular `copy b (.ask v) g x = copy b (v x) g x`. The recursion is syntax independent: `head y := send .z (addNode .z y)`, `Φ x y := copy delta (head y) K x`, `seq 0 := .z`, `seq (n+1) := Φ (seq n) (seq n)`. The exact child and parent formulas below do not mention any syntactic reduction on the RHS.

## [Lean] Theorem statements (implicit variables as in files)

```lean
Presents.tree {i x} (h : Presents i x) : Tree i (ht x)
present {i x} (h : Tree i x) : ∃ v, Presents i v ∧ ht v = x
rep {α β : Type} {P : α → β → Prop} {a b} (h : P a b) {f g} (s : ∀ {x y}, P x y → P (f x) (g y)) (n : ℕ) : P (f^[n] a) (g^[n] b)
Presents.node {i j x y} (h : Presents i x) (k : Presents j y) : Presents (.node i j) (addNode x y)
Own.action {i x k v} (h : Own k v) (p : Presents i x) : A i k (point x v)
Own.hanging {k v j y} (h : Own k v) (u : Presents j y) : Own (.node k (j.lift 0 1)) (hang v y)
Own.req {k v j y} (h : Own k v) (u : Own j y) : Own (.req 0 k j) (request v y)
Plain.node {l x j y} (h : Plain l x) (u : Presents j y) : Plain (.node l (j.lift 0 2)) (addNode x y)
Own.unit {k v j y} (h : Own k v) (u : Plain j y) : Own (.unit k j) (send v y)
forestAt {l g j y} (h : ForestAt l g) (p : Presents j y) : ForestAt (.node l (j.lift 0 1)) (forest g y)
bodyAt {b c j y} (h : BodyAt b c) (p : Presents j y) : BodyAt (.node b (j.lift 0 1)) (body c y)
Own.copyAt {b c k y} (h : BodyAt b c) (p : Own k y) : BodyAt (.copy b k) (copy c y)
deltaAt : BodyAt .nil delta
kAt : ForestAt .kf K
action {i x k y} (p : Presents i x) (q : Own k y) : A i k (point x y) ∧ Presents (.unit i (.mark .kf (.copy .nil k))) (copy delta y K x)
feedAction {i j x y} (p : Presents i x) (q : Presents j y) : Presents (Feed i (j.lift 0 2)) (Φ x y)
feedExact {i j x y} (p : Presents i x) (q : Presents j y) (g : Good (rootI (Feed i (j.lift 0 2)))) : r (rootI (Feed i (j.lift 0 2))) = mass (ht (Φ x y))
iter (n : ℕ) : Presents (iterLx n) (seq n)
feedEq (n : ℕ) : r (rootI (feed n)) = mass (ht (seq (n+1)))
parentEq : r KPRoot = ⨆ n : ℕ, mass (ht (seq (2^(n+1))))
```

[Lean] `Presents.tree` gives O9 `Tree.w` and `Tree.read` directly. `feedAction` uses the required two-frame relocation for general j; for iterLx it disappears by `iterLx_lift`. The proof of `iter` uses the two initial moves, and `feedEq` uses `feedRank` so it requires no supplied goodness hypothesis.

## [Lean] #print axioms output grouped by exact list

Each theorem above has a `#print axioms` in its module. With common prefix `LogicUnity.CrossRepo.O10Gain2.` removed, the checked output was:

- `[propext, Quot.sound]`: `rep`, `Presents.node`.
- `[propext, Classical.choice, Quot.sound]`: `Presents.tree`, `present`, `Own.action`, `Own.hanging`, `Own.req`, `Plain.node`, `Own.unit`, `forestAt`, `bodyAt`, `Own.copyAt`, `deltaAt`, `kAt`, `action`, `feedAction`, `feedExact`, `iter`, `feedEq`, `parentEq`.

## Obstacles and O11

[open] No direction of the comparison of this recurrence with `liftBill 0`, general `liftBill i`, `towerMinimum 2` or `howardThreshold` has been established here. The exact operator takes **presentations**, not bare ordinal heights. Extensionality under equal ht, and a general implication from arbitrary O9 `A i k y` alone (without `Own`) are not proved. The issue is that the repeated continuation may query a different input each time; a fixed-frame point estimate cannot simply be substituted throughout the recurrence. Initial Lean failures from nested existential in the inductive relation were fixed by making the successor item a function of the queried frame; recursion is structural.

[paper] Single next step for O11: prove a closure-point successor lemma for `forest g .z` on S. For expansive g with `ω^(ht x) ≤ ht (g x)`, define closure at a by cofinally many x below a with `ht (g x) < a`. If such closures satisfy a fixed valid band test, use the dyadic orbit suprema below any closure of `forest g .z` to supply cofinal smaller g-closures and apply `Proofs.Dec8.rowOne_succ_of_cofinal_bandTerms`. This would start a lower-bound calculus for the exact recurrence; no comparison is assumed.
