# O11 — first feed reaches Howard

[Lean] All three milestones, with strict inequality for the parent and gain. Namespace `LogicUnity.CrossRepo.O11Gain2`. No earlier source files modified.

## Created files and compile status

In build order, all passed `check_lean` with `build_olean: true`, no integrity hits, in the session cache:

1. `lean/LogicUnity/CrossRepo/O11Gain2Band.lean` — moving band-target normalization and successor reflection.
2. `lean/LogicUnity/CrossRepo/O11Gain2Rules.lean` — family projections, lifting through copy and arbitrary finite request depth.
3. `lean/LogicUnity/CrossRepo/O11Gain2Iteration.lean` — uniform dyadic iteration and diagonal closure laws.
4. `lean/LogicUnity/CrossRepo/O11Gain2Howard.lean` — actual self-request orbit, first feed and parent calibration.
5. `lanes/openai/O11-gain2-seq-calib/REPORT.md` — this report.

## [Lean] Exact calibration statements

```lean
theorem seqStrict : StrictMono (fun n => ht (O10Gain2.seq n))
theorem towerFirst (k : ℕ) : towerMinimum k ≤ ht (O10Gain2.seq 1)
theorem howardFirst : howardThreshold ≤ ht (O10Gain2.seq 1)
theorem howardSecond : howardThreshold < ht (O10Gain2.seq 2)
theorem allBills (i : ℕ) : liftBill i < ht (O10Gain2.seq 1)
theorem parent : howardThreshold < r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2
theorem calibration : (⨆ t : Roots, (evq t []).val 0) < liftBill 0 ∧
    liftBill 0 < towerMinimum 2 ∧ towerMinimum 2 < howardThreshold ∧
    howardThreshold < r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2
```

[Lean] The parent transfer uses `O7Gain2.read_strict (iter 1).tree.read` and `O3Gain2Bound.parent_good.2`, so no extra assumption on mass or on the dyadic sampling is needed. The thresholds are the repository's definitions.

## [Lean] Mechanism and supporting statements

`Ground p T G` requires strict growth above threshold p and, for any a > p, cofinal inputs whose outputs are below a (the function may vary in G) imply `E a ∧ Hit a (T a)`. A projection `Drop` may choose a branch using the current input. `Lift` acts on such families by adding `ω ^ T a` to the incoming target; `dialogues n` iterates that test through n layers of request above copy. The rules do not assume extensionality of dialogues or arbitrary F on heights.

```lean
theorem anchor (p : O) : Form p id
theorem Form.up (t : Form p T) (l : p ≤ q) : Form q T
theorem Form.shifted (t : Form p T) (l : ∀ ⦃a⦄, E a → p < a → i < a) : Form p (shift T i)
theorem Form.push (t : Form p T) (f : Form p U) : Form p (bump T U)
theorem Form.step (t : Form p T) (e : E a) (pa : p < a)
    (co : ∀ x < a, ∃ b < a, x < b ∧ E b ∧ p < b ∧ Hit b (T b)) : Hit a (T a + 1)
theorem Rule.up (A : Rule α) (t : Form p T) (d : A.R p T P) (l : p ≤ q) : A.R q T P
theorem pre {f : O → O} (n : Order.IsNormal f) {z : O} (ha : 0 < a) (h : z < f a) :
    ∃ y < a, ∀ w, y < w → z < f w
theorem branch (n : ℕ) : (dialogues n).r = Branch
theorem Rule.project (A : Rule α) (t : Form p T) (d : A.R p T P) {Q}
    (l : Drop A.r p Q P) : A.R p T Q
theorem dyCof {f : O → O} (n : Order.IsNormal f) {z : O} (h : z < f ω) :
    ∃ j : ℕ, z < f ((2^j : ℕ) : O)
theorem roll (A : Rule α) (op : α → β → α) (t : Form p T) (d : A.R p T P)
    (u : ∀ a, 0 < U a)
    (step : ∀ {V G}, Form p V → A.R p V G →
      Form p (fun a => V a + U a) ∧ A.R p (fun a => V a + U a) (pair op G L))
    {Q W} (w : Form p W) (eq : ∀ a, W a = T a + U a * ω)
    (sel : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∀ n : ℕ, ∃ g, P g ∧ ∃ b, L b ∧
      A.r x (dy (fun a => op a b) g n) v) : A.R p W Q
theorem rise (A : Rule α) (op : α → β → α) (s : β → β)
    (sel : ∀ x g b n, A.r x (dy (fun a => op a b) g n) (op g (s b)))
    (t : Form p T) (d : Lift A op p T L) :
    Lift A op p (shift T 1) (fun v => ∃ b, L b ∧ v = s b)
theorem nodes {A : Rule α} {op : α → S → α} (m : Scheme A op) (l : i ≤ p)
    (t : Form p T) (d : A.R p T P) : A.R p (shift T (ω ^ i)) (pair op P (above i))
theorem diagonal {A : Rule α} {op : α → S → α} (m : Scheme A op) (t : Form p T)
    (d : A.R p T P) {Q} (s : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∃ g, P g ∧ A.r x (op g x) v) :
    A.R p (bump T id) Q
theorem orbit {G : Fam F} (d : Ground p T G) {g} (hg : G g) {x} (hx : p ≤ ht x) :
    ht x < ht (forest g .z x) ∧ E (ht (forest g .z x)) ∧ Hit (ht (forest g .z x)) (T (ht (forest g .z x)))
theorem grove : Scheme ground forest
theorem deltaRank : bodies.R 0 id (one delta)
theorem stems : Scheme bodies body
theorem chain {x u v w} (a : Branch x u v) (b : Branch x v w) : Branch x u w
theorem hanging (n : ℕ) : Scheme (dialogues n) hang
theorem origin (n : ℕ) : (dialogues n).R 0 id (one D.z)
theorem nodeBound (x y : S) : ht x + ω ^ ht y ≤ ht (addNode x y)
theorem baseRank : Ground 0 id (one base)
theorem copyLow (b : B) (v : D) (g : F) (x : S) (n : ℕ) :
    ht (dy b g n x) ≤ ht (copy b v g x)
theorem encloses (v : D) (g : F) (x : S) : ht (g x) ≤ ht (copy delta v g x)
theorem kRank : Ground 0 id (one K)
theorem pulseRank (n : ℕ) : Form 0 (price n) ∧ ∀ k, (dialogues k).R 0 (price n) (one (pulse n))
theorem pulseCost (n : ℕ) :
    Ground 0 (bump id (bump id (price n))) (one (copy delta (pulse n) K))
theorem pulseBound (n j : ℕ) (l : 2^j = n+1) :
    ht (forest (copy delta (pulse n) K) .z .z) ≤ ht (O10Gain2.seq 1)
```

[Lean] `Form.step` invokes `Proofs.Dec8.rowOne_succ_of_cofinal_bandTerms` after normalizing old shifts and pure powers. The initial obstacle was that pointwise questions cannot all be answered at the original frame. Uniform families and `Branch x` keep the current query argument. `pulse n` is n iterations of `send · .z` from `D.z`. Self-request raises `price 0 = id` by `price (n+1) = bump (price n) (price n)`. At an epsilon source `a`, `2*k+1 ≤ n` implies `bandTower a k ≤ price n a`. The extra request at a dyadic index exposes a successor, hence a second copy, and bounds the whole ground orbit (`pulseBound`). `orbit` supplies an actual epsilon witness with the required hit for each k, not a single assumed uniform source. The proposed uniform ceilings at liftBill, tower 2 and Howard are therefore impossible.

## [Lean] Axiom audit

Grouped exact `#print axioms` results (all names prefixed `LogicUnity.CrossRepo.O11Gain2.`). For every name in these groups the output was `'<fully qualified name>' depends on axioms: [propext, Classical.choice, Quot.sound]`:

- Band: `anchor`, `Form.up`, `Form.shifted`, `Form.push`, `Form.step`.
- Rules: `ground`, `bodies`, `layers`, `liftRule`, `Rule.up`, `pre`, `branch`.
- Iteration: `orbit`, `grove`, `deltaRank`, `stems`, `hanging`, `origin`, `Rule.project`, `dyCof`, `roll`, `rise`, `nodes`, `diagonal`.
- Howard: `nodeBound`, `baseRank`, `copyLow`, `encloses`, `kRank`, `seqStrict`, `pulseRank`, `pulseCost`, `pulseBound`, `towerFirst`, `howardFirst`, `howardSecond`, `allBills`, `parent`, `calibration`.

The remaining line was `'LogicUnity.CrossRepo.O11Gain2.chain' does not depend on any axioms`. No pending Lean errors. No `sorry`, `admit`, `native_decide` or custom axioms.

## [open] O12

Exact first-feed height, parent rank and gain 2 remain open. Single next step: test the reverse inequality `ht (O10Gain2.seq 1) ≤ howardThreshold` by constructing a matching upper-bound family for each finite `pulse n` at a sufficiently high finite `towerMinimum k`; this targets the one possible equality left at the first feed, not an upper bound on the parent.
