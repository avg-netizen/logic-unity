# I-1 / Candidate A → R₂: index calibration of the complete order-two image (draft)

2026-12-15 · Claude subagent (Lean). Continues A-R1053 (`I1-RN-ENCODER-draft.md`).
Lean: `lean/LogicUnity/CrossRepo/RnIndexCalibration{Core,Epsilon}.lean` (new files only).
Build: `lake build` of both modules succeeds (3,672 jobs). No `sorry`, no `native_decide`.
Every `#print axioms` lists only propext, Classical.choice and Quot.sound.

ι = `valueIndex`, the position of a value in the complete original unmarked image
S = `canonicalRange 2` (≅ Iio(canonicalAnswer 2)). S is exactly the set of Wilken hard walls
below coreBound (`RnUnmarkedCore313`).

## 1. General laws (Core) — PROVED

* `sub_mem` / `add_mem_iff`: for a ∈ S, a + d ∈ S ⟺ d ∈ S. This is the hard-wall shift used in
  both directions.
* `valueIndex_le_of`: ι v is the least ordinal above every earlier position.
  `valueIndex_le_val`: ι v ≤ v.
* **`valueIndex_add`: ι(a+b) = ι a + ι b** for all a, b ∈ S.
  The proof is well-founded induction on b. It uses only the order isomorphism and the two
  shift directions, so no `ToType`/`Sum.Lex` construction is needed.
* **`valueIndex_mul_nat`: ι(a·k) = ι a · k.** `valueIndex_nat`: ι k = k once 1 ∈ S.
* **`valueIndex_block`** (block law): suppose H > 0 is in S, every H·k lies below X ∈ S, and
  no value lies in [H·ω, X). Then ι X = ι H · ω.
* `valueIndex_ge_of_strictMono`: a strictly monotone map from Iio γ into the values below v
  gives γ ≤ ι v.

Gemini's `2026-12-15-RnCanonicalOrderTypeLaws.lean` was used only as a blueprint. Its additivity
statement is reproved here by a different route. Its `wrapMulOmega` and `canonicalAnswer = ·ω-closed`
claims are not taken up.

## 2. ι(T₁) = ε₀ (Epsilon) — PROVED

* `hardWall_of_endpointClosed`: for c < ε₀, `R1Calculator.EndpointClosed c` implies that c is a
  Wilken hard wall. The proof uses `agree_P` (row one equals pure R₁ at targets ≤ P) and
  `endpoint_semantic`.
* `principalSum_mem`: every `principalSum e` with e < ε₀ is an attained value.
  `principalSum_strictMono_repr` then gives a strictly monotone ε₀-sequence of values below T₁.
* `lt_epsilon_of_mem` (gap): no value lies in [ε₀, T₁). The reason is that ε₀ ≤₁ y for every
  y ≤ P (`epsilon_reaches` together with `agree_P`).
* **`valueIndex_P`: ι(T₁) = ε₀**, with T₁ = P = ε₀·(ω+1).
* `decide` checks (closed instances): principalSum ω = ω+1, principalSum(ω·2) = ω·2+1, and
  intervalCheck ω (ω+1) = true while intervalCheck ω (ω+2) = false.

## 3. Consequences — PROVED

* **`valueIndex_serial`: ι(V(k,n)) = ε₀·k + n** for k ≥ 1. The step is V(k,n) = Bw k + n with
  Bw k = P·k.
* **`encoder_extends_serial`**: the order-type continuous encoder of A-R1053 keeps every serial
  V value. This is A-R1053's `encoder_extends_iff` holding at every `Key.serial`.
* **`valueIndex_An`: ι(A n) = ε₀·ω^n.** The proof applies the block law at val n. It uses
  `Level.reach`: the root W n reaches across [W n, val n), so no value lies there.
* **`valueIndex_W_ge`: ε₀·ω^ω ≤ ι(W(k,n))** for k ≥ 2. Hence **`answer_gt`: ε₀·ω^ω < canonicalAnswer 2**,
  which improves the earlier bound ω^(ω+1) ≤ canonicalAnswer 2.

## 4. Cross-check with Wilken 2021 — EXECUTED (by hand, no disagreement)

The κ-index reading counts the ≤₁-minimal ordinals below the root. Under it:

* T₁ has root ε₀, and ε₀ is the ε₀-th ≤₁-minimal ordinal. This gives ε₀, matching the Lean value.
* A 1 has root ε₀·ω². There are ε₀+1 ≤₁-minimal ordinals per epoch of length P, over ω epochs,
  giving ε₀·ω. This matches the Lean value.

The κ-index law itself is left to the separate session.

## 5. Open — blocking lemmas

* ι(W(k,n)) and ι(B j). The values W(k,0) for k ≥ 2 and B(j) for j ≥ 1 are not computed
  numerically. CONJECTURE: ι(W(k,n)) = ε₀^k + n and ι(B j) = ε_j.
* **Exact blocking lemma for ε_ω ≤ canonicalAnswer 2:** for each j, a strictly monotone family of
  values below B(j) (or below lh(ε_ω) = ε_ω·(ω+1)+1, Wilken) indexed by ε_j. This is the
  input of `valueIndex_ge_of_strictMono`.
  Below ε₀ the family is `principalSum`, the R₁ endpoint calculator. Above it, an R₂ analogue is
  needed: Wilken's ν/µ enumeration, or the κ-index law.
  Additivity, the block law and the A_n family reach only ε₀·ω^ω.
