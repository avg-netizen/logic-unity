# I1-RN-ENCODER (draft) — the order-type continuous encoder of unit forests

2026-12-15 · Track A · Candidate A `UnitForest.U` → complete original order-two image ·
Claude lane. HEAD at start `980b505`; nothing committed. New files only:

- `lean/LogicUnity/CrossRepo/RnEncoderCore.lean` (general laws, any order `n`)
- `lean/LogicUnity/CrossRepo/RnEncoderUnitForest.lean` (the encoder on `U`)
- `lean/LogicUnity/CrossRepo/RnEncoderFamilies.lean` (V/W/B and the next limit source)

All three pass `lake env lean` and `lake build` (3,661 jobs) with no warnings in these
files. There is no `sorry` or `native_decide`. Every printed axiom set is
`propext, Classical.choice, Quot.sound`. Grades: **PROVED** = kernel-checked here;
**CONJECTURE** = not proved.

## 1. Setting

Write 𝒱₂ = `canonicalRange 2` for the complete image of unmarked values of valid original
order-two codes. Write ι = `valueIndex` for its position under the existing
`canonicalAnswer_iso 2 : 𝒱₂ ≃o Iio (canonicalAnswer 2)`. **Order-type continuity** at a
limit source x means: H(x) is the least v ∈ 𝒱₂ with H(E_{m+1}x) < v for every m
(`IsLeastAbove`).

## 2. General laws (RnEncoderCore) — PROVED

- `isLeastAbove_iff_valueIndex`: if the sequence has no largest term, order-type continuity
  holds exactly when ι(v) = sup_m ι(g m). The law is positional continuity.
- `isLeastAbove_iff_iSup` (order two): the same condition equals Gemini's §4.3 form,
  "least value strictly above sup_m g(m)". A raw supremum of values with no largest term is
  never a value (`iSup_not_mem_of_noMax`, from A-R1043's hard walls).
- `isLeast_gt_iff_valueIndex`, `isLeast_univ_iff_valueIndex`: the next value has position
  ι+1, and the least value has position 0.
- **`index_ge_rank`**: take any source class that is closed downward in rank and any
  encoder that is strictly monotone in rank (continuity is not assumed). Then
  rank ≤ ι∘H. Corollaries: `rank_lt_answer_of_strictMono`; `enumValue_le_of_strictMono`
  (the position-faithful encoder enum∘rank is pointwise least); and
  `no_strictMono_extension` (a value prescribed below its rank position has no strictly
  monotone extension).

## 3. The encoder on U (RnEncoderUnitForest) — PROVED

`Step` lists Qi's three rank steps: `child i nil → i`, `x → M x`, and `x → E_{m+1} x`.
`reach_down` proves that every β < U.t x is the rank of a source reachable from x by
these steps. So every step-closed class is closed downward in rank.

`HasValueU n x v` mirrors `HasRankU` clause by clause: nil ↦ the least value;
successor ↦ the next value; transient ↦ the value of `M x`; limit ↦ order-type continuity.

- **`hasValueU_iff` (value-side Theorem J):** `HasValueU n x v ↔ ι v = U.t x`. Hence a
  value exists iff U.t x < canonicalAnswer n (`exists_hasValueU_iff`), and it is unique.
- **`encoder n x h := enumValue (U.t x)`**:
  - `encoder_lt_iff`, `encoder_le_iff` and `encoder_eq_iff` show that rank order is
    equivalent to value order.
  - `encoder_lim` and `encoder_lim_iSup` give order-type continuity at every limit
    source in the domain.
  - `encoder_succ` and `encoder_M` give the successor and transient clauses.
  - Comparison is decided by the existing executable `less` on `normalizeU`. This is
    immediate from `normalizeU_less`; it is not restated here because
    `UnitForestNormalization` has no build artifact in the shared `.lake`.
- **`eq_encoder_of_recursion`:** on any step-closed class, every encoder that satisfies
  the four recursion clauses equals `encoder`. The recursion therefore determines the
  encoder uniquely.
- **`exists_strictMono_iff`:** a strictly monotone encoder of all of U exists iff
  `veblen 2 0 ≤ canonicalAnswer n`. When it exists, `total_encoder` gives a total encoder
  with all of the properties above.
- **Unconditional domain:** `pureSecondCut_le_canonicalAnswer` gives ω^ω·ω ≤
  canonicalAnswer 2, via `Proofs.N61.gridEmbedding`. So the encoder is unconditionally
  defined on every source of rank < ω^(ω+1).

## 4. Existing families (RnEncoderFamilies) — PROVED

- `encoder_extends_iff` / `encoder_extends_all_iff`: the encoder retains the V/W/B value
  of key p (`RnSharedRootBoundary`) iff ι(value p) = rank p.
- **Obstruction** (`family_index_ge_rank`, `family_extension_requires`): any
  rank-strictly-monotone encoder on the step closure of the family sources that retains
  the V/W/B values forces rank p ≤ ι(value p) for every key. For example, this requires
  ι(B(j)) ≥ ε_j and ι(V(k,n)) ≥ ε₀·k+n.
- **`otc_source_one`:** let H be any encoder with H(repeated 0 k) = B(k) on the E
  approximants that is order-type continuous at `source 1`. Then H(source 1) = ν, the least
  value above σ, and ι(H(source 1)) = sup_k ι(B k). This is the positive counterpart of
  `no_E_continuous_value`: order-type continuity at the next limit is consistent and
  determines the value there.
- `epsilon_omega_le_of_extension`: if H is also strictly monotone on a step-closed class
  containing source 1, then ε_ω ≤ sup_k ι(B k) = ι(ν) ≤ ι(v₅).
- `encoder_source_one_eq_nu`: if ι(B(2^(m+1)−1)) = ε_{2^(m+1)−1} for every m, then the
  encoder is defined at source 1 and equals ν.

## 5. Halting verdict: the exact blocking lemma

The encoder exists, with both properties, and is unique under the recursion. It is
defined on exactly the sources whose rank is below canonicalAnswer 2.

**Blocking lemma (open):** the position identity ι(value p) = rank p for the families. It
is equivalent to the encoder extending them. Its weaker form, rank ≤ ι, is necessary for
*every* strictly monotone extension. Covering the requested fragment below ε_ω needs
ε_ω < canonicalAnswer 2, and covering all of U needs veblen 2 0 ≤ canonicalAnswer 2. Both
facts are necessary for any strictly monotone encoder of a step-closed class reaching
those ranks. Neither is proved; the best proved lower bound is ω^(ω+1). So this lane
reduces the source/encoder identification to the open complete-image order-type
calibration (A-R1048 §4). It neither removes that calibration nor hides it.

**CONJECTURE (paper evidence only).** Gemini's gap counting (processed memo
`2026-12-15-rn-unmarked-maxima-order-type-vs-carlson-core.md` §3.2) gives
f(ε₀·(ω+1)) = ε₀ and shift additivity. Since T_k = T₁·k, these give
ι(V(k,n)) = ε₀·k+n = rank, so the encoder would extend V exactly. The same identity is
conjectured for W (ι(W(k,n)) = ε₀^k+n) and B (ι(B j) = ε_j). The B case would give ι(ν) = ε_ω.

**Next lemmas.**
1. Index additivity ι(H+K) = ι(H)+ι(K) for values H, K. The ingredients exist:
   hard-wall shift (`RnSerialCalibration.shift_row`), `add_mem_unmarkedMaxima`, and the
   hard-wall characterization of 𝒱₂. This would reduce the whole V family to the single
   number ι(T₁) = ε₀.
2. ι(T₁) = ε₀, which is f(ε₀)=ε₀ together with no values in [ε₀, ε₀(ω+1)).
3. A lower bound ε_ω ≤ canonicalAnswer 2.

No claim here concerns raw BLP tapes or full TermCall closure.
