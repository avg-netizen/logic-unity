# I1-RN-SHARED-CALIBRATION (draft): the shared-root values W(k,n), and the rest of Gemini's chain

2026-12-15 · Claude subagent (Lean). Continues A-R1045 (`I1-RN-AN-FAMILY-draft.md`). Checks §4 of
`_Inbox/gemini/logic-unity/processed/2026-12-15-rn-revlex-coverability-unitblocks-and-an-vs-wb-hierarchy.md`.

Grades: PROVED = kernel-checked here, standard axioms only (propext, Classical.choice, Quot.sound),
no `sorry`, no `native_decide`. EXECUTED = computed by a program and not proved. CONJECTURE =
hand argument only. Not committed. The setting throughout is `presents (· ≤ 2) false rows` alone.

Lean files (new, 561 lines; `lake build` of the three modules succeeds, 3,523 jobs; no existing
file was edited):
`lean/LogicUnity/CrossRepo/RnSharedCalibration{Chain,Laws,Lower}.lean`.

Before starting I checked the log up to `2a0945d` (A-R1047). No commit by Astra or anyone else
computes W(k,0) for k ≥ 2 or checks the chain. A-R1045 left both open.

## 1. Verdict on Gemini's chain: no step is false

Every link after ε₀·ω^ω already holds as a theorem in Astra's modules. `RnSharedCalibrationChain`
puts them together into one statement.

| link | grade | Lean (link) / assembled as |
|---|---|---|
| ε₀·ω^ω < W(2,0) | PROVED | `RnAnFamily.sup_lt_shared` |
| W(k,n) < W(l,m) iff (k,n) <lex (l,m), k,l ≥ 1 | PROVED | `RnSharedRootComparison.value_lt_iff` |
| W(k,n) < B(1) for all k ≥ 1, n | PROVED | `RnSharedRootJump.value_lt_first_sibling` |
| B strictly increasing | PROVED | `RnLimitRowCode.value_strictMono` |
| B(j) < σ = sup_j B(j) | PROVED | `RnLimitIterationCode.value_lt_iterationSup` |
| σ < C(k,n) for k ≥ 2, in particular σ < C(2,0) | PROVED | `RnLimitIterationCode.iterationSup_lt_chain_value` |
| the whole displayed chain | PROVED | `RnSharedCalibration.chain`, `chain_displayed` |

The codes are W = `RnSharedRootCode.value` (`sharedCode`), B = `RnLimitRowCode.value`
(`siblingCode`), σ = `iterationSup` and C = `RnCrossBlockCode.value` (`chainCode`). `sup_k W(k,0) ≤ B(1)`
(`sup_W_le_B_one`) is also proved.

## 2. The exact value: conjecture

**Conjecture (W).** For every k ≥ 1 and n,

  W(k,n) = ε₀^k + ε₀·(ω·k+1) + n  ( = ω^(ε₀·k) + T_k + n,  T_k = ε₀·(ω·k+1) ).

The pointwise least cover of `sharedCode k n` is the root ε₀^k. Unit q (q < k) sits at
ε₀^k + Bw q + (ε₀, ε₀·ω, ε₀·(ω+1)), where Bw q = T_q is the serial wall, so this is the serial
least cover of A-R1040 translated by ε₀^k. The free tail is ε₀^k + T_k + 1, …, + n.

Checks against what is known:

* At k = 1 the formula gives ε₀ + ε₀·(ω+1) = ε₀·(ω+1). This matches the proved W(1,n) = ε₀·(ω+1)+n.
* W(k,n) = W(k,0)+n and the lexicographic order agree with the proved laws.
* The formula sits strictly between ε₀·ω^ω and B(1). It also strictly exceeds the new proved bound
  ε₀·ω^(ω²) of §3.
* It matches the Candidate A side. Astra's `rootedSource(ms,n)` has rank ε₀^k + n, and the formula
  sends rank ε₀^k + n to ε₀^k + T_k + n. The serial family sends rank ε₀·k + n to T_k + n.

**Hand derivation.**

(a) Let X be a root with hard walls cofinal below it. Then [X, X+P] ≅ [ε₀, P]
(`isoE_of_walls`, P = ε₀·(ω+1)). Points of (X, X+P] never reach past X+P (`interior_of_iso`).
So, as long as X reaches, the part above X+P should be a translated copy of the base [0, ·]
("relative wall" law, (B1) below). The units after the first then sit at X + T_q + offsets, and
the cover's top is X + T_k.

(b) X reaches X+P+γ+1 exactly when every finite configuration of [X, X+P+γ] reflects below X. Call
a tail point *new* when some finite configuration with it on top is not realized lower in the tail.
Reaching past a new point forces the root to the next block-law level: R(ν+1) = (value)·ω. Reaching
past a point that is not new costs nothing. At limits the root is the supremum. This gives

  least root reaching tail γ  =  ε₀·ω^(1+ν(γ)),  where ν(γ) is the order type of the new points < γ.

Every A-R1045 value fits this:

* tail n: ε₀·ω^(n+1);
* tail ω: ε₀·ω^ω;
* tail ω+1: still ε₀·ω^ω, because tail point ω is not new;
* tail ω+2: ε₀·ω^(ω+1), because ω+1 is new (ω <₁ ω+1).

(c) Below P the tail is pure R₁ (`agree_P`). Pure R₁ has the same root/tail shape:
H(ω^e) = ω^e + off(e), with off(λ) = H(λ) for limit λ and off(e+1) = H(e)+1. The least pure-R₁
root reaching a tail γ is ω^(ν(γ)), so ν(γ) is the least e with off(e) ≥ γ. It is cofinal in ε₀,
hence ν(P) = ν(ε₀) = ε₀. In [ε₀, P) nothing is new, because ε₀ reaches all of it and every finite
pure-R₁ type occurs below ε₀. So the root for two units is ε₀·ω^ε₀ = ε₀². For k units the tail
[0, T_{k-1}) has k−1 blocks of ε₀ new points (each pair target is new, then a shifted copy of
(0, ε₀)). That gives root ε₀·ω^(ε₀·(k−1)) = ε₀^k.

The endpoint values used in (c) are EXECUTED with `r1calc` (`projects/inverse/logic-lineages-papers/04-pure-r1-calculator`):

| a | H(a) |
|---|---|
| ω | ω+1 |
| ω² | ω²+2 |
| ω³ | ω³+3 |
| ω^ω | ω^ω+ω+1 |
| ω^(ω+1) | ω^(ω+1)+ω+2 |
| ω^(ω·2) | ω^(ω·2)+ω·2+1 |
| ω^(ω²) | ω^(ω²)+ω²+2 |
| ω^(ω^ω) | ω^(ω^ω)+ω^ω+ω+1 |

## 3. What is proved toward it (`RnSharedCalibrationLaws`, `RnSharedCalibrationLower`)

| claim | grade | Lean |
|---|---|---|
| **Least-top law**: least top of any type-invariant class of labellings is a hard wall (no code or validity proof needed) | PROVED | `hardWall_of_isLeast` |
| **Containment law**: if every Q′-labelling contains a Q-labelling with the same root and smaller top, and Q-roots are ≥ ρ, then Q′-roots are ≥ ρ·ω | PROVED | `step_law` |
| A proper row-one source lies beyond a+n for every a below it and every n | PROVED | `add_nat_lt_of_rows1` |
| `LC j m` (root, pair, j reaching blocks x ≤₁ x′, m free points): every root ≥ ε₀·ω^(ω·j+m) | PROVED | `LC_root` |
| Every two-unit shared prefix contains `LC j m` with the same root, for all j, m (via `higher_predecessors_reach_target` on the second pair) | PROVED | `lc_of_scov` |
| Every cover of `sharedCode k n`, k ≥ 2, has root ≥ ε₀·ω^(ω²) | PROVED | `shared_root_ge` |
| **ε₀·ω^(ω²) < W(k,n)** for k ≥ 2, strictly above A-R1045's ε₀·ω^ω | PROVED | `omega_sq_lt_shared`, `omega_lt_omega_sq` |

## 4. The blocked step (halting point)

Neither direction of Conjecture (W) can be proved from the existing general laws. Both need:

* **(B1) Relative-wall shift.** Let X be an open wall with hard walls cofinal below it, and let
  K = X + P. Then for 0 < a ≤ c ≤ β, inside X's reach, `rows k (K+a) (K+c) ↔ rows k a c`. The
  hard-wall shift (`shift_iff`) needs a hard wall, and K is not one, because X reaches across it.
  The likely route is to adapt `lift2`/`lower2`: a frozen low point's atoms with the shifted
  points are constant for each point (always true for X, always false otherwise).
* **(B2) The tail root hierarchy.** Transfer the pure-R₁ endpoint theory (`r1Calculator`,
  `agree_P`) into tails through (B1). Then prove by induction over ONote below ε₀ that the least
  root reaching tail γ is ε₀·ω^(1+ν(γ)), with ν(ε₀) = ε₀.

The containment and least-top laws above are the lower-bound half of (B2). With the finite
families used here they reach only ε₀·ω^(ω²). Nested reaching blocks of depth d would add only
ω^d, so the gap up to ε₀² needs the pure-R₁ exponent law (c). Simple reflection does not supply it.
