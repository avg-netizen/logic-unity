# I1 gain 2: point-functional copy heads reach the next closed type (draft)

2026-12-14 · Claude subagent (Lean), lane "point-functional copy-head semantics". Continues
A-R1007/A-R1008. New file only: `lean/LogicUnity/CrossRepo/Gain2ExactClosed1.lean`
(`lake build LogicUnity.CrossRepo.Gain2ExactClosed1`, 4,069 jobs; no `sorry`, no
`native_decide`; axioms `propext, Classical.choice, Quot.sound`, `desc_m` only `propext`).

Grades: PROVED = kernel-checked here. CONJECTURE = paper argument, not checked.

## Outcome against the lane's targets

* (a) exact value: **not reached**.
* (b) upper bound: **not reached**; the blocking lemmas are in §3.
* (c) obstruction: **not reached** as a theorem; see §3 for what blocks the proposed form.
* Side result, PROVED: **gain 2 ≥ F₁(0)**. gain 2 is *not* below the next closed type.
  This answers the lane's question about F₁(0) negatively and supersedes A-R1008's
  D_S(F₀)(0) < gain 2, since D_S(F₀)(0) < every Closed1 point (A-R1007 `D_S_lt_closed1`).

## 1. The theorem (PROVED)

    Gain2ExactClosed1.gain_two_ge_closed1 : ∃ w, Closed1 w ∧ w ≤ BOCutSeries.gain 2
    Gain2ExactClosed1.not_gain_two_lt_closed1 : ¬ ∀ w, Closed1 w → BOCutSeries.gain 2 < w

`Closed1 w` (A-R1007): ω^w = w and D δ F₀ w = w for every δ < w. F₁(0), the least such w,
is not defined in Lean, so the statement quantifies over Closed1 points.

## 2. How the point-functional chain gives it

* **Descendants.** `d m = wrap (rep (copy · k') (2^m) nil)`, k' = req 0 (unit nil nil) nil,
  is the m-th literal child of the copy leaf c12 = wrap (copy nil (node k' nil)) on
  A-R1007's chain (`c12_lim`). `desc_m`: every d m is a `Step0`-descendant of `block`
  (index 0 at c0→c1 and c3→c4, as in A-R1008). So `ev (d m) ≤ gain 2`
  (`Gain2StrictDesc.ev_desc0_le`).
* **Values.** `d_val`: ev(d m) = ω^ω^(y(2^m−1)), where y n = X_n OM 0 and X_n is the
  chain `pchain δ Δ 0 n`, δ = incr k'. Each inner head is read at its own point with its
  own increment, and δ(y) ≥ y (`incr_req`). This is the point-functional semantics of
  A-R1000 §3; `ev` computes it correctly on the *children*, though not on the parent.
* **Diagonal step** (`y_step`): y(n+1) ≥ G(y n), with G(x) = deepStem x Δ 0 OM x. Proof:
  one more head applies X_n twice (`twice_le`). X_n dominates Δ and X_0 (`X_ge`,
  `self_lt`). Δ applies its operator twice (`Delta_twice`). The inner head is read at
  y n, where its depth is δ(y n) ≥ y n (`stem_mono`).
* **Calibration** (`G_eq`, `G_fixed`): G(x) = supE (ω^x) (Δ OM) x, the least point above x
  fixed by every D i F₀ with i < ω^x (from `deepStem_lit`, `lit_delta`, `lit_E`,
  `calibrates_F0`, `supE_fixed`).
* **Closure** (`D_z`, `closed1_sup`): z = ⨆ y n. For δ < z we have δ < y n for some n.
  Then D δ F₀ (y m) ≤ G(y k) ≤ y(k+1) for k ≥ n, m, so D δ F₀ z = z by normality, and
  ω^z = z. Hence Closed1 z. Since y n ≤ ev(d n) ≤ gain 2 (`y_le_gain`), z ≤ gain 2.

The mechanism is "depth at the inner point ≥ the inner point", and it is exactly the
diagonalization that defines the next closed type. A-R1007 conjectured that it reaches
about F₁(0). It now provably does.

## 3. What blocks (a)/(b), precisely

A sup-lawful W (`DeepRequestsBound.SupLawful`, then `Block.le_of_supLawful`) needs a
copy-head stem Φ that reads the increment at points other than the frame's actual value.
Two lemmas are missing.

1. **Off-point move inequality.** `Move.ev_agree` gives equality only at the *actual* frame
   values (`Cons`). A point-functional stem reads its list at inner points t > s₀, where a
   move does change the list's value. Example: `reqLeaf` turns ω^t into ω^{s₀}. Needed:
   for frames ρ' that dominate their consistent values (look ρ' r ≥ value of frame r's
   list at ρ'.take r), a move does not increase any zone's value. This is the "super-
   consistent" version of `ev_agree`, over all 11 rules. CONJECTURE: true, by
   `CMono`/`PMono` (frame monotonicity, A-R1005 `inv`).
2. **A well-founded definition of Φ.** The leaf law must be Φ(δ+1) ≥ ⨆ₙ pchain_Φ(δ, n),
   with each inner Φ(δ) read at its own point t, where δ(t) > δ(s). So Φ cannot be
   defined by recursion on the ordinal δ(s): inner calls carry larger depth. That is
   §2's diagonalization. Φ(δ) must be defined globally, by recursion on a *notation*
   for δ (the list term's live structure: requests to the innermost frame, units, with a
   constant tail). Recursion on functions O → O fails, because sups over all functions
   below δ are not small. Until Φ exists, neither (a) nor (b) can be stated.

For the same reason, the A-R994 form "stem = Γ(incr k ρ, stem b, val b)" is doubtful as a
lawful form (CONJECTURE). A move inside the active list preserves incr only at s₀, while
the leaf law makes Γ depend on incr away from s₀. A formal obstruction needs two terms
with equal increment functions and provably different ranks. That in turn needs an
upper-bound tool for ranks, and none exists in Lean.

## 4. Position (BHO)

* PROVED: L(1) = F₀(0) < D_S(F₀)(0) < F₁(0) ≤ gain 2.
* Not in Lean: any comparison of Closed1 points with `howardThreshold` (= BHO via Wilken,
  A-R239). No upper bound for gain 2 exists.
* CONJECTURE (A-R1007's standard reading, F₁(0) ≈ ψ(Ω^(Ω^Ω·2))): the proved bound is
  still far below BHO, so the BHO question stays open.
* CONJECTURE: this lower bound is not exact. Here the descent cut block's top depth S
  down to one leaf over k' (index 0 at the marker leaf c3→c4). Keeping that depth
  suggests at least a depth-S construction over F₁ (≈ D_S(F₁)(0)), and inner heads whose
  lists themselves contain live copy heads suggest further closed types F₂, F₃, ….
  Exploiting these needs descents below inner heads, which a single root `Step0` path
  does not reach, or the Φ of §3.2.

## 5. Next

* Prove the super-consistent move inequality (§3.1). It is self-contained and reuses
  `ev_agree`'s induction.
* Define Φ on a list-notation fragment (live requests to the innermost frame plus a
  constant tail), prove its leaf law, and test it against `y_step`'s diagonal.
* Improve the lower bound with a larger index at c3→c4. Bounded target: show gain 2 ≥ the
  ω-th Closed1 point, by a chain whose list is k' followed by nodes.
