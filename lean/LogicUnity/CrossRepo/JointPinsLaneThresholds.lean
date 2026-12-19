import LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
import LogicUnity.CrossRepo.JointPinsCutClosureAlgebra

/-!
# JOINTPINS (`E` side): thresholds of width-one rows can be limits

For a pair `a ≤ b` the parameters `q < a` with `E 1 (q, a) (q, b)` form an initial segment
(`JointPinsStageOneParamThreshold.E_lower_param`).  Call its end the *threshold* of `(a, b)`.
`S_E = C_E` says exactly that the threshold of `(S_E, C_E)` is `S_E` itself.

A tempting general law would be "the first failing parameter is never a limit": if
`E 1 (q, a) (q, b)` for every `q < λ` with `λ` a limit, then `E 1 (λ, a) (λ, b)`.  This module
shows the law is false in `E`, already below `ε₀ + ω`:

* `E1_of_reach` (ZFC, any well-order): if `q < p ≤ p' ≤ c` and `Reach p c`, then
  `E 1 (q, p') (q, c)`.
* `not_E1_succ_target`: if `p ⋖ p'` and `p' < c`, then `¬ E 1 (p, p') (p, c)`.
* `threshold_of_reach_succ`: so if `p` reaches past its successor `p'`, the threshold of
  `(p', c)` is exactly `p`.
* `eps0_threshold`: the pair `(ε₀ + 1, ε₀ + 2)` has threshold exactly `ε₀`, a limit
  (`isSuccLimit_eps0`).

So the limit case of `S_E = C_E` cannot be settled by a law about thresholds in general; it
has to use the pair `(S_E, C_E)`.  The thresholds produced here are all *witnessed*: the
threshold `p` reaches `c`.  At `(S_E, C_E)` no point below `S_E` reaches past `S_E`
(`JointPinsStageOneBarriers.reach_lt_iterCore`), so in a gap the threshold `p*` of
`(S_E, C_E)` would be an unwitnessed threshold.
-/

namespace LogicUnity.CrossRepo.JointPinsLaneThresholds

open LogicUnity.CrossRepo.JointPins
open Ordinal

set_option linter.unusedSectionVars false

universe u

section General

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- A reaching point below the target ceiling gives width-one rows for every smaller fixed
parameter. -/
theorem E1_of_reach {q p p' c : Ω} (hqp : q < p) (hpp' : p ≤ p') (hp'c : p' ≤ c)
    (hR : Reach p c) : E 1 (cons q (fun _ => p')) (cons q (fun _ => c)) := by
  have h1 : E 1 (cons q (fun _ => p)) (cons q (fun _ => c)) := hR.param (p := q) hqp
  have hw := h1.weaken (e := p') (c := c) (by simpa [cons] using hpp')
    hp'c (by simp [cons]) (fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa [cons] using hqp.trans_le (hpp'.trans hp'c)) (Or.inl (by omega))
  refine hw.congr (fun i hi => ?_) (fun i hi => ?_)
  · rcases i with _ | i
    · simp [Function.update, cons]
    · obtain rfl : i = 0 := by omega
      simp [Function.update, cons]
  · rcases i with _ | i
    · simp [Function.update, cons]
    · obtain rfl : i = 0 := by omega
      simp [Function.update, cons]

/-- A point cannot be a fixed parameter of a row whose target ceiling is its own successor
(the test set `{p, p'}` has no room). -/
theorem not_E1_succ_target {p p' c : Ω} (hp : p ⋖ p') (hc : p' < c) :
    ¬ E 1 (cons p (fun _ => p')) (cons p (fun _ => c)) := by
  intro hE
  obtain ⟨h, rh⟩ := hE.respond {p, p'} (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa [cons] using hp.lt.trans hc
    · rw [Finset.mem_singleton.mp hx]; simpa [cons] using hc)
  have hpp : h p = p := by simpa [cons] using rh.pin 0 (Nat.zero_le _) (by simp [cons])
  have h1 : h p < h p' := rh.mono p (by simp) p' (by simp) hp.lt
  have h2 : h p' < p' := by simpa [cons] using rh.bound p' (by simp)
  rw [hpp] at h1
  exact hp.2 h1 h2

/-- **The threshold of `(p', c)` is exactly `p`** when `p ⋖ p'`, `p' < c`, and `p` reaches `c`:
every smaller parameter works, `p` itself does not. -/
theorem threshold_of_reach_succ {p p' c : Ω} (hp : p ⋖ p') (hc : p' < c) (hR : Reach p c) :
    (∀ q < p, E 1 (cons q (fun _ => p')) (cons q (fun _ => c))) ∧
      ¬ E 1 (cons p (fun _ => p')) (cons p (fun _ => c)) :=
  ⟨fun _ hq => E1_of_reach hq hp.lt.le hc.le hR, not_E1_succ_target hp hc⟩

end General

section Eps0

private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration (eps0)

/-- **A limit threshold in `E`:** the pair `(ε₀ + 1, ε₀ + 2)` has threshold exactly `ε₀`, and
`ε₀` is a limit. -/
theorem eps0_threshold :
    Order.IsSuccLimit (eps0 : O) ∧
      (∀ q < (eps0 : O),
        E 1 (cons q (fun _ => eps0 + 1)) (cons q (fun _ => eps0 + 2))) ∧
      ¬ E 1 (cons (eps0 : O) (fun _ => eps0 + 1)) (cons (eps0 : O) (fun _ => eps0 + 2)) := by
  have hR : Reach (eps0 : O) (eps0 + 2) := by
    simpa using LogicUnity.CrossRepo.JointPinsEps0StageOneClosure.reach_eps0_add_nat 2
  have hcov : (eps0 : O) ⋖ eps0 + 1 := Order.covBy_add_one _
  have hlt : (eps0 : O) + 1 < eps0 + 2 := by
    rw [show (2 : O) = 1 + 1 by norm_num, ← add_assoc]; exact lt_add_one _
  exact ⟨LogicUnity.CrossRepo.JointPinsCutClosureAlgebra.isSuccLimit_eps0,
    threshold_of_reach_succ hcov hlt hR⟩

end Eps0

end LogicUnity.CrossRepo.JointPinsLaneThresholds

open LogicUnity.CrossRepo.JointPinsLaneThresholds in
#print axioms E1_of_reach
open LogicUnity.CrossRepo.JointPinsLaneThresholds in
#print axioms not_E1_succ_target
open LogicUnity.CrossRepo.JointPinsLaneThresholds in
#print axioms threshold_of_reach_succ
open LogicUnity.CrossRepo.JointPinsLaneThresholds in
#print axioms eps0_threshold
