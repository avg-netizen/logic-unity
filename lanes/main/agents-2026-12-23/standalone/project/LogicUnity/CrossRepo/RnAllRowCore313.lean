-- Origin: logic-unity, module LogicUnity.CrossRepo.RnAllRowCore313; 28 of 657 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Order.WellQuasiOrder
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Order
import Proofs.N61.StrictRows

/-! (Text of the whole file in the library; not everything it names is kept here.)

# All-row pure presentations agree with Carlson below `coreBound`

For any pure presentation `presents A false R` with `A 1` and `A 2`
(in particular the all-row presentation `presents (fun _ => True) false R`
of `OriginalProblems.Patterns.ii3 2`), no proper row `k ≥ 3` can have its
source below `coreBound`:

1. `rowTwo_between_of_rowOne`: `R 2 a c → R 1 y c → a ≤ y → y ≤ c → R 2 a y`.
2. `rowTwo_right_at_limit`: cofinal `R 2 a y` below a limit `c` implies `R 2 a c`.
3. `strict_higher_incoming_rowTwo`: every proper source `a < c` of `R j a c`
   (`j ≥ 3`) has cofinally many `w < a` with `R 2 w a`.
4. Hence `a` bounds a strictly increasing ω-chain of `R 2`-related ordinals.
5. Taking the least target `c` of a proper row `≥ 3`, below `c` rows 1 and 2
   agree with the two-row pure presentation (`RnWilken313.rows`), hence with
   Carlson's relations below `min c coreBound`. If `a < coreBound`, the ω-chain
   covers every `CoreSeed` below `a`, forcing `coreBound ≤ a`, contradiction.
6. Therefore `coreBound ≤ a < c` for every proper `R k a c` (`k ≥ 3`), so
   `coreBound < κ_{≥ 3}(R)`, all-row `CoreAgreement R` holds, and the first
   three conjuncts of `OriginalProblems.Patterns.ii3 2` follow.
-/

namespace LogicUnity.CrossRepo.RnAllRowCore313

open Classical OriginalProblems.Patterns Ordinal Proofs.N61

open scoped Ordinal

private abbrev O := Ordinal.{0}

/-- The target `c` of a proper `R j a c` (`j ≥ 2`) is also a limit ordinal. -/
theorem strict_row_target_isLimit {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (h2 : A 2) {j : ℕ} (hj : 2 ≤ j) (hJ : A j)
    {a c : O} (hac : a < c) (h : R j a c) :
    Order.IsSuccLimit c := by
  have hA := strict_row_source_isLimit hR (Nat.zero_lt_of_lt hj) hJ hac h
  have h2ac : R 2 a c := presented_row_down hR h2 hJ hj h
  rw [Ordinal.isSuccLimit_iff]
  refine ⟨by rintro rfl; exact not_lt_zero hac, ?_⟩
  rw [Order.isSuccPrelimit_iff_succ_lt]
  intro d hdc
  by_contra hge
  have hmax : ∀ z < c, z ≤ d := fun z hz => by
    have : Order.succ d = c := le_antisymm (Order.succ_le_of_lt hdc) (le_of_not_gt hge)
    exact Order.lt_succ_iff.mp (this ▸ hz)
  let ψ : Matrix := .le 0 1
  have hs : ψ.inScope ([1, 1].sum + 0) := by simp [ψ, Matrix.inScope]
  have hC : sigma R A b c ψ [1, 1] (fun _ => 0) :=
    sigma_two.mpr ⟨fun _ => d, fun _ => hdc, fun z hz => by
      simpa [ψ, Matrix.eval, push] using hmax (z 0) (hz 0)⟩
  have hIn := ((hR.2 2 (by decide) h2 a c).mp h2ac).2 [1, 1] (by simp) 0 ψ hs (fun _ => 0)
    (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) |>.mpr hC
  obtain ⟨e, he, hE⟩ := sigma_two.mp hIn
  have hsucc : Order.succ (e 0) < a := hA.isSuccPrelimit.succ_lt (he 0)
  have hle : Order.succ (e 0) ≤ e 0 := by
    simpa [ψ, Matrix.eval, push] using hE (fun _ => Order.succ (e 0)) (fun _ => hsucc)
  exact (Order.lt_succ (e 0)).not_ge hle

end LogicUnity.CrossRepo.RnAllRowCore313
