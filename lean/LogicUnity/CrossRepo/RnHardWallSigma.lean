import LogicUnity.CrossRepo.RnHardWall
import LogicUnity.CrossRepo.RnLimitIterationCode

/-!
# σ = sup_n B(n) is the value of no valid finite code

Blueprint: `_Inbox/gemini/logic-unity/processed/2026-12-15-rn-universal-hard-wall-and-sigma-nonattainment.md` §4.
Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-HARDWALL-draft.md`.

* `iterationSup_not_valueIs`: in every pure presentation of rows `≤ 2`, the target limit
  `RnLimitIterationCode.iterationSup` is the canonical value of no valid code `pattern 2 c`.
* `no_E_continuous_value`: retaining the finite assignments `H(repeated 0 n) = B(n)` and
  imposing raw E-continuity at the next limit source forces a non-value there.
-/

namespace LogicUnity.CrossRepo.RnHardWallSigma

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnLimitRowCode
open LogicUnity.CrossRepo.RnLimitIterationSource
open LogicUnity.CrossRepo.RnLimitIterationCode
open LogicUnity.CrossRepo.RnHardWall

/-- **σ is not attained.** No valid pure order-two code has canonical value
`iterationSup = sup_n B(n)`. -/
theorem iterationSup_not_valueIs {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) : ¬ valueIs rows 2 c iterationSup :=
  not_valueIs_iSup_of_strictMono hR (show (1 : ℕ) ≤ 2 by decide) (fun _ _ hk => hk)
    (value_strictMono hR) (fun j => ⟨encode j, encode_pattern j, encode_value_spec hR j⟩) hc

/-- `iterationSup` is a strict limit of hard walls. -/
theorem iterationSup_isLimitOfHardWalls {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    IsLimitOfHardWalls rows iterationSup :=
  isLimitOfHardWalls_iSup (value_strictMono hR) fun j =>
    hardWall_of_valueIs hR (show (1 : ℕ) ≤ 2 by decide) (fun _ _ hk => hk)
      (encode_pattern j) (encode_value_spec hR j)

/-- **E-continuity obstruction.** With the retained finite assignments, raw E-continuity at
the next limit source is incompatible with landing on the value of any valid code. -/
theorem no_E_continuous_value {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ¬ ∃ H : Ord → Ord,
      (∀ n, H (U.t (repeated 0 n)) = value n) ∧
      H (U.t (source 1)) = (⨆ m : ℕ, H (U.t (U.E (m+1) (source 1)))) ∧
      ∃ c, pattern 2 c ∧ valueIs rows 2 c (H (U.t (source 1))) := by
  rintro ⟨H, hfinite, hE, c, hc, hcv⟩
  rw [E_continuity_forces_iterationSup hR hfinite hE] at hcv
  exact iterationSup_not_valueIs hR hc hcv

end LogicUnity.CrossRepo.RnHardWallSigma
