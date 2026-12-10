import LogicUnity.Lanes.OpusA.ReachGammaJ
import LogicUnity.Lanes.OpusA.BridgeReflect
import LogicUnity.TrackA.BridgeGadget
import Proofs.N27.Presents

/-!
# LogicUnity.Lanes.OpusA.BridgeGamma

Both sides at `Γ₀`: the application side is `BridgeGadget.bridge_gadget_gamma0` (the rows
of the Γ₀ unit have Qi's rank `Γ₀`); the reflection side is `gamma_zero_le_of_gadget`
(every realization of the gadget `a ≤₁ c`, `b ≤₁ c`, `c = b + a` has `Γ₀ ≤ a`).
-/

namespace LogicUnity.Lanes.OpusA

open OriginalProblems.Patterns Ordinal Order LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA

/-- **Two-sided at `Γ₀`** (reflection side as a lower bound). -/
theorem bridge_gamma0 :
    HasRankRaw (pat5 (LogicUnity.TrackA.place5 (gadgetTermSucc 1 []))) (Γ₀ : Ordinal.{0}) ∧
    ∀ (allowed : ℕ → Prop) (R : Rows), presents allowed true R → allowed 1 →
      ∀ a b : Ord, 0 < a → a < b → R 1 a (b + a) → R 1 b (b + a) → Γ₀ ≤ a :=
  ⟨bridge_gadget_gamma0, fun _ _ hR h1 _ _ ha hab hA hB =>
    (gamma_zero_le_of_gadget hR h1 ha hab hA hB).2⟩

theorem veblenWith_scale_one_eq_gamma : veblenWith (scale 1) 1 = gamma := by
  rw [veblenWith_one (calibrates 1).normal]
  rfl

/-- `φ(1,1,0) = veblenWith f₁ 2 0` is at most every fixed point of `Γ`. -/
theorem veblenWith_two_le_of_gamma_fix {a : Ord} (h : gamma a = a) :
    veblenWith (scale 1) (1 + 1) 0 ≤ a := by
  rw [veblenWith_add_one (calibrates 1).normal, veblenWith_scale_one_eq_gamma, deriv_zero_right]
  exact nfp_le_fp monotone_gamma (by simp) h.le

/-- **Two-sided at `φ(1,1,0)`**: the rows `gadgetTermSucc 1 [0]` (one pending marker, one bare
marker, a limit row) have rank `veblenWith f₁ 2 0`; every realization of `G` with
`a ≤₁ b + a + a` has `Γ_a = a`, hence `veblenWith f₁ 2 0 ≤ a`. -/
theorem bridge_gamma_fix :
    HasRankRaw (pat5 (LogicUnity.TrackA.place5 (gadgetTermSucc 1 [0])))
        (veblenWith (scale 1) (1 + 1) 0) ∧
    ∀ (allowed : ℕ → Prop) (R : Rows), presents allowed true R → allowed 1 →
      ∀ a b : Ord, 0 < a → a < b → R 1 a (b + a + a) → R 1 b (b + a) →
        gamma a = a ∧ veblenWith (scale 1) (1 + 1) 0 ≤ a := by
  refine ⟨?_, fun _ _ hR h1 _ _ ha hab hA hB =>
    ⟨gamma_eq_self_of_gadget_two hR h1 ha hab hA hB,
      veblenWith_two_le_of_gamma_fix (gamma_eq_self_of_gadget_two hR h1 ha hab hA hB)⟩⟩
  have := bridge_gadget_succ 1 [0] (by
    simp only [shapeOrd, Nat.cast_zero, opow_zero, add_zero]
    exact fun h => absurd (omega0_le_of_isSuccLimit h) (not_le.2 one_lt_omega0))
  simpa [shapeOrd] using this

theorem levelJ_one_scale {allowed : ℕ → Prop} {R : Rows} (hR : presents allowed true R)
    (h1 : allowed 1) : LevelJ R (scale 1) 1 := by
  intro u v W hu huv hv hvW h
  rw [Nat.cast_one, veblenWith_scale_one_eq_gamma]
  exact mem_range_gamma_of_partner hR h1 hu huv hv (by simpa using hvW) h

/-- **The gadget row `top = b + a·(m+1)`**: `veblenWith f₁ (m+1) 0 ≤ a`. -/
theorem veblenWith_le_of_gadget_row {allowed : ℕ → Prop} {R : Rows}
    (hR : presents allowed true R) (h1 : allowed 1) (m : ℕ) {a b : Ord} (ha : 0 < a)
    (hab : a < b) (hA : R 1 a (b + a * ((m + 1 : ℕ) : Ord))) (hB : R 1 b (b + a)) :
    veblenWith (scale 1) ((m + 1 : ℕ) : Ord) 0 ≤ a := by
  obtain ⟨ζ, rfl⟩ := levelJ_all hR h1 (calibrates 1).normal (levelJ_one_scale hR h1) m a b
    (b + a * ((m + 1 : ℕ) : Ord)) ha hab hB le_rfl hA
  exact (veblenWith_le_veblenWith_iff_right (calibrates 1).normal).2 (by simp)

/-- **Two-sided, the gadget row `top = b + a·(m+1)`** (A-R36 §5 with one pending marker):
the rows `gadgetTermSucc 1 (replicate m 0)` have rank `veblenWith f₁ (m+1) 0`, and every
realization has `veblenWith f₁ (m+1) 0 ≤ a`.  `m = 0` is `Γ₀`. -/
theorem bridge_gadget_row (m : ℕ) :
    HasRankRaw (pat5 (LogicUnity.TrackA.place5 (gadgetTermSucc 1 (List.replicate m 0))))
        (veblenWith (scale 1) ((m + 1 : ℕ) : Ordinal.{0}) 0) ∧
    ∀ (allowed : ℕ → Prop) (R : Rows), presents allowed true R → allowed 1 →
      ∀ a b : Ord, 0 < a → a < b → R 1 a (b + a * ((m + 1 : ℕ) : Ord)) → R 1 b (b + a) →
        veblenWith (scale 1) ((m + 1 : ℕ) : Ord) 0 ≤ a := by
  refine ⟨?_, fun _ _ hR h1 _ _ ha hab hA hB =>
    veblenWith_le_of_gadget_row hR h1 m ha hab hA hB⟩
  have := bridge_gadget_succ 1 (List.replicate m 0)
    (by rw [shapeOrd_replicate_zero]; exact not_isSuccLimit_natCast m)
  rwa [shapeOrd_replicate_zero, ← Nat.cast_one (R := Ordinal), ← Nat.cast_add,
    add_comm 1 m] at this

/-- The same for the canonical additive rows of order one. -/
theorem canon_gamma_zero_le_of_gadget {a b : Ord} (ha : 0 < a) (hab : a < b)
    (hA : Proofs.N27.canon (· ≤ 1) true 1 a (b + a))
    (hB : Proofs.N27.canon (· ≤ 1) true 1 b (b + a)) : Γ₀ ≤ a :=
  (gamma_zero_le_of_gadget (Proofs.N27.presents_canon (· ≤ 1) true) (le_refl (1 : ℕ)) ha hab hA hB).2

end LogicUnity.Lanes.OpusA

#print axioms LogicUnity.Lanes.OpusA.bridge_gamma0
#print axioms LogicUnity.Lanes.OpusA.canon_gamma_zero_le_of_gadget
#print axioms LogicUnity.Lanes.OpusA.bridge_gamma_fix
#print axioms LogicUnity.Lanes.OpusA.bridge_gadget_row
