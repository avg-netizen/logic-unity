import LogicUnity.Lanes.OpusA4.Recalib
import LogicUnity.Lanes.AstraA3.NormalForm

/-! The interleaved chain below P₃ and the intrinsic reading of the two-marker values.

  Λ = h₁(0) < σ₁ < h₂(0) < σ₂ < h₃(0) < … → P₃,

where σ_{n+1} = Hier h_{n+1} 1 0 is the least fixed point of f_{n+1} (σ₁ = secondOrdinal),
and h_{n+1}(0) = lev f_n ω 0. The two-marker operator `twoValue` = B₂(B₂ g₀) = h₂ is the
f₁-analogue of `doubleAction`. -/
namespace LogicUnity.Lanes.OpusA4

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA5

/-- σ_{n+1}: the least fixed point of f_{n+1}. -/
noncomputable def sigma (n : ℕ) : O := Hier (h (n+1)) 1 0

theorem sigma_least (n : ℕ) : IsLeast {z : O | fam (n+1) z = z} (sigma n) := by
  have H := (cal (n+1)).nextFixed 0
  refine ⟨H.1.2,fun z hz => H.2 ⟨?_,hz⟩⟩
  have c := cal (n+1)
  exact c.positive.trans_le ((c.normal.monotone zero_le).trans_eq hz)

theorem sigma_zero : sigma 0 = secondOrdinal := rfl

theorem chain (n : ℕ) : h (n+1) 0 < sigma n ∧ sigma n < h (n+2) 0 := by
  refine ⟨(h_exp (n+1) _).trans_le ?_,?_⟩
  · change _ ≤ Hier (h (n+1)) 1 0
    rw [Hier_one]
    exact Ordinal.le_iSup (fun k : ℕ => (h (n+1))^[k] (0 : O)) 2
  have e : B 0 (h (n+1)) 0 = sigma n := by
    change Hier (h (n+1)) (ω^(0 : O)) 0 = _; rw [opow_zero]; rfl
  rw [h_succ (n+1),← e]
  exact strict_B (h_exp (n+1)) 0 (by decide : 0 < 2)

theorem sigma_lt_P3 (n : ℕ) : sigma n < B 3 (action 0) 0 :=
  (chain n).2.trans (h_lt_P3 (n+2))

theorem P3_eq_iSup_sigma : B 3 (action 0) 0 = ⨆ n : ℕ, sigma n := by
  apply le_antisymm
  · rw [P3_eq_iSup]
    exact Ordinal.iSup_le fun n => ((h_strict_index 0).monotone (Nat.le_succ n)).trans
      ((chain n).1.le.trans (Ordinal.le_iSup sigma n))
  · exact Ordinal.iSup_le fun n => (sigma_lt_P3 n).le

/-- The two-marker operator: twoValue s is the least z > s fixed by every level of the
hierarchy over f₁ below ω^ω^s; twoValue 0 = lev f₁ ω 0. -/
theorem twoValue_next (s : O) :
    IsLeast {z : O | s < z ∧ ∀ j < ω^ω^s, lev (fam 1) j z = z} (twoValue s) := by
  have H := B2_next (cal 1) s
  rwa [← h_succ 1] at H

theorem twoValue_zero : twoValue 0 = lev (fam 1) ω 0 := h_succ_zero 1

end LogicUnity.Lanes.OpusA4

#print axioms LogicUnity.Lanes.OpusA4.sigma_least
#print axioms LogicUnity.Lanes.OpusA4.chain
#print axioms LogicUnity.Lanes.OpusA4.P3_eq_iSup_sigma
#print axioms LogicUnity.Lanes.OpusA4.twoValue_next
#print axioms LogicUnity.Lanes.OpusA4.twoValue_zero
