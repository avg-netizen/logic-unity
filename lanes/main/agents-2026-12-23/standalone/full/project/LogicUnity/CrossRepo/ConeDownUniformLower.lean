-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeDownUniformLower; 27 of 675 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.ConeBuchholzNCardinal

/-! # ConeDownUniformLower

4 of the 49 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeDownUniformLower:
`mem_fsN_exists`, `psiN_mono`.
-/

namespace LogicUnity.CrossRepo.ConeDownUniformLower

open Ordinal Order

open O6Gain2 (E ep)

open LogicUnity.CrossRepo.DotBuchholzReferenceSource

open LogicUnity.CrossRepo.DotBuchholzReference

open LogicUnity.CrossRepo.ConeBuchholzNCardinal

open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

section CollapseAbsorption

/-- Every operator in `psiStack N d` is `psiN N r` for some `N - d ≤ r < N`. -/
theorem mem_psiStack_iff {N : ℕ} :
    ∀ {d : ℕ} {f : O → O}, d ≤ N → f ∈ psiStack N d →
      ∃ r, N - d ≤ r ∧ r < N ∧ f = psiN N r := by
  intro d
  induction d with
  | zero => intro _ _ hf; simp [psiStack] at hf
  | succ d ih =>
    intro f hd hf
    rcases List.mem_cons.mp hf with rfl | htail
    · refine ⟨N - 1 - d, by omega, by omega, ?_⟩
      unfold psiN fsN
      have hsub : N - 1 - (N - 1 - d) = d := by omega
      rw [hsub]
    · obtain ⟨r, hr1, hr2, rfl⟩ := ih (by omega) htail
      exact ⟨r, by omega, hr2, rfl⟩

/-- Every operator in `fsN N k` (for `k < N`) is `psiN N r` for some `k < r < N`. -/
theorem mem_fsN_exists {N k : ℕ} (hkN : k < N) {f : O → O} (hf : f ∈ fsN N k) :
    ∃ r, k < r ∧ r < N ∧ f = psiN N r := by
  obtain ⟨r, hr1, hr2, rfl⟩ := mem_psiStack_iff (d := N - 1 - k) (by omega) hf
  exact ⟨r, by omega, hr2, rfl⟩

/-- Monotonicity of `psiN N j` in its ordinal argument. -/
theorem psiN_mono (N j : ℕ) {u v : O} (huv : u ≤ v) :
    psiN N j u ≤ psiN N j v := by
  have hs := psiN_spec N j v
  exact genPsi_le hs.1 (hs.2.2.down huv)

end CollapseAbsorption

end LogicUnity.CrossRepo.ConeDownUniformLower
