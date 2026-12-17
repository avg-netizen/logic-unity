import LogicUnity.CrossRepo.SubtleCompletionChart
import LogicUnity.CrossRepo.SubtleIneffable

/-! One level of completion from an ineffable cardinal.

If κ is (N+1)-ineffable there is one chart below κ on which every increasing list of
at most `N + 1` chart points is a fact of every step, and every completion request at a
chart list of step `l ≥ 2` with `3l ≤ N` is answered (one level). -/

namespace LogicUnity.CrossRepo.SubtleCompletion

open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion

theorem single_completion_of_homog {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] {N : ℕ}
    (H : Homog Ω N) : ∃ X : ℕ → Ω,
      (∀ (L : List ℕ) (l : ℕ), L.Pairwise (· < ·) → (∀ i ∈ L, i ≤ N) → 0 < l → l < L.length →
        Act (L.map X) l) ∧
      ∀ (I M : List ℕ) (l : ℕ), 2 ≤ l → I.length = 2 * l + 1 → M.length = l →
        (I ++ M).Pairwise (· < ·) → (∀ i ∈ I ++ M, i ≤ N) → ∀ us : List Ω,
        Req (I.map X) l us → ImageAt (system Ω) (I.map X) l us := by
  obtain ⟨X, hX⟩ := H chartAssign
  exact ⟨X, fun L l inc bd lp fit => act_chart (homog_types hX) inc bd lp fit,
    fun I M l l2 lI lM inc bd us r => image_chart hX l2 lI lM inc bd r⟩

end LogicUnity.CrossRepo.SubtleCompletion

#print axioms LogicUnity.CrossRepo.SubtleCompletion.single_completion_of_homog
