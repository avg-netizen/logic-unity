import LogicUnity.Lanes.AstraC3.Endpoints
import LogicUnity.Lanes.AstraC3.Rank

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

/-- Binary 0, binary 1, ternary 0, ternary 1, ternary 2, in that order. -/
def digitRanks (I : MatrixInterp 4) : List ℕ :=
  [.f,.t,.d0,.d1,.d2].map fun s => (leading I s).rank

/-- The nine remaining joint rank patterns. -/
def survivingRanks : List (List ℕ) := [
  [4,4,3,3,3],
  [4,3,4,3,3], [4,3,3,3,3],
  [3,4,3,3,4], [3,4,3,3,3],
  [3,3,4,3,3], [3,3,3,4,3], [3,3,3,3,4], [3,3,3,3,3]]

theorem rank_three_of_singular {M : Block} (hd : M.det = 0) (h3 : 3 ≤ M.rank) : M.rank = 3 := by
  obtain ⟨v,hv,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let K := LinearMap.ker M.mulVecLin
  have mem : v ∈ K := h0
  haveI : Nontrivial K := ⟨⟨⟨v,mem⟩,0,fun he => hv (congrArg Subtype.val he)⟩⟩
  have hp := Module.finrank_pos (R := ℝ) (M := K)
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + Module.finrank ℝ K = Module.finrank ℝ (Fin 4 → ℝ) at h
  rw [Module.finrank_fin_fun] at h
  omega

/-- A strict dimension-four interpretation must have one of the listed *original*
leading-block rank signatures. Membership makes no assertion of existence. -/
theorem strict_rank_signatures (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (hw : I.WeaklyOrients) {r} (hs : I.StrictlyOrients r) : digitRanks I ∈ survivingRanks := by
  let δ := fun s => (leading I s).det
  have rk {s : Sym} (h : δ s ≠ 0) : (leading I s).rank = 4 := by
    simpa using (leading I s).rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have sk {s : Sym} (h : δ s = 0) (hd : IsDigit s) : (leading I s).rank = 3 :=
    rank_three_of_singular h (strict_rank_ge_three I hw h00 hs hd)
  have no2 := fun (p : (δ .d0 ≠ 0 ∧ δ .d1 ≠ 0) ∨
      (δ .d0 ≠ 0 ∧ δ .d2 ≠ 0) ∨ (δ .d1 ≠ 0 ∧ δ .d2 ≠ 0)) =>
        no_strict_of_two_ternary I h00 hw p r hs
  obtain ⟨f,t⟩ | ⟨f,t,b,c⟩ | ⟨t,f,a,b⟩ | ⟨f,t,a,b,c⟩ := strict_singular_families I h00 hw hs
  · by_cases a : δ .d0 = 0 <;> by_cases b : δ .d1 = 0 <;> by_cases c : δ .d2 = 0
    · simp [digitRanks,survivingRanks,sk f trivial,sk t trivial,sk a trivial,sk b trivial,sk c trivial]
    · simp [digitRanks,survivingRanks,sk f trivial,sk t trivial,sk a trivial,sk b trivial,rk c]
    · simp [digitRanks,survivingRanks,sk f trivial,sk t trivial,sk a trivial,rk b,sk c trivial]
    · exact (no2 (Or.inr (Or.inr ⟨b,c⟩))).elim
    · simp [digitRanks,survivingRanks,sk f trivial,sk t trivial,rk a,sk b trivial,sk c trivial]
    · exact (no2 (Or.inr (Or.inl ⟨a,c⟩))).elim
    · exact (no2 (Or.inl ⟨a,b⟩)).elim
    · exact (no2 (Or.inl ⟨a,b⟩)).elim
  · by_cases a : δ .d0 = 0
    · simp [digitRanks,survivingRanks,rk f,sk t trivial,sk a trivial,sk b trivial,sk c trivial]
    · simp [digitRanks,survivingRanks,rk f,sk t trivial,rk a,sk b trivial,sk c trivial]
  · by_cases c : δ .d2 = 0
    · simp [digitRanks,survivingRanks,sk f trivial,rk t,sk a trivial,sk b trivial,sk c trivial]
    · simp [digitRanks,survivingRanks,sk f trivial,rk t,sk a trivial,sk b trivial,rk c]
  · simp [digitRanks,survivingRanks,rk f,rk t,sk a trivial,sk b trivial,sk c trivial]

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.strict_rank_signatures
