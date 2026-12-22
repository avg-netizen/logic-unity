import LogicUnity.CrossRepo.DotJointPinsReachLimitOutwardExact

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitOutwardProjection
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsRoom JointPinsSlidingDichotomy JointPinsFiniteGapRigidity
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b w v : Ω} {n i j : ℕ} {x y : ℕ → Ω}

include hreg in
/-- Projection from an arbitrary moving row uses the actual
responses, so no hypothesis of a fixed earlier prefix is needed. -/
theorem proper_move_projects_at_same_roof
    (e : E n x y) (I : i < n) (X : x i = a) (Y : y i = w) (L : a < w) (B : o < a) :
    Motion (o) (y n) a w := by
  classical
  have WR := Y.symm.trans_lt (e.shape.right _ _ I le_rfl)
  have AR := L.trans WR
  refine ⟨L,unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩⟩
  · intro i j h r
    have I : i ≤ 2 := h.le.trans r
    interval_cases i <;> interval_cases j
    exacts [B,B.trans AR,AR]
  · intro i j h r
    have I : i ≤ 2 := h.le.trans r
    interval_cases i <;> interval_cases j
    exacts [B.trans L,B.trans AR,WR]
  · intro j h
    interval_cases j
    exacts [le_rfl,L.le,le_rfl]
  intro F LF
  let G := ({o,w} : Finset Ω) ∪ F
  obtain ⟨f,P⟩ := e.respond G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m
    exacts [B.trans AR,WR,LF _ m])
  have S : F ⊆ G := Finset.subset_union_right
  have oG : o ∈ G := by simp [G]
  have wG : w ∈ G := by simp [G]
  refine ⟨f,fun _ m _ b => P.mono _ (S m) _ (S b),?_,?_,
    fun z m => (P.bound z (S m)).trans_le (e.shape.le _ le_rfl),?_⟩
  · exact fun z _ H => ((botElem_le hreg z).not_gt H).elim
  · intro j r m
    interval_cases j
    · exact response_bot hreg e P oG
    · exact (congrArg f Y).symm.trans ((P.pin _ I.le (Y.symm ▸ wG)).trans X)
    exact (lt_irrefl _ (LF _ m)).elim
  · intro n x y E On
    exact P.keep _ _ _ E (fun j b => ⟨S (On _ b).1,S (On _ b).2⟩)

#print axioms proper_move_projects_at_same_roof
end LogicUnity.CrossRepo.DotJointPinsReachLimitOutwardProjection
