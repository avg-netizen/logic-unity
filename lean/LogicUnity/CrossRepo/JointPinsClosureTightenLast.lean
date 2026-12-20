import LogicUnity.CrossRepo.JointPinsClosureMarkLast

/-!
# Changing the source roof over its last proper pin

An input immediately preceding the roof leaves no further elements
to map. Every response can therefore be bounded at any value above
its paired source.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {i : ℕ}

theorem tighten_last (e : E n x y) (j : i < n) (s : y i ⋖ y n)
    (l : x i < a) (k : a ≤ y n) :
    E n (Function.update x n a) y := by
  classical
  have A (r) (m : r < n) : x r < a := by
    by_cases b : r = i
    · exact (congrArg x b).trans_lt l
    have h := last_index e.shape j s m.le (e.shape.right _ _ m le_rfl) b
    exact (e.shape.left _ _ h j.le).trans l
  refine unfold_E.mpr ⟨⟨?_,e.shape.right,?_⟩,?_⟩
  · intro u v h m
    rw [Function.update_of_ne (h.trans_le m).ne]
    rcases m.eq_or_lt with rfl|m
    · rw [Function.update_self]
      exact A _ h
    rw [Function.update_of_ne m.ne]
    exact e.shape.left _ _ h m.le
  · intro u h
    rcases h.eq_or_lt with rfl|h
    · rw [Function.update_self]
      exact k
    rw [Function.update_of_ne h.ne]
    exact e.shape.le _ h.le
  intro F low
  obtain ⟨f,H⟩ := e.respond (insert (y i) F) (by
    intro z m
    exact (Finset.mem_insert.mp m).elim (fun b => b.trans_lt s.lt) (low _))
  have Z := Finset.subset_insert (y i) F
  have B := H.pin _ j.le (Finset.mem_insert_self _ _)
  refine ⟨f,fun _ m _ h => H.mono _ (Z m) _ (Z h),?_,?_,?_,?_⟩
  · rw [Function.update_of_ne (Nat.zero_lt_of_lt j).ne]
    exact fun _ m => H.fix _ (Z m)
  · intro u h m
    have b := h.lt_of_ne fun h => (low _ m).ne (congrArg y h)
    rw [Function.update_of_ne b.ne]
    exact H.pin _ h (Z m)
  · intro z m
    rw [Function.update_self]
    rcases (s.le_of_lt (low _ m)).eq_or_lt with rfl|h
    · exact B.trans_lt l
    exact (H.mono _ (Z m) _ (Finset.mem_insert_self _ _) h).trans (B.trans_lt l)
  exact fun _ _ _ a m => H.keep _ _ _ a (fun _ j => ⟨Z (m _ j).1,Z (m _ j).2⟩)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.tighten_last
