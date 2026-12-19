import LogicUnity.CrossRepo.JointPinsLowMotion

/-!
# A single-roof rigidity test for stage one

Under supply of the full finite charts, a strict gap forces a
width-two motion at stage one. Both last coordinates are exactly
stage one. In particular, if every point is pinned from below
within stage one, then stage one is already the core.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)

def Rigid (z a : Ω) := ∀ p q, ¬ Motion z a p q

theorem pinned_rigid (t : Ω) (h : PinnedDownBelow t) (z : Ω) : Rigid z t := by
  intro p q e
  have d : p = q := pinnedBelowBelow_rigid_at (h _ e.hi) e.2 rfl (i:=1) (by omega) rfl
  exact e.1.ne d

theorem at_reached (z : Rigid (o) a) (r : Reach a (y n))
    (e : E n x y) (b : i < n) (l : y i < a) : x i = y i :=
  (e.shape.le i b.le).eq_or_lt.resolve_right (fun d => z _ _ (descend hreg e r b l d))

theorem first_step (r : Rigid (o) S)
    (prev : ∀ d < c, S ≤ d → Reach S d) {A : Finset Ω} {g : Ω → Ω}
    (h : HighCopy S A g) (low : ∀ p ∈ A, p < c) :
    Response 0 (fun _ => S) (fun _ => c) E E A g := by
  refine ⟨h.mono,h.fix,fun _ _ m => (lt_irrefl c (low c m)).elim,h.bound,?_⟩
  intro m x y e f
  apply h.keeps hreg e f
  intro q i b l
  exact at_reached hreg r (prev _ (low _ (f m le_rfl).2) q) e b l

include u

theorem core (r : Rigid (o) S) : Core S := by
  suffices z : ∀ c, S ≤ c → Reach S c from fun c b => z c b.le
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro q
    refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => q⟩,?_⟩
    intro A low
    obtain ⟨g,h⟩ := high hreg u A
    exact ⟨g,first_step hreg r ih h low⟩

theorem close (r : Rigid (o) S) : S = C :=
  (iterCore_eq_coreLimit_iff_core hreg 1).mpr (core hreg u r)

theorem gap_motion (gap : S < C) : ∃ p q, Motion (o) S p q := by
  by_contra! h
  exact gap.ne (close hreg u h)

theorem gap_unpinned (gap : S < C) :
    ∃ p q, Motion (o) S p q ∧ ¬PinnedBelowBelow S q := by
  obtain ⟨p,q,e⟩ := gap_motion hreg u gap
  exact ⟨p,q,e,fun h => e.1.ne (pinnedBelowBelow_rigid_at h e.2 rfl (i:=1) (by omega) rfl)⟩

theorem of_pinned (h : PinnedDownBelow S) : S = C :=
  close hreg u (pinned_rigid S h _)

omit u in
theorem measure_close {Λ : Type v} [LinearOrder Λ] [WellFoundedLT Λ]
    (U : NormalMeasure Λ) (r : Rigid (o) S) : S = C := close hreg (of_measure hreg U) r


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.pinned_rigid
#print axioms LogicUnity.CrossRepo.JointPinsRoom.at_reached
#print axioms LogicUnity.CrossRepo.JointPinsRoom.first_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.core
#print axioms LogicUnity.CrossRepo.JointPinsRoom.close
#print axioms LogicUnity.CrossRepo.JointPinsRoom.gap_motion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.gap_unpinned
#print axioms LogicUnity.CrossRepo.JointPinsRoom.of_pinned
#print axioms LogicUnity.CrossRepo.JointPinsRoom.measure_close
