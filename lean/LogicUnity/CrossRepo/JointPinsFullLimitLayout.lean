import LogicUnity.CrossRepo.JointPinsFullLimitBounded

/-!
# Realizing well-founded finite comparisons above a ground point

Take the least available value above all earlier readings with
parameters below the point. Two presentations related by insertion
have identical predecessors, hence identical values.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
    {a b c : Ω} {F G : Finset Ω} {x y : State Ω}


structure Layout (z : D.A) (g : Ω → State Ω → Ω) : Prop where
  high : ∀ a x, a < g a x
  mono : ∀ a x y, Below a x.1 → Less z x y → g a x < g a y
  along : ∀ a x b, g a (add z x b) = g a x

def choices (a : Ω) (x : State Ω) (f : ∀ y, Less z y x → Ω) :=
  {b | a < b ∧ ∀ y, Below a y.1 → ∀ u, f y u < b}

theorem has_choice (M : NormalMeasure Ω) (a : Ω) (x : State Ω) (f : ∀ y, Less z y x → Ω) :
    (choices a x f).Nonempty := by
  classical
  let V (y : State Ω) := if u : Less z y x then f y u else a
  obtain ⟨b,l,m⟩ := M.U.nonempty_of_mem (M.U.inter_mem (M.tail a) (big M a V))
  refine ⟨b,l,fun y h u => ?_⟩
  simpa only [V,dif_pos u] using m y h

theorem layout (M : NormalMeasure Ω) (w : WellFounded (Less (X:=Ω) z)) :
    ∃ g : Ω → State Ω → Ω, Layout z g := by
  let P (a : Ω) (x : State Ω) (f : ∀ y, Less z y x → Ω) :=
    wellFounded_lt.min (choices a x f) (has_choice M a x f)
  let g (a : Ω) := w.fix (P a)
  have eq (a x) : g a x = P a x (fun y _ => g a y) := w.fix_eq _ _
  have mem (a x) : g a x ∈ choices (z:=z) a x (fun y _ => g a y) := by
    conv_rhs => rw [eq]
    exact wellFounded_lt.min_mem _ _
  have small (a x) (b : Ω) (h : b ∈ choices (z:=z) a x (fun y _ => g a y)) : g a x ≤ b := by
    rw [eq]
    exact wellFounded_lt.min_le h
  refine ⟨g,fun a x => (mem a x).1,fun a x y l m => (mem a y).2 x l m,fun a x b => ?_⟩
  apply le_antisymm
  · apply small
    exact ⟨(mem a x).1,fun y l u => (mem a x).2 y l ((add_iff z b y x).mp u)⟩
  apply small
  exact ⟨(mem a (add z x b)).1,
    fun y l u => (mem a (add z x b)).2 y l ((add_iff z b y x).mpr u)⟩

namespace Layout
variable {g : Ω → State Ω → Ω} (v : Layout z g)
include v

theorem inc (l : Below a F) : StrictMono (fun i => g a (F,i)) :=
  fun i j b => v.mono a _ _ l ((fiber z F i j).mpr b)

theorem fresh_eq (h : b ∉ F) (i : ℕ) :
    g a (insert b F,step z (pos F b) i) = g a (F,i) := by
  rw [←fresh z h,v.along]

end Layout

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.has_choice
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.layout
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Layout.inc
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Layout.fresh_eq
