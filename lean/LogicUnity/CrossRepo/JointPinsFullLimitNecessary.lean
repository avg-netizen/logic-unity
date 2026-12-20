import LogicUnity.CrossRepo.JointPinsFullLimitPad

/-!
# Necessity of well-foundedness over all well-orders

Read an index at a finite support by embedding the old iteration
into the iteration indexed by the support order followed by an
infinite tail. Extending the support does not change the reading.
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
variable {X : Type} [LinearOrder X] {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
  {e : ℕ → IterUlt M} {a : X} {F G : Finset X} {x y : State X}
open MixedIter (liftIndex lift_comp Power prefixIso prefix_shift)


noncomputable def value (e : ℕ → I) (x : State X) : Power M (X ⊕ₗ ℕ) :=
  liftIndex M (embed x.1) (prefixIso M (e x.2))

variable (t : Tracks Set.univ D z e)
include t

theorem add_value (x : State X) (a : X) : value e (add z x a) = value e x := by
  rcases x with ⟨F,i⟩
  by_cases h : a ∈ F
  · rw [present z h]
  rw [fresh z h]
  change liftIndex M (embed (insert a F)) (prefixIso M (e (D.act (uWord D z (pos F a)) i))) =
    liftIndex M (embed F) (prefixIso M (e i))
  rw [t.keeps _ (Set.mem_univ _),omitSlot,prefix_shift,←lift_comp,embed_insert h]

theorem grow_value (F : Finset X) (x : State X) : value e (grow z F x) = value e x := by
  induction F using Finset.induction_on with
  | empty => rw [empty]
  | insert a F _ ih => rw [insert_any,add_value t,ih]

theorem same_base (h : x.1 = y.1) :
    value e x < value e y ↔ x.2 < y.2 := by
  rw [value,value,h,OrderEmbedding.lt_iff_lt,(prefixIso M).lt_iff_lt,t.mono.lt_iff_lt]

theorem reflects (x y : State X) :
    value e x < value e y ↔ Less z x y := by
  let F := x.1 ∪ y.1
  rw [←grow_value t F x,←grow_value t F y,same_base t]
  · rfl
  rw [support,support,Finset.union_eq_left.mpr (show x.1 ⊆ F from Finset.subset_union_left),
    Finset.union_eq_left.mpr (show y.1 ⊆ F from Finset.subset_union_right)]

theorem necessary : Sound z := by
  intro X _ _
  haveI : WellFoundedLT (X ⊕ₗ ℕ) := ⟨Sum.lex_wf (wellFounded_lt (α:=X)) (wellFounded_lt (α:=ℕ))⟩
  have w := (wellFounded_lt (α:=Power M (X ⊕ₗ ℕ))).onFun (f:=value (X:=X) e)
  exact w.mono fun x y h => (reflects t x y).mpr h

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.add_value
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.grow_value
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.reflects
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.necessary
