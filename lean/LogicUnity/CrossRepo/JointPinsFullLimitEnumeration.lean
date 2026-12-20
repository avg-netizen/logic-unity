import LogicUnity.CrossRepo.JointPinsFullLimitOmega

/-!
All countable tests as ordinary iteration tests

Each bijection enumerating an infinite countable well-order selects
a succession of positions in which to insert a new point.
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
variable {X : Type v} [LinearOrder X] {Y : Type*} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

open RealizeOrderLimit (advance advance_before advance_step leg Down wf_iff compare_lt)
variable {c : ℕ → Finset X} {d : ℕ → ℕ ↪o ℕ}

def window (e : ℕ ≃ X) (n : ℕ) := (Finset.range n).image e
def order (e : ℕ ≃ X) (n : ℕ) := pos (window e n) (e n)

theorem at_step (e : ℕ ≃ X) (n : ℕ) : window e (n+1) = insert (e n) (window e n) := by
  rw [window,Finset.range_add_one,Finset.image_insert,window]

theorem outside (e : ℕ ≃ X) (n : ℕ) : e n ∉ window e n := by
  intro l
  obtain ⟨i,m,b⟩ := Finset.mem_image.mp l
  exact (Finset.mem_range.mp m).ne (e.injective b)

theorem window_chain (e : ℕ ≃ X) : Chain z (window e) (series z (order e)) := by
  refine ⟨fun _ _ h => Finset.image_mono e (Finset.range_mono h),fun n x => ?_⟩
  rw [at_step,insert_any,included z (t:=(window e n,x)) (Finset.Subset.refl _),
    fresh z (outside e n)]
  rfl

theorem covers (e : ℕ ≃ X) (F : Finset X) : ∃ n, F ⊆ window e n := by
  obtain ⟨n,u⟩ := covers_range 0 (F.image e.symm)
  refine ⟨n,fun i a => Finset.mem_image.mpr ⟨e.symm i,?_,e.apply_symm_apply _⟩⟩
  exact u (Finset.mem_image_of_mem _ a)

theorem by_order (e : ℕ ≃ X) :
    WellFounded (Less (X:=X) z) ↔ WellFoundedLT (RealizeOrderLimit.Limit (series z (order e))) :=
  ((window_chain z e).cofinal (covers e)).trans (wf_iff _).symm

theorem small [Finite X] : WellFounded (Less (X:=X) z) := by
  letI := Fintype.ofFinite X
  let f (x : State X) := (grow z Finset.univ x).2
  exact Subrelation.wf (fun {x y} u =>
    (common z (Finset.subset_univ x.1) (Finset.subset_univ y.1)).mp u)
    (InvImage.wf f wellFounded_lt)

def Enumerated (P : (ℕ → ℕ) → Prop) :=
  ∀ (X : Type) [LinearOrder X] [WellFoundedLT X] (e : ℕ ≃ X), P (order e)

theorem all_orders : CountableTest z ↔
    Enumerated (fun p => WellFoundedLT (RealizeOrderLimit.Limit (series z p))) := by
  constructor
  · intro h X _ _ e
    haveI : Countable X := e.symm.injective.countable
    exact (by_order z e).mp (h X)
  intro h X _ _ _
  rcases finite_or_infinite X with l|l
  · exact small z
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α:=ℕ) (β:=X)
  exact (by_order z e).mpr (h X e)

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.window_chain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.covers
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.by_order
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.all_orders
