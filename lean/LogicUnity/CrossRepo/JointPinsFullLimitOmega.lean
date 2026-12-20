import LogicUnity.CrossRepo.JointPinsFullLimitChain

/-!
The first infinite comparison

On the natural numbers the chain using the first n+2 positions is
cofinal. The maps are precisely u₂, u₃, and their successors.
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

def series (p : ℕ → ℕ) (i : ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono _ (increasing z (p i))

theorem end_pos (n : ℕ) : pos (Finset.range n) n = n := by
  rw [pos,Finset.filter_eq_self.mpr (fun _ h => Finset.mem_range.mp h),Finset.card_range]

theorem initial_chain (b : ℕ) :
    Chain z (fun n => Finset.range (n+b)) (series z (· + b)) := by
  refine ⟨fun _ _ h => Finset.range_mono (Nat.add_le_add_right h _),fun n x => ?_⟩
  rw [show n+1+b=n+b+1 by omega,Finset.range_add_one,insert_any,
    included z (t:=(Finset.range (n+b),x)) (Finset.Subset.refl _),
    fresh z Finset.notMem_range_self,end_pos]
  rfl

theorem covers_range (b : ℕ) (F : Finset ℕ) : ∃ n, F ⊆ Finset.range (n+b) := by
  refine ⟨F.sup id + 1,fun i h => Finset.mem_range.mpr ?_⟩
  have : i ≤ F.sup id := Finset.le_sup (f:=id) h
  omega

theorem first (b : ℕ) :
    WellFounded (Less (X:=ℕ) z) ↔ WellFounded (Down (series z (· + b))) :=
  (initial_chain z b).cofinal (covers_range b)

theorem tails (a b : ℕ) :
    WellFounded (Down (series z (· + a))) ↔ WellFounded (Down (series z (· + b))) :=
  (first z a).symm.trans (first z b)


end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.initial_chain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.covers_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.tails
