import LogicUnity.CrossRepo.JointPinsFullLimitMap
import LogicUnity.CrossRepo.RealizeOrderLimit

/-!
Chains through the finite comparisons

Restrict to any increasing sequence of finite supports. When the
sequence is cofinal the usual direct limit gives the exact test.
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

structure Chain (c : ℕ → Finset X) (d : ℕ → ℕ ↪o ℕ) : Prop where
  mono : Monotone c
  bond (n x : ℕ) : (grow z (c (n+1)) (c n,x)).2 = d n x

namespace Chain
variable {z} (h : Chain z c d)
include h

theorem transport (l : i ≤ j) (x : ℕ) :
    grow z (c j) (c i,x) = (c j,RealizeOrderLimit.advance d i x j) := by
  induction j, l using Nat.le_induction with
  | base =>
    rw [advance_before d i x le_rfl]
    exact included z (Finset.Subset.refl _)
  | succ j hj ih =>
    have ij : c j ⊆ c (j+1) := h.mono (Nat.le_succ _)
    rw [←twice z ij,ih,advance_step d _ _ hj]
    exact Prod.ext ((support z _ _).trans (Finset.union_eq_left.mpr ij)) (h.bond _ _)

theorem down (w : WellFounded (Less (X:=X) z)) : WellFounded (Down d) := by
  let p : ℕ × ℕ → State X := fun b => (c b.1,b.2)
  refine Subrelation.wf ?_ (InvImage.wf p w)
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,r⟩
  change j ≤ i at l
  change Less z (c i,x) (c j,y)
  rw [common z (F:=c i) (Finset.Subset.refl _) (h.mono l),h.transport l,
    h.transport (i:=i) le_rfl,advance_before _ _ _ le_rfl]
  exact r

theorem grow_later (l : x.1 ⊆ c i) (r : i ≤ j) :
    (grow z (c j) x).2 = RealizeOrderLimit.advance d i (grow z (c i) x).2 j := by
  have E : grow z (c i) x = (c i,(grow z (c i) x).2) :=
    Prod.ext ((support z _ _).trans (Finset.union_eq_left.mpr l)) rfl
  have eq := h.transport r (grow z (c i) x).2
  rw [←E,twice z (h.mono r)] at eq
  exact congrArg Prod.snd eq

theorem compare (l : x.1 ⊆ c i) (r : y.1 ⊆ c j) :
    Less z x y ↔ leg d i (grow z (c i) x).2 < leg d j (grow z (c j) y).2 := by
  have u := le_max_left i j
  have v := le_max_right i j
  rw [compare_lt,common z (l.trans (h.mono u)) (r.trans (h.mono v)),
    h.grow_later l u,h.grow_later r v]

theorem cofinal (e : ∀ F : Finset X, ∃ i, F ⊆ c i) :
    WellFounded (Less (X:=X) z) ↔ WellFounded (Down d) := by
  refine ⟨h.down,fun w => ?_⟩
  haveI := (wf_iff d).mpr w
  choose f hf using e
  let p (t : State X) := leg d (f t.1) (grow z (c (f t.1)) t).2
  exact Subrelation.wf (fun {x y} u => (h.compare (hf x.1) (hf y.1)).mp u)
    (InvImage.wf p wellFounded_lt)

end Chain

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Chain.transport
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Chain.down
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Chain.grow_later
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Chain.compare
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Chain.cofinal
