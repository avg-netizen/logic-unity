import LogicUnity.CrossRepo.RealizeRestrictionTotal
import LogicUnity.CrossRepo.RealizeRestrictionGraph

/-!
# Every finite set of holes occurs among the compiler expressions

This is an assertion about Code. Filtering one finite row gives a
construction, with a leading shift to handle a hole at zero. No claim
that the auxiliary row itself belongs to a valid tape is needed.
-/

namespace LogicUnity.CrossRepo.RealizeRestriction

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    (C : ComposeLaws E) (j : E.A) {a b : Code} {i k n m p : ℕ}

local notation "κ" => kappa E j

def roof (F : Finset ℕ) := F.sup id + 1

def keep (F : Finset ℕ) := (List.range (roof F + 1)).filter fun i => i ∉ F

theorem keep_increasing (F : Finset ℕ) : (keep F).Pairwise (· < ·) :=
  List.pairwise_lt_range.sublist (List.filter_sublist ..)

theorem kept {F : Finset ℕ} : i ∈ keep F ↔ i ≤ roof F ∧ i ∉ F := by
  simp [keep]

theorem below_top {F : Finset ℕ} (h : i ∈ F) : i < roof F :=
  Nat.lt_succ_of_le (Finset.le_sup (f:=id) h)

theorem hole_keep {F : Finset ℕ} (z : 0 ∉ F) : Hole (keep F) i ↔ i ∈ F := by
  constructor
  · rintro ⟨u,_,b,g,l⟩
    exact by_contra fun h => u (kept.mpr ⟨l.le.trans (kept.mp g).1,h⟩)
  intro m
  have r : roof F ∉ F := fun b => lt_irrefl _ (below_top b)
  exact ⟨fun h => (kept.mp h).2 m,⟨0,kept.mpr ⟨Nat.zero_le _,z⟩,
    Nat.pos_of_ne_zero (fun h => z (h ▸ m))⟩,_,kept.mpr ⟨le_rfl,r⟩,below_top m⟩

def avoiding (F : Finset ℕ) (l : ℕ) : Code :=
  .comp (compile (keep (F.image Nat.succ),l)) .gen

theorem avoiding_iff (F : Finset ℕ) (h : 0 < n) (i : ℕ) :
    Hit E j (eval C j (avoiding F n)) i ↔ i ∉ F := by
  have z : 0 ∉ F.image Nat.succ := by simp
  rw [avoiding,eval,Hit,C.act_comp]
  change Hit E j (eval C j (compile (keep (F.image Nat.succ),n))) (i+1) ↔ _
  rw [compiled_iff C j (keep_increasing _) h,hole_keep z]
  simp

theorem avoiding_weight (F : Finset ℕ) (h : 0 < n) :
    weight (avoiding F n) = n+1 := by
  rw [avoiding,weight,length_compile _ h,weight]

theorem holes_exact (A : Set ℕ) :
    (∃ w : Code, ∀ i, ¬Hit E j (eval C j w) i ↔ i ∈ A) ↔ A.Finite := by
  constructor
  · rintro ⟨w,t⟩
    refine (Set.finite_Iio (cutoff w)).subset fun i m => ?_
    exact lt_of_not_ge fun h => (t i).mpr m (tail_hit C j w h)
  intro h
  exact ⟨avoiding h.toFinset 1,fun i => by rw [avoiding_iff C j _ Nat.one_pos,not_not,h.mem_toFinset]⟩

theorem holes_one {F : Finset ℕ} (h : 0 ∉ F) :
    ∃ w : Code, weight w = 1 ∧ ∀ i, ¬Hit E j (eval C j w) i ↔ i ∈ F := by
  refine ⟨compile (keep F,1),length_compile _ Nat.one_pos,fun i => ?_⟩
  rw [compiled_iff C j (keep_increasing _) Nat.one_pos,hole_keep h,not_not]

end LogicUnity.CrossRepo.RealizeRestriction

#print axioms LogicUnity.CrossRepo.RealizeRestriction.hole_keep
#print axioms LogicUnity.CrossRepo.RealizeRestriction.avoiding_iff
#print axioms LogicUnity.CrossRepo.RealizeRestriction.avoiding_weight
#print axioms LogicUnity.CrossRepo.RealizeRestriction.holes_exact
#print axioms LogicUnity.CrossRepo.RealizeRestriction.holes_one
