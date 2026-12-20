import LogicUnity.CrossRepo.JointPinsFullCriticalBasis

/-!
# A single initial change for a bounded tree of raw calls

Use only the first word in the given deck. Its second iterate in the
right-nested family preserves positions zero and one. Repetition moves
position two out just far enough for the whole tree.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
open Proofs.III25 RealizeAbstractRestriction
namespace Critical
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open AppMixedSuffix RawTransientClosure RawCallOrder RealizeQiTrace
open RealizeQiProcess (rowCode)
open RealizeQiSource
variable {α : Type v} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra.{v,w} α}
variable {C : ComposeLaws E} {j : E.A} {P Q : Pat} {D : Deck}
  {W : ℕ → Code} {b : ℕ → α}

def stretch (x : Code) (D : Deck) : ℕ → Deck
  | 0 => D
  | n+1 => RealizeQiTrace.push (usingWord x (orbitWord 2)) (stretch x D n)

def reserve (D : Deck) := stretch (rowCode D 0) D

def budgeted (P : Pat) (D : Deck) (n : ℕ) :=
  path (auxiliary (rowCode D 0)) P (reserve D n)

theorem stretch_eq (C : ComposeLaws E) (j : E.A) (x : Code) (D : Deck) (n i : ℕ) :
    (interpret C j (stretch x D (n+1))).1 i =
      E.act (uWord E (eval C j x) 2) ((interpret C j (stretch x D n)).1 i) := by
  rw [← eval_orbit C (eval C j x) 2,←evaluated]
  exact E.crit_app _ _

theorem prepared (h : Realized C j P D) (n : ℕ) :
    Realized C j P (reserve D n) ∧ BaseFit C j (reserve D n) (kappa E (eval C j (rowCode D 0))) ∧
    (interpret C j (reserve D n)).1 2 = kappa E (eval C j (rowCode D 0)) (n+2) := by
  unfold reserve
  induction n with
  | zero => exact ⟨h,fun i l => basis h i (by omega),basis h 2 le_rfl⟩
  | succ n ih =>
    refine ⟨ih.1.push _,?_,?_⟩
    · intro i l
      rw [stretch_eq,ih.2.1 i l,orbit_shift,if_pos (by omega)]
    · rw [stretch_eq,ih.2.2,orbit_shift,if_neg (by omega)]

theorem tree (h : Realized C j P D) (n : ℕ) {ms : List ℕ}
    (r : walk rawStep P ms = some Q) (cap : ∀ m ∈ ms, m ≤ n) :
    Realized C j Q (budgeted P D n ms) ∧
      (∀ i ≤ 1, (interpret C j (budgeted P D n ms)).1 i = (interpret C j D).1 i) ∧
      (interpret C j (budgeted P D n ms)).1 2 = kappa E (eval C j (rowCode D 0)) (n+2) ∧
      top C j Q (budgeted P D n ms) ≤ top C j P (reserve D n) := by
  obtain ⟨a,b,t⟩ := prepared h n
  obtain ⟨g,l,u⟩ := follows (from_word C j (rowCode D 0)) a b r
  refine ⟨g,fun i d => (l i (by omega)).trans ((b i d).trans (basis h i (by omega)).symm),
    (l 2 le_rfl).trans t,u ?_⟩
  intro m hm
  rw [t]
  exact (kappa_strictMono E _).monotone (by have := cap m hm;omega)

theorem budgeted_append {ms : List ℕ} (r : walk rawStep P ms = some Q)
    (D : Deck) (n : ℕ) (ks : List ℕ) :
    budgeted P D n (ms ++ ks) =
      path (auxiliary (rowCode D 0)) Q (budgeted P D n ms) ks :=
  path_append r _ _


end Critical

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.stretch_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.prepared
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.tree
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Critical.budgeted_append
