import LogicUnity.CrossRepo.RealizeFreshActions
import LogicUnity.CrossRepo.RealizeTableNine

/-!
# The two missing images have distinct absolute addresses

In every pointed abstract algebra, j sends the gap point to γ₈ and
K sends it to γ₆. One finite table proves this, independently of
totality of F.
-/

namespace LogicUnity.CrossRepo.RealizeFresh

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    (C : ComposeLaws E) (j : E.A) {a b : Code} {i k n m p : ℕ}

local notation "κ" => kappa E j

open Proofs.III25
open RealizeRestriction (read_crit)

def kt : LTerm := .dot .gen .gen
def rt : LTerm := .dot kt .gen
def at₀ : LTerm := .dot rt kt

theorem cells : evalL 9 (.dot .gen at₀) = 256 ∧ evalL 9 (.dot kt at₀) = 448 := by
  have k : evalL 9 kt = 2 := RealizeTableNine.generator.1
  have r : evalL 9 rt = 3 := by
    change value 512 (evalL 9 kt) 1 = _
    rw [k]
    exact (value_source 512).first (by decide) (by decide : 2 < 512)
  obtain ⟨a,b,c⟩ := RealizeTableNine.intermediate
  have t : evalL 9 at₀ = 8 := by
    change value 512 (evalL 9 rt) (evalL 9 kt) = _
    rwa [r,k]
  change value 512 1 (evalL 9 at₀) = _ ∧ value 512 (evalL 9 kt) (evalL 9 at₀) = _
  rw [t,k]
  exact ⟨b,c⟩

theorem two_values :
    E.act j (gapPoint j) = gamma E j 8 ∧ E.act (K j) (gapPoint j) = gamma E j 6 := by
  have e (t : LTerm) (u : evalL 9 t ≠ 512) :
      E.crit (term E j t) = gamma E j (RealizeRestriction.read 9 t) :=
    read_crit j t (lt_of_not_ge (fun h => u ((at_top E j _ _).mpr h)))
  have l := e (.dot .gen at₀) (by rw [cells.1];decide)
  have r := e (.dot kt at₀) (by rw [cells.2];decide)
  rw [RealizeRestriction.read,cells.1,term,E.crit_app] at l
  rw [RealizeRestriction.read,cells.2,term,E.crit_app] at r
  have a : E.crit (term E j at₀) = gapPoint j := cut_a j
  rw [a] at l r
  exact ⟨l,r⟩

theorem split : E.act (K j) (gapPoint j) < E.act j (gapPoint j) := by
  rw [(two_values j).1,(two_values j).2]
  exact strict E j (by decide)

def firstCode : Code := .comp .gen (.app (.app .gen .gen) .gen)
def secondCode : Code := .comp (.app .gen .gen) (.app (.app .gen .gen) .gen)

theorem first_action (x : α) :
    E.act (eval C j firstCode) x = E.act j (E.act (R j) x) := C.act_comp _ _ _

theorem second_action (x : α) :
    E.act (eval C j secondCode) x = E.act (K j) (E.act (R j) x) := C.act_comp _ _ _

theorem only_one (d : i ≠ 1) :
    E.act (eval C j firstCode) (κ i) = E.act (eval C j secondCode) (κ i) := by
  rw [first_action,second_action]
  rcases i with _|_|i
  · rw [r_zero,k_old,if_neg (by decide : ¬2 < 1)];rfl
  · contradiction
  rw [r_late,k_old,if_neg (by omega : ¬i+3 < 1)]
  rfl

theorem miss_both : ¬Hit E j (eval C j firstCode) 1 ∧ ¬Hit E j (eval C j secondCode) 1 := by
  rw [Hit,Hit,first_action,second_action]
  exact ⟨mt (before (E:=E) (j:=j) (p:=0)).mp (new_point j),
    mt (before (E:=E) (j:=j) (p:=1)).mp (new_point j)⟩

end LogicUnity.CrossRepo.RealizeFresh

#print axioms LogicUnity.CrossRepo.RealizeFresh.cells
#print axioms LogicUnity.CrossRepo.RealizeFresh.two_values
#print axioms LogicUnity.CrossRepo.RealizeFresh.split
#print axioms LogicUnity.CrossRepo.RealizeFresh.only_one
#print axioms LogicUnity.CrossRepo.RealizeFresh.miss_both
