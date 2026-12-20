import LogicUnity.CrossRepo.JointPinsFullLimitOmega
import LogicUnity.CrossRepo.JointPinsFullLimitTheorem
import LogicUnity.CrossRepo.RealizeCanonicalSteel

/-!
Reading arbitrary insertion sequences as Laver series

The action on critical indices gives exactly the level steps. The
faithful action gives exactly the slot steps of the same series.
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
open RealizeQiUniversality (initial root)
open RealizeDirect (Series)
open RealizeDyadicSlots (move start move_congr)
open RealizeDyadicApplication (query query_move)
open RealizeLaverLimit (regular_word image_word render_word)
open AppDyadicOutputBound AppMovingSameCapNumeric AppMovingSameCapSubsumes
open RealizeBlockLimit (caps bonds caps_down block_iff)
variable (L : Leveled) (p₀ : ℕ → ℕ)

noncomputable def profiles : Series :=
  ⟨fun i => RealizeLaverLimit.word (uL (p₀ i)),fun _ => regular_word L _⟩

theorem read_term (a : LTerm) :
    (system L).act (term (system L) (gen L) a) = move L a := by
  induction a with
  | gen => rfl
  | dot a b ia ib =>
    change query ((system L).act (term (system L) (gen L) a))
      ((system L).act (term (system L) (gen L) b)) = _
    rw [ia,ib,query_move]

theorem read_slot (i : ℕ) :
    step (D:=system L) (gen L) i = move L (uL i) := by
  rw [step,←u_eval,read_term]

theorem read_critical (i : ℕ) :
    step (D:=initial L) (root L) i = action L (uL i) :=
  funext (moves_nat L i)

theorem levels :
    (profiles L p₀).steps = series (D:=initial L) (root L) p₀ := by
  funext i
  ext k
  change _ = step (D:=initial L) (root L) (p₀ i) k
  rw [read_critical]
  exact image_word L _ _

theorem slots_eq :
    (profiles L p₀).slotSteps = series (D:=system L) (gen L) p₀ := by
  funext i
  ext k
  change _ = step (D:=system L) (gen L) (p₀ i) k
  rw [read_slot]
  exact congrFun (render_word L _) _

theorem position_steel :
    WellFounded (Down (series (D:=system L) (gen L) p₀)) ↔
      ∀ k, WellFounded ((profiles L p₀).Steel k) := by
  rw [←slots_eq,←wf_iff,RealizeDirect.Series.steel_iff]

theorem position_levels :
    WellFounded (Down (series (D:=initial L) (root L) p₀)) ↔
      WellFoundedLT (profiles L p₀).Levels := by
  rw [←levels,←wf_iff]

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.read_term
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.read_slot
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.read_critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.levels
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.slots_eq
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.position_steel
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.position_levels
