import LogicUnity.CrossRepo.JointPinsGapSupport
import LogicUnity.CrossRepo.RealizeFreshSplit

/-!
# The next critical addresses and a finite failure of compatibility

A reading of the ninth table forces R and j applied to K to agree at
the intermediate point. Their common value is strictly below K there.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}
open ImageMover
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ}
local notation "s" => seed (M:=M)
open RealizePair
variable {f : H → IterUlt M}
variable {A : Set (IterUlt M)} {R : IterUlt M → IterUlt M}
local notation "j" => up M
local notation "k" => kShift M

open LogicUnity.TrackA LaverFBridge AppRibbonCopy RealizeAbstractTables
open RealizeFresh Proofs.III25
namespace CriticalPair
variable {X : Type v} [LinearOrder X] [WellFoundedLT X] {B : EmbeddingAlgebra X}
    (a : B.A)

def tt : LTerm := .dot .gen kt

theorem cells_next : evalL 9 (.dot rt at₀) = 480 ∧ evalL 9 (.dot tt at₀) = 480 := by
  have z : evalL 9 kt = 2 := RealizeTableNine.generator.1
  have l : evalL 9 rt = 3 := by
    change value 512 (evalL 9 kt) 1 = _
    rw [z]
    exact (value_source 512).first (by decide) (by decide : 2 < 512)
  have h : evalL 9 tt = 12 := by
    change value 512 1 (evalL 9 kt) = _
    rw [z]
    exact RealizeTableNine.generator.2.1
  have t : evalL 9 at₀ = 8 := by
    change value 512 (evalL 9 rt) (evalL 9 kt) = _
    rw [l,z]
    exact RealizeTableNine.intermediate.1
  change value 512 (evalL 9 rt) (evalL 9 at₀) = _ ∧ value 512 (evalL 9 tt) (evalL 9 at₀) = _
  rw [l,h,t]
  exact RealizeTableNine.next_intermediate

theorem addresses :
    B.act (RealizeFresh.R a) (gapPoint a) = gamma B a 5 ∧
    B.act (B.app a (K a)) (gapPoint a) = gamma B a 5 := by
  have e (t : LTerm) (u : evalL 9 t ≠ 512) :
      B.crit (term B a t) = gamma B a (RealizeRestriction.read 9 t) :=
    RealizeRestriction.read_crit a t (lt_of_not_ge (fun h => u ((at_top B a _ _).mpr h)))
  have l := e (.dot rt at₀) (by rw [cells_next.1];decide)
  have b := e (.dot tt at₀) (by rw [cells_next.2];decide)
  rw [RealizeRestriction.read,cells_next.1,term,B.crit_app] at l
  rw [RealizeRestriction.read,cells_next.2,term,B.crit_app] at b
  have w : B.crit (term B a at₀) = gapPoint a := cut_a a
  rw [w] at l b
  exact ⟨l,b⟩

theorem ordered :
    B.act (RealizeFresh.R a) (gapPoint a) < B.act (K a) (gapPoint a) ∧
    B.act (K a) (gapPoint a) < B.act a (gapPoint a) := by
  refine ⟨?_,RealizeFresh.split a⟩
  rw [(addresses a).1,(two_values a).2]
  exact strict B a (by decide)

structure Trace (a : B.A) (R : I → I) (obs : X → I) : Prop where
  mono : StrictMono obs
  origin : obs (B.crit a) = s 0
  gen : ∀ x, obs (B.act a x) = j (obs x)
  square : ∀ x, obs (B.act (K a) x) = k (obs x)
  next : ∀ x, obs (B.act (RealizeFresh.R a) x) = R (obs x)

namespace Trace
variable {a : B.A} {obs : X → IterUlt M} (t : Trace a R obs)
include t

theorem axis (n : ℕ) : obs (kappa B a n) = s n := by
  induction n with
  | zero => exact t.origin
  | succ n ih =>
    change obs (B.act a (kappa B a n)) = _
    rw [t.gen,ih]
    exact shift_seed M _ succ_strict n

theorem intermediate : obs (gapPoint a) = R (s 1) := by
  exact (t.next _).trans (congrArg R (t.axis 1))

theorem inequalities : R (R (s 1)) < k (R (s 1)) ∧ k (R (s 1)) < j (R (s 1)) := by
  have l := t.mono (ordered a).1
  have b := t.mono (ordered a).2
  rw [t.next,t.square,t.intermediate] at l
  rw [t.gen,t.square,t.intermediate] at b
  exact ⟨l,b⟩

theorem support (h : ∀ x, R (k x) = k (j x)) : slots (R (s 1)) = {0,1,2} := by
  have l := t.mono (RealizeFresh.gap a).1
  have b := t.mono (RealizeFresh.gap a).2
  rw [t.axis,t.intermediate] at l b
  exact three_slots l b ((k_lt_up _).mp t.inequalities.2) (rk_strict h t.inequalities.1)

end Trace

theorem no_trace (v : Inside p H f) (w : Spacing p)
    (c : ∀ x, R (f x) = f (v.toSeedHull.act (third_mono p) x)) (obs : X → I) :
    ¬ Trace a R obs :=
  fun h => h.inequalities.2.ne (v.equal_gap w c)

end CriticalPair

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CriticalPair.addresses
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CriticalPair.ordered
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CriticalPair.Trace.inequalities
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CriticalPair.Trace.support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CriticalPair.no_trace
