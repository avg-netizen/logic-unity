import LogicUnity.Lanes.AstraA8.LevelStep

/-! The open test may be placed immediately after one cap call and
its completion, or at the entry after all consecutive pair calls. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}


open LogicUnity.Lanes.AstraA (Named.bo Named.pair)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare Stages.startTape)
open LogicUnity.Lanes.AstraA7.Resumption (rt pt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 frame double)
open RawRelativeClosure RawUnderExact
variable {h b k m : ℕ} {D U : Pat}

def LiftPair :=
  ∀ n j, j<n → ∀ D c, PairStage (Floor.bare (n+1)) (5+2*n) j D c →
    let h := 5+2*n
    let i := c+(3+2*j)
    let W := host (Floor.bare (n+1)) h++D
    Ranked (frameAt W h c (j+1)++body i (i+1) (i+2) (Floor.bare (j+1)))

def LastEntry :=
  ∀ n j, j<n → ∀ D c, PairStage (Floor.bare (n+1)) (5+2*n) j D c →
    let h := 5+2*n
    let W := host (Floor.bare (n+1)) h++D
    Ranked (finishAt W h c (j+2))

theorem PairStage.bounds (s : PairStage P h j D c) :
    h+1<c ∧ (host P h++D).length+1=c := by
  obtain ⟨B,e,_⟩ := s.inside
  have sz := s.size
  have a := s.address
  simp only [host,e,List.length_append,List.length_singleton] at sz ⊢
  omega

theorem PairStage.lift (s : PairStage P h j D c) :
    let i := c+(3+2*j)
    let X := frameAt (host P h++D) h c (j+1)++body i (i+1) (i+2) (Floor.bare (j+1))
    Under Floor.F X ∧ (Ranked (pairHead P h D c (j+1)) ↔ Ranked X) := by
  obtain ⟨a,b,e⟩ := run_step (k:=j+1) s.high s.bounds.1 s.bounds.2 s.actual
  intro i X
  have u : Under Floor.F (runAt (frameAt (host P h++D) h c (j+1))
      (c+(1+2*(j+1))) (c+(1+2*(j+1))+2) (j+1)) := .step (.step s.actual ⟨0,a⟩) ⟨0,b⟩
  rw [show c+(1+2*(j+1))=i by unfold i;omega] at u e
  exact ⟨u,e⟩

theorem PairStage.finish (s : PairStage P h j D c) :
    let X := finishAt (host P h++D) h c (j+2)
    Under Floor.F X ∧ (Ranked (pairHead P h D c (j+1)) ↔ Ranked X) := by
  obtain ⟨u,r⟩ := run_finish (k:=j+2) s.high s.bounds.1 s.bounds.2 s.actual
  exact ⟨under_trans s.actual u,r⟩

theorem bo_lift_pair : Ranked Named.bo ↔ LiftPair := by
  rw [bo_next_pair]
  exact ⟨fun t n j lt D c s=>s.lift.2.mp (t n j lt D c s),
    fun t n j lt D c s=>s.lift.2.mpr (t n j lt D c s)⟩

theorem bo_last_entry : Ranked Named.bo ↔ LastEntry := by
  rw [bo_next_pair]
  exact ⟨fun t n j lt D c s=>s.finish.2.mp (t n j lt D c s),
    fun t n j lt D c s=>s.finish.2.mpr (t n j lt D c s)⟩

#print axioms PairStage.bounds
#print axioms PairStage.lift
#print axioms PairStage.finish
#print axioms bo_lift_pair
#print axioms bo_last_entry
end LogicUnity.Lanes.AstraA8.Transform

