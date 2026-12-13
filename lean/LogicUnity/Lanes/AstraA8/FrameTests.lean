import LogicUnity.Lanes.AstraA8.CarriedRoots

/-! Split the level change into a read of a nonsingleton interval and
an attachment over a ranked frame. -/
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

def newFrame (P : Pat) (h : ℕ) (D : Pat) (c j : ℕ) :=
  frameAt (host P h++D) h c (j+1)

def readFrame (P : Pat) (h : ℕ) (D : Pat) (c j : ℕ) :=
  let i := c+(3+2*j)
  pairHead P h D c j++[w5 h (h+1) c i]++tr (AstraA7.Resumption.Frames.action h (h+1) (i+1) i) D

theorem PairStage.frame_under (s : PairStage P h j D c) :
    Under Floor.F (newFrame P h D c j) :=
  floor_pre s.lift.1 (List.prefix_append ..) (by simp [newFrame,frameAt,frame])

theorem PairStage.frame_read (s : PairStage P h j D c) :
    Ranked (newFrame P h D c j) ↔ Ranked (readFrame P h D c j) := by
  let i := c+(3+2*j)
  let S := body h (h+1) c (Floor.bare (j+1))++[w5 h (h+1) c i]
  have eq : newFrame P h D c j =
      host P h++D++S++[pointRow h (h+1) c i (i+1)] := by
    unfold newFrame frameAt frame runAt
    rw [show c+(1+2*(j+1))=i by unfold i;omega,List.append_assoc (host P h++D)]
    rfl
  have br := six_branch (S:=S) s.high s.address s.size s.inside s.receiver
    (show Under Floor.F (host P h++D++S++[pointRow h (h+1) c i (i+1)]) by
      rw [←eq];exact s.frame_under)
  have r := br.iff_rank
  rw [←eq] at r
  simp only [forall_const,S,←List.append_assoc] at r
  exact r

def LongFrame :=
  ∀ n j, j<n → ∀ D c, PairStage (Floor.bare (n+1)) (5+2*n) j D c →
    1<D.length → Ranked (readFrame (Floor.bare (n+1)) (5+2*n) D c j)

def OverFrame :=
  ∀ n j, j<n → ∀ D c, PairStage (Floor.bare (n+1)) (5+2*n) j D c →
    let i := c+(3+2*j)
    let X := newFrame (Floor.bare (n+1)) (5+2*n) D c j
    Ranked X → Ranked (X++body i (i+1) (i+2) (Floor.bare (j+1)))

theorem bo_frame_tests : Ranked Named.bo ↔ LongFrame ∧ OverFrame := by
  rw [bo_lift_pair]
  constructor
  · intro t
    refine ⟨?_,fun n j lt D c s _=>t n j lt D c s⟩
    intro n j lt D c s _
    apply s.frame_read.mp
    exact AstraA9.ranked_pre (AstraA9.under_floor _ s.frame_under)
      (List.prefix_append ..) (t n j lt D c s)
  rintro ⟨a,b⟩ n j lt D c s
  apply b n j lt D c s
  rcases le_or_gt D.length 1 with short|long
  · exact s.short_frame short
  exact s.frame_read.mpr (a n j lt D c s long)

#print axioms PairStage.frame_under
#print axioms PairStage.frame_read
#print axioms bo_frame_tests
end LogicUnity.Lanes.AstraA8.Transform

