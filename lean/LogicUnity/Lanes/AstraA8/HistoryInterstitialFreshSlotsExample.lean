import LogicUnity.Lanes.AstraA8.HistoryInterstitialFreshSlots
import LogicUnity.Lanes.AstraA8.HistoryUnboundedPayment

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₅)
set_option maxHeartbeats 2000000

def pinchedDonor : R := ([3,5,6,7],1)
def pinched₆ := P₅++[pinchedDonor]
def pinchedOld := pinched₆++[nodeRow 0 7]
def pinchedCaller : R := ([3,5,6,7,8,9],2)
def pinchedImage : R := ([6,7,8,9],1)

/-- A literal step-two Fresh read contains both live
old inputs, but its images are consecutive. No appended
buffer can park the dormant slot 4 between the two.
This is impossible placement, not lack of rank: the
actual two M calls end at a canonical root. -/
theorem pinched_step_two_control :
    History.needsTarget [6,5,4,3] pinchedOld pinchedCaller ∧
    (∀ k, ¬ ∃ f, Ren (cutLo pinchedCaller-1) (pinchedOld.length+k)
      (Worlds.SelfReadNames [5,4,3] pinchedOld pinchedCaller) f ∧
      (∀ t∈spanRows pinchedOld pinchedCaller,∀ x∈t.1,
        f x=insertShift pinchedOld (pinchedOld++Worlds.rootBuffer pinchedOld.length k) (act pinchedCaller x))) ∧
    Ranked (pinchedOld++[pinchedCaller]) := by
  have t5 : Unbounded.Tape P₅ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v6 : Unbounded.Tape pinched₆ := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v7 : Unbounded.Tape pinchedOld := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have v8 : Unbounded.Tape (pinchedOld++[nodeRow 0 8]) :=
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have u6rank := (Unbounded.wide (q:=pinchedDonor) Unbounded.PaymentExample.dense_middle
    t5 v6.1 (by decide) (fits_of_copy v6.1 (by decide) (by decide))
    (by unfold Simple;decide) (by decide)).1
  have u6 : Unbounded.Real [] pinched₆ :=
    ⟨by decide,(ranked_iff_acc v6.1).mp u6rank⟩
  have u7 : Unbounded.Real [] pinchedOld :=
    Worlds.Real.extend Unbounded.policy u6
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v7
  have u8 : Unbounded.Real [] (pinchedOld++[nodeRow 0 8]) :=
    Worlds.Real.extend Unbounded.policy u7
      (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) v8
  have imageRank : A (pinchedOld++[pinchedImage]) := by
    refine .intro _ ?_
    rintro Z ⟨k,e⟩
    rw [step_M (by decide) (by decide : M (pinchedOld++[pinchedImage])=some (pinchedOld++[nodeRow 0 8])) e]
    exact (Worlds.Real.base u8).2
  have rank : Ranked (pinchedOld++[pinchedCaller]) := by
    apply (ranked_iff_acc (valid_iff_syntax.mpr (by decide))).mpr
    refine .intro _ ?_
    rintro Z ⟨k,e⟩
    rw [step_M (by decide) (by decide : M (pinchedOld++[pinchedCaller])=some (pinchedOld++[pinchedImage])) e]
    exact imageRank
  have fresh : History.needsTarget [6,5,4,3] pinchedOld pinchedCaller :=
    ⟨pinchedDonor,by decide,by decide,by decide,by decide⟩
  refine ⟨fresh,?_,rank⟩
  intro k
  rintro ⟨f,rel,read⟩
  have pin3 := read pinchedDonor (by decide) 3 (by decide)
  have pin5 := read pinchedDonor (by decide) 5 (by decide)
  have e3 : act pinchedCaller 3=6 := by decide
  have e5 : act pinchedCaller 5=7 := by decide
  rw [e3,insertShift,Raw.sh,if_pos (by decide : 6<pinchedOld.length+1)] at pin3
  rw [e5,insertShift,Raw.sh,if_pos (by decide : 7<pinchedOld.length+1)] at pin5
  have ax : Worlds.SelfReadNames [5,4,3] pinchedOld pinchedCaller 3 := .inr (.inl (by decide))
  have bx : Worlds.SelfReadNames [5,4,3] pinchedOld pinchedCaller 5 := .inr (.inl (by decide))
  have dx : Worlds.SelfReadNames [5,4,3] pinchedOld pinchedCaller 4 := .inr (.inl (by decide))
  exact (Worlds.adjacent_live_images_block_buffer rel ax bx dx (by decide) (by decide))
    (pin5.trans (congrArg (·+1) pin3).symm)

#print axioms pinched_step_two_control
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
