import LogicUnity.Lanes.AstraA9.TapeClosed
import LogicUnity.Lanes.AstraA7.TwoFrontier
import LogicUnity.Lanes.AstraA9.Repeated

namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawStableFrontier
open RawCallOrder (StepR rawStep)
open RawAffineTransient RawRelativeClosure RawUnderExact RawMacroLeaves LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform (Two.reduce Two.other_iff)
variable {P Q H : Pat} {r : R} {c : Clause}

theorem post_iff : Ranked (Stages.startTape 2) ↔ Ranked post := by
  obtain ⟨_,c,_,a,d,_,_,b,e,_,f⟩ := opening
  rw [ranked_iff_child start.1 c a,ranked_iff_child (M_valid start.1 a) d b,
    ranked_iff_child (M_valid (M_valid start.1 a) b) e f]

def Test (c : Clause) :=
  ∀ P r Q, Rule c P r Q → Under (Stages.startTape 2) (P++[r]) →
    Raw.case (P++[r])=.M → Ranked P → Ranked Q

theorem Rule.rank (t : Rule c P r Q) (u : Under (Stages.startTape 2) (P++[r]))
    (m : Raw.case (P++[r])=.M) : Ranked (P++[r]) ↔ Ranked Q := by
  obtain ⟨v,s,_⟩ := under_two _ u
  exact ranked_iff_child v m (t.call v s m).1

theorem split_all : Ranked (Stages.startTape 2) ↔ ∀ c, Test c := by
  constructor
  · intro a c P r Q t u m _
    exact (t.rank u m).mp (under_ranked start.1 start.2.1 a _ u).2.2
  intro all
  apply post_iff.mpr
  obtain ⟨v,s,_⟩ := under_two _ at_post
  apply ranked_of_under v s
  intro X u _ _ m a
  obtain ⟨c,P,r,Q,rfl,t⟩ := (post_under _ u).rule m
  rw [List.dropLast_concat] at a
  have y := under_trans at_post u
  exact (t.rank y m).mpr (all c _ _ _ t y m a)

theorem two_iff : Ranked (Stages.startTape 2) ↔
    Test .entry ∧ Test .pair ∧ Test .root ∧ Test .node ∧ Test .cap ∧ Test .face := by
  rw [split_all]
  constructor
  · exact fun h=>⟨h _,h _,h _,h _,h _,h _⟩
  rintro ⟨a,b,d,e,f,g⟩ k
  cases k <;> assumption

/-- Remove base-level two-name calls by A7's window theorem. The remaining
questions are restricted to the book after the exceptional opening. -/
def LocalTest (c : Clause) :=
  ∀ P r Q, Rule c P r Q → Under post (P++[r]) → (r.1.headD 0≠0 ∨ cutLo r≠2) →
    Raw.case (P++[r])=.M → Ranked P → Ranked Q

theorem local_iff : Ranked (Stages.startTape 2) ↔ ∀ c, LocalTest c := by
  constructor
  · intro a c P r Q t u _
    exact split_all.mp a c _ _ _ t (under_trans at_post u)
  intro all
  obtain ⟨v,s,_⟩ := under_two _ at_post
  apply post_iff.mpr
  apply (Two.other_iff v s).mpr
  intro P r ne u _ _ m a
  obtain ⟨c,Y,t,Q,eq,l⟩ := (post_under _ u).rule m
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq
  exact (l.rank (under_trans at_post u) m).mpr (all c _ _ _ l u ne m a)

end LogicUnity.Lanes.AstraA9.Tape
