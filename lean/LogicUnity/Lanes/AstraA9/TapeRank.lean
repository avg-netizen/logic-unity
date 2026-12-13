import LogicUnity.Lanes.AstraA9.TapeTrees
import LogicUnity.Lanes.AstraA9.TapePeel

/-! Discharge the reduced frontier from the two-node tree certificate.
This uses the completion lane's marked-world machinery through OrbitPanel. -/
namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open LogicUnity.Lanes.AstraA7
variable {P Q : Pat} {r : R} {c : Clause}

theorem Rule.child_ranked (t : Rule c P r Q) (u : Under post (P++[r]))
    (m : Raw.case (P++[r])=.M) : Ranked Q := by
  obtain ⟨v,s,_⟩ := under_two _ at_post
  exact (t.rank (under_trans at_post u) m).mp (under_ranked v s post_ranked _ u).2.2

theorem tests (c : Clause) : Outstanding c :=
  fun _ _ _ t u _ m _ _ _ => t.child_ranked u m

theorem long_tests (c : Clause) : Long c :=
  fun _ _ _ t u _ m _ _ _ _ => t.child_ranked u m

theorem two_ranked : Ranked (Stages.startTape 2) :=
  last_split.mpr ⟨tests _,tests _,tests _,long_tests _,long_tests _⟩

theorem all_tests (c : Clause) : Test c := split_all.mp two_ranked c

theorem under_two_ranked (u : Under (Stages.startTape 2) P) : Ranked P :=
  (under_ranked start.1 start.2.1 two_ranked _ u).2.2

#print axioms two_ranked
#print axioms all_tests
#print axioms under_two_ranked
end LogicUnity.Lanes.AstraA9.Tape
