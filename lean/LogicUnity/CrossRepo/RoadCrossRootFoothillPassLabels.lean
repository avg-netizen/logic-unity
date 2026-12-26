import LogicUnity.CrossRepo.RoadCrossRootFoothillPass
import LogicUnity.CrossRepo.RoadFootIndexRank

/-!
# The label hydra as a case of `RoadCrossRootFoothillPass`

A test that the hypotheses fit (region N, lane A, 26 December 2026). Lane D's three facts and its simulation are put in, nothing is proved anew.
Normal elements: the normal sums of terms `D_0 a`. All steps: `FoothillLabels.St`, any reach. Steps for which the facts are known: `Mx`, greatest reach.

* `passing`: the hypotheses hold. `rank`: the statement of `RoadFootIndexRank.rank_eq` again.
* `rank_le`: a hydra that is at most a normal sum in the sense of `Emb` has at most its rank.
-/

namespace LogicUnity.CrossRepo.RoadCrossRootFoothillPassLabels
open Relation RoadFootIndex Ordinal RoadFootIndexRank
open FoothillLabels (St hydra_wf G)
open RoadFootIndexReach (Mx Emb)
open RoadCrossRootFoothillPass (Passing)
universe u
variable {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι]

omit [WellFoundedLT ι] in
theorem passing : Passing (N := Sums ι) St (fun t => w t.1) fun x t => Emb (some ⊥) x (w t.1) :=
  Passing.of_sim (Mx := Mx) (E := Emb (some ⊥)) (fun h => .single h.st) (fun t => .of _ (.refl _)) (fun h e => RoadFootIndexReach.sim h e)
    (fun {t y} s => by
      have c : Call t.1 (v y) := by have := call_v s; rwa [v_w] at this
      exact ⟨⟨v y, call_nrm c t.2.2 t.2.1, call_gr c t.2.2⟩, call_lt c, w_v y⟩)
    fun {s t} h => by
      obtain ⟨r, c, l⟩ := pass s.2.1 t.2.2 h
      exact ⟨⟨r, call_nrm c t.2.2 t.2.1, call_gr c t.2.2⟩, call_w c, l⟩
/-- `RoadFootIndexRank.rank_eq` from the general theorem. -/
theorem rank (t : Sums ι) : (hydra_wf.apply (w t.1)).rank = typeLT {s : Sums ι // s < t} := RoadCrossRootFoothillPass.rank_eq passing t _
/-- Hydras that are at most a normal sum. -/
theorem rank_le {x : G ι} {t : Sums ι} (e : Emb (some ⊥) x (w t.1)) : (hydra_wf.apply x).rank ≤ typeLT {s : Sums ι // s < t} :=
  RoadCrossRootFoothillPass.rank_le passing e _
end LogicUnity.CrossRepo.RoadCrossRootFoothillPassLabels
