import LogicUnity.Lanes.AstraA.Tail
import LogicUnity.Lanes.AstraA.Boundary

namespace LogicUnity.Lanes.AstraA
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5

/-- One root with two ordinary leaf children, spelling ω². -/
def initialRoots : U5 := .child .nil (.child (.child .nil .nil) .nil)

def seven : Pat := base ++ [nodeRow 0 3, nodeRow 3 4, nodeRow 3 5, nodeRow 0 6, ([2,6,7,8],1)]

theorem raw_rank_seven : HasRankRaw seven siblingOrdinal := by
  have hr : Top5 initialRoots := .child .nil (.child (.child .nil .nil) .nil)
  have h := raw_rank_tail (k := .nil) hr Wf5.nil WfF5.nil Kids5.nil
  have acts : ∀ n : ℕ, ((extendMarker .nil)^[n] (op5 .nil)) = action n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      funext s
      change MH (action n) (ω ^ ((0 : O) + ω ^ s)) s = MH (action n) (ω ^ ω ^ s) s
      rw [zero_add]
  have e : tailValue initialRoots .nil .nil .nil = siblingOrdinal := by
    have rf : t5 initialRoots = ω ^ (2 : O) := by
      change (0 : O) + ω ^ (((0 : O) + ω ^ (0 : O)) + ω ^ (0 : O)) = _
      simp
      rw [show (2 : O) = 1+1 by norm_num, opow_add_one, opow_one]
    have eps : ω ^ siblingOrdinal = siblingOrdinal := sibling_least.1 0
    have lt : ω ^ (2 : O) < siblingOrdinal := by
      apply (opow_lt_gam (by exact_mod_cast natCast_lt_gamma 2 (o := (0 : O)))).trans_le
      exact (monotone_gamma zero_le).trans gamma_one_lt_sibling.le
    unfold tailValue
    simp only [acts,rf]
    change ω ^ (2 : O) + ω ^ ω ^ siblingOrdinal = _
    rw [eps,eps]
    exact add_of_omega0_opow_le (eps.symm ▸ lt) eps.le
  rw [e] at h
  let q := (M seven).getD []
  let r := (M q).getD []
  exact rank_trans3 (by decide) (by decide : M seven = some q) (by decide)
    (by decide : M q = some r) (by decide)
    (by decide : M r = some (tailPat initialRoots .nil .nil .nil)) h

end LogicUnity.Lanes.AstraA

#print axioms LogicUnity.Lanes.AstraA.raw_rank_seven
