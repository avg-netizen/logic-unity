import LogicUnity.CrossRepo.ConeDownGlobalUniformRead
import LogicUnity.CrossRepo.ConeDownJointStack

/-!
# The full downward height bound

The top rank is the first epsilon above the final cardinal. Each application
of the read and orbit lemmas costs two pending steps and contributes one
collapsing function. At level zero there are no remaining owner tests, and
ordinary tree height is admissible.
-/

namespace LogicUnity.CrossRepo.ConeDownGlobalUniform

open Ordinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownGlobal
  (Answers push Path Incr Extensive nodeF_path nodeB_path Equations Bounds
   canonical_bounds canonical_equations inner_bounds inner_equations path_i
   path_b read_path extensive_read path_read incr_seed extensive_mu
   pending_zero_path incr_pending_zero inner_zero_path)
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

open ConeDownJointStack (nestN nestN_of_ge nestN_of_lt)

theorem descent (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) :
    Rated N k (nestN N k (capN N)) (one (pendingK k (2 * (N - k) + 1) .z)) := by
  induction hd : N - k using Nat.strong_induction_on generalizing k with
  | h d ih =>
    rcases hk.lt_or_eq with h | rfl
    · have prev := ih (N - (k + 1)) (by omega) (k + 1) h rfl
      have eq : 2 * d + 1 = 2 * (N - (k + 1)) + 1 + 2 := by omega
      rw [eq, nestN_of_lt h]
      exact collapse h prev
    · have eq : d = 0 := by omega
      rw [eq, nestN_of_ge le_rfl]
      exact top_entry _ hN

theorem eval_path {x y : T 0} {w : World} (p : treeObs 0 w x y) :
    evalM 0 x ≤ evalM 0 y := by
  induction p with
  | refl => exact le_rfl
  | trans _ _ a b => exact a.trans b
  | succ x => rw [evalM_succ_tree]; exact le_self_add
  | lim f n =>
    rw [evalM_lim_tree]
    exact Ordinal.le_iSup (fun i => evalM 0 (f (i + 1))) n
  | ask i f => exact absurd i.isLt (by simp [sig])

def measured : Score (T 0) := fun t P => ∀ x, P x → t ≤ evalM 0 x

theorem measured_valid (N : ℕ) : Valid N 0 measured where
  refl := fun _ _ => .refl _
  project := by
    intro t X Y d s y hy
    obtain ⟨x, hx, l⟩ := s hy
    exact (d x hx).trans (eval_path (l (fun _ => .z)))
  weaken := fun d l x hx => l.trans (d x hx)
  join := by
    intro t X _ co x hx
    apply le_of_not_gt
    intro l
    obtain ⟨_, h, d⟩ := co _ l
    exact h.not_ge (d x hx)
  zero := fun _ _ _ => zero_le
  succ := by
    rintro t X d _ ⟨x, hx, rfl⟩
    rw [evalM_succ_tree]
    exact add_le_add (d x hx) le_rfl
  diag := by intro j hj; omega

theorem height_bound (N : ℕ) (hN : 0 < N) :
    nestN N 0 (capN N) ≤ DotConeCompactRank.height (pendingK 0 (2 * N + 1) .z) := by
  have d := descent N hN 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at d
  exact (rated_iff.mp d measured (measured_valid N) _ rfl).trans_eq (evalM_zero_level _)

#print axioms descent
#print axioms measured_valid
#print axioms height_bound

end LogicUnity.CrossRepo.ConeDownGlobalUniform
