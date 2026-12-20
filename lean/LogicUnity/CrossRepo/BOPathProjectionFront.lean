import LogicUnity.CrossRepo.BOPathWordSpectrum
import LogicUnity.CrossRepo.JointPinsFullDemandReduction

/-!
# The excess over the first M outputs is bounded by the pure projection

The projection turns deletions into successors and preserves genuine
openings. Every output of the first M step is already stable.
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}
def CoversExits (P : Pat) (s : O) :=
  ∀ ⦃Q : Pat⦄, FirstMExit P Q → ∀ ⦃b⦄, HasRankRaw Q b → b≤s

theorem CoversExits.child (h : CoversExits P s) (step : rawStep P m=some Q)
    (c : Raw.case P≠.M) : CoversExits Q s := by
  rintro _ ⟨U,path,k,e⟩ _ r
  exact h ⟨U,path.tail ⟨⟨m,step⟩,c⟩,k,e⟩ r

noncomputable def shadow (P : Pat) := value (skeleton P)

theorem projected (v : Valid P) : HasRankRaw (skeleton P) (shadow P) :=
  value_rank (pure_ranked _ (skeleton_valid v) (skeleton_pure _))

theorem shadow_bound (v : Valid P) : shadow P ≤ cap (P.length-2) := by
  simpa only [skeleton_length] using pure_bound (skeleton_valid v) (skeleton_pure _) (projected v)

theorem shadow_lt (v : Valid P) : shadow P < ε₀ := (shadow_bound v).trans_lt (cap_lt _)

theorem shadow_child (v : Valid P) (h : rawStep P m=some Q) (c : Raw.case P≠.M) :
    shadow Q≤shadow P := by
  obtain ⟨a,t,r⟩ := rank_below_call (projected v) ⟨m,projected_call v h c⟩
  exact (value_eq r).trans_le t

theorem shadow_succ (v : Valid P) (c : Raw.case P=.successor) :
    shadow P=shadow P.dropLast+1 := by
  have long : 2<P.length := by
    by_contra! t
    have e := le_antisymm t v.base_len
    simp [Raw.case,e] at c
  have r := projected (raw_call_valid v (show rawStep P 0=some P.dropLast by simp [rawStep,c]))
  rw [←skeleton_dropLast] at r
  exact hasRankRaw_unique (projected v) (.succ (terminal_other v long (by rw [c];decide)) r)

theorem shadow_add (v : Valid P) (r : HasRankRaw P a) (h : CoversExits P s) :
    a≤s+shadow P := by
  induction r with
  | zero => exact zero_le
  | @del p a c _ ih =>
    have e : rawStep p 0=some p.dropLast := by simp [rawStep,c]
    have d : Raw.case p≠.M := by rw [c];decide
    exact (ih (raw_call_valid v e) (h.child e d)).trans (add_le_add le_rfl (shadow_child v e d))
  | @succ p a c _ ih =>
    have e : rawStep p 0=some p.dropLast := by simp [rawStep,c]
    rw [shadow_succ v c,←add_assoc]
    exact add_le_add (ih (raw_call_valid v e) (h.child e (by rw [c];decide))) le_rfl
  | @trans p q a c e r _ =>
    exact (h ⟨p,.refl,c,e⟩ r).trans le_self_add
  | @lim p f q c e _ ih =>
    apply Ordinal.iSup_le
    intro i
    have k : rawStep p i=some (q i) := by simpa [rawStep,c] using e i
    have d : Raw.case p≠.M := by rw [c];decide
    exact (ih i (raw_call_valid v k) (h.child k d)).trans (add_le_add le_rfl (shadow_child v k d))

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.CoversExits.child
#print axioms LogicUnity.CrossRepo.BOPath.Projection.projected
#print axioms LogicUnity.CrossRepo.BOPath.Projection.shadow_bound
#print axioms LogicUnity.CrossRepo.BOPath.Projection.shadow_lt
#print axioms LogicUnity.CrossRepo.BOPath.Projection.shadow_child
#print axioms LogicUnity.CrossRepo.BOPath.Projection.shadow_succ
#print axioms LogicUnity.CrossRepo.BOPath.Projection.shadow_add
