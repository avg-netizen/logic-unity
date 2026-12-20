import LogicUnity.CrossRepo.StableCeilingPrefix

namespace LogicUnity.CrossRepo.StableCeiling

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open RawNumericLeaves RawStablePrefixAccess RawPersistentPrefix
open RawCompletionConfluence RawNormalizationReduction
open BOPath.Projection
open JointPinsFullDemandReduction (allRankSup)
open scoped Ordinal
open Relation
private abbrev O := Ordinal.{0}

variable {P Q R U V D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {w : ℕ → Pat} {f : ℕ → O}

/-!
# The completion of a crossing is always ranked

A later child carries a first M output above the rank of any fixed
earlier child. Hence it witnesses the accessibility of that child's
completion. The exact limit law for completion gives the result at
the parent.
-/

theorem jump_reaches (v : Valid P) (u : Valid U) (p : U <+: P) (r : HasRankRaw U x)
    (t : HasRankRaw P y) (l : x + ε₀ ≤ y) : Reaches P (canonical U) := by
  obtain ⟨R,Q,_,s,c,h,_,_,_,_,g,b,_⟩ := high_exit v t l
  have e : FirstMExit P Q := ⟨R,s,c,h⟩
  exact (literal_exit e).trans (high_reaches v u p r e g b)

theorem tail_bound (v : Valid P) (u : Valid U) (p : U <+: P) (r : HasRankRaw U x)
    (t : HasRankRaw P y) (bad : ¬ Ranked (canonical U)) :
    y ≤ x + BOPath.Projection.shadow P := by
  apply shadow_add v t
  intro Q e z g
  exact le_of_not_gt fun l => bad ((high_reaches v u p r e g l).ranked ⟨_,g⟩)

theorem completed_child (c : Crossing P w f) (n : ℕ) :
    ∃ m ≥ n, Reaches (w m) (canonical (w n)) := by
  obtain ⟨m,h,l⟩ := c.tail (epsilon_room (c.small n)) n
  exact ⟨m,h,jump_reaches (raw_call_valid c.valid (c.child m))
    (raw_call_valid c.valid (c.child n)) (c.nested h) (c.ranks n) (c.ranks m) l.le⟩

theorem completed_child_ranked (c : Crossing P w f) (n : ℕ) : Ranked (canonical (w n)) := by
  obtain ⟨m,_,h⟩ := completed_child c n
  exact h.ranked ⟨_,c.ranks m⟩

theorem completed_ranked (c : Crossing P w f) : Ranked (canonical P) := by
  have step (m : ℕ) := canonical_limit c.valid c.lim (c.openings m)
  exact ⟨_,HasRankRaw.lim (fun m => value (canonical (w m))) (fun m => canonical (w m))
    (step 0).1 (fun m => (step m).2) (fun m => value_rank (completed_child_ranked c m))⟩

theorem completed_below (c : Crossing P w f) :
    ∃ a < stableSup, HasRankRaw (canonical P) a := by
  obtain ⟨a,t⟩ := completed_ranked c
  exact ⟨a,below_stable (canonical_valid c.valid) (canonical_stable c.valid) t,t⟩

theorem gap_iff_ranked_crossing :
    stableSup < allRankSup ↔
      ∃ P w f a, Crossing P w f ∧ HasRankRaw (canonical P) a ∧ a < stableSup := by
  constructor
  · intro h
    obtain ⟨P,w,f,c⟩ := crossing_iff.mp h
    obtain ⟨a,l,r⟩ := completed_below c
    exact ⟨P,w,f,a,c,r,l⟩
  · rintro ⟨P,w,f,_,c,_⟩
    exact crossing_iff.mpr ⟨P,w,f,c⟩

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.jump_reaches
#print axioms LogicUnity.CrossRepo.StableCeiling.tail_bound
#print axioms LogicUnity.CrossRepo.StableCeiling.completed_child
#print axioms LogicUnity.CrossRepo.StableCeiling.completed_ranked
#print axioms LogicUnity.CrossRepo.StableCeiling.completed_below
#print axioms LogicUnity.CrossRepo.StableCeiling.gap_iff_ranked_crossing

