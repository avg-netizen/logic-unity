import LogicUnity.CrossRepo.BOPathProjectionCrossing
import LogicUnity.CrossRepo.RawCompletionConfluence

/-!
# Before the first M, the canonical images are literal descendants

When the starting completion is ranked it controls every completed
source of a first M call.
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
open RawCompletionConfluence RawNormalizationReduction RawStablePrefixAccess
open Relation
variable {w : ℕ → Pat} {f : ℕ → O}

theorem canonical_valid (v : Valid P) : Valid (canonical P) :=
  completes_valid (canonical_path _) v

theorem canonical_prefix (v : Valid P) (u : Valid U) (h : U<+:P) :
    canonical U<+:canonical P := by
  obtain ⟨V,m,p,_⟩ := project_normalization u h (canonical_path _)
  have t := stable_prefix (canonical_valid v) (canonical_stable v) p
  exact (unique_complete u m (canonical_path _) t (canonical_stable u)) ▸ p

theorem canonical_step (v : Valid P) (r : Ranked (canonical P)) (e : BeforeM Q P) :
    Reaches (canonical P) (canonical Q) := by
  obtain ⟨⟨m,h⟩,k⟩ := e
  have t := raw_call_valid v h
  match c : Raw.case P with
  | .zero => simp [rawStep,c] at h
  | .M => contradiction
  | .limit =>
    have l : E P (m+1)=some Q := by simpa [rawStep,c] using h
    obtain ⟨b,g⟩ := canonical_limit v c l
    exact Reaches.openAt b g
  | .del | .successor =>
    have a : Q<+:P :=
      (show m=0 ∧ P.dropLast=Q by simpa [rawStep,c] using h).2 ▸ List.dropLast_prefix P
    have p := canonical_prefix v t a
    rw [List.prefix_iff_eq_take.mp p]
    exact complete_prefix_reached (canonical_valid v) (canonical_stable v) r
      (canonical_valid t).base_len p.length_le

theorem canonical_before (v : Valid P) (r : Ranked (canonical P)) (p : ReflTransGen BeforeM Q P) :
    Reaches (canonical P) (canonical Q) := by
  induction p with
  | refl => exact .refl _
  | tail _ e ih =>
    have d := canonical_step v r e
    obtain ⟨⟨m,h⟩,_⟩ := e
    exact d.trans (ih (raw_call_valid v h) (d.ranked r))

theorem Crossing.child (c : Crossing P w f) (m : ℕ) : rawStep P m=some (w m) := by
  simpa [rawStep,c.lim] using c.openings m

theorem Crossing.nested (c : Crossing P w f) (h : n≤m) : w n<+:w m :=
  RawLimitCofinal.children_nested c.valid c.lim h (c.child n) (c.child m)

theorem Crossing.unstable_children (c : Crossing P w f) (m : ℕ) : ¬Stable (w m) := by
  intro h
  have p := stable_prefix (raw_call_valid c.valid (c.child m)) h
    (RawPersistentPrefix.expansion_preserves (c.openings m))
  obtain ⟨a,l,_,t⟩ := RawLinearExpansion.limit_row_form c.valid c.lim
  apply c.unstable
  rw [t]
  exact stable_append_unsuitable p (by simp [nodeRow,if_neg (show a≠0 by omega),suitable])

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.canonical_valid
#print axioms LogicUnity.CrossRepo.BOPath.Projection.canonical_prefix
#print axioms LogicUnity.CrossRepo.BOPath.Projection.canonical_step
#print axioms LogicUnity.CrossRepo.BOPath.Projection.canonical_before
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Crossing.child
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Crossing.nested
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Crossing.unstable_children
