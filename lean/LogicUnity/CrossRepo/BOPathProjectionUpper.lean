import LogicUnity.CrossRepo.BOPathProjectionFront
import LogicUnity.CrossRepo.BOPathAboveBound

/-!
# The supremum of stable ranks leaves at most one ε₀ interval

All statements here quantify over ranked tapes. No assumption that
all valid tapes are ranked is made.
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

noncomputable def stableSup : O :=
  ⨆ p : {P : Pat // Valid P ∧ Stable P ∧ Ranked P}, value p.val

theorem stable_le (v : Valid P) (k : Stable P) (r : HasRankRaw P a) : a≤stableSup := by
  let p : {P : Pat // Valid P ∧ Stable P ∧ Ranked P} := ⟨P,v,k,a,r⟩
  exact (value_eq r).symm.trans_le (Ordinal.le_iSup (fun q : {P : Pat //
    Valid P ∧ Stable P ∧ Ranked P}=>value q.val) p)

theorem stable_below : stableSup≤allRankSup := by
  apply Ordinal.iSup_le
  exact fun p=>Above.below_all p.property.1 (value_rank p.property.2.2)

theorem valid_path (v : Valid P) (e : Reaches P Q) : Valid Q := by
  induction e with
  | refl => exact v
  | tail _ k ih =>
    obtain ⟨m,d⟩ := k
    exact ih (raw_call_valid v d)

theorem stable_path (v : Valid P) (k : Stable P) (e : Reaches P Q) : Stable Q := by
  induction e with
  | refl => exact k
  | tail _ d ih =>
    obtain ⟨m,t⟩ := d
    exact ih (raw_call_valid v t) (raw_stable v k ⟨m,t⟩)

theorem stable_covers (v : Valid P) : CoversExits P stableSup :=
  fun _ e _ r=>stable_le (valid_path v (literal_exit e)) (exit_stable v e) r

theorem finite_bound (v : Valid P) (r : HasRankRaw P a) :
    a≤stableSup+cap (P.length-2) :=
  (shadow_add v r (stable_covers v)).trans (add_le_add le_rfl (shadow_bound v))

theorem below_top (v : Valid P) (r : HasRankRaw P a) : a<stableSup+ε₀ :=
  (finite_bound v r).trans_lt ((isNormal_add_right _).strictMono (cap_lt _))

theorem upper : allRankSup≤stableSup+ε₀ := by
  apply Ordinal.iSup_le
  exact fun p=>(below_top p.property.1 p.property.2.choose_spec).le

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.stable_le
#print axioms LogicUnity.CrossRepo.BOPath.Projection.stable_below
#print axioms LogicUnity.CrossRepo.BOPath.Projection.valid_path
#print axioms LogicUnity.CrossRepo.BOPath.Projection.stable_path
#print axioms LogicUnity.CrossRepo.BOPath.Projection.stable_covers
#print axioms LogicUnity.CrossRepo.BOPath.Projection.finite_bound
#print axioms LogicUnity.CrossRepo.BOPath.Projection.below_top
#print axioms LogicUnity.CrossRepo.BOPath.Projection.upper
