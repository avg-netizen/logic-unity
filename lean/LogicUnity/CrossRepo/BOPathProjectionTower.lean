import LogicUnity.CrossRepo.BOPathProjectionAdd

/-!
# Every rank extends on the right by every ordinal below ε₀

The extensions of a stable input can all be taken stable as well.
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
open RawFrozenSuffixCopy RawStableCopy RawTransientClosure
open RawPrefixRelativeRank (Relative)
open LogicUnity.Lanes.AstraA6.BlockAmplification
open Above.Words
open RawPointerWords (encode encode_pure encode_valid_iff)
variable {F : Pat}

def tower (n : ℕ) := place Above.leaf (rise 4 (chain n))

theorem tower_solid (n : ℕ) : Above.Solid (tower n) (cap (n+1)) := by
  have h := action Above.leaf_solid (chain_max n).1 (chain_max n).2
  rw [one_mul] at h
  rw [cap_succ]
  exact h

theorem tower_pure (n : ℕ) : Pure (base++tower n) :=
  encode_pure (chain_max (n+1)).1

theorem tower_rank (v : Valid P) (r : HasRankRaw P a) (n : ℕ) :
    Valid (inflate P (tower n)) ∧ (Stable P → Stable (inflate P (tower n))) ∧
      HasRankRaw (inflate P (tower n)) (a+cap (n+1)) := by
  have e := tower_solid n
  exact ⟨inflate_valid v e.ok,fun h=>stable_after_copy e.ok e.st v.starts h,
    pure_add v r e.rank e.ok (tower_pure _) rfl e.iso⟩

theorem extend (v : Valid P) (r : HasRankRaw P a) (l : x<ε₀) :
    ∃ Q,Valid Q ∧ (Stable P → Stable Q) ∧ HasRankRaw Q (a+x) := by
  obtain ⟨_ | n,h⟩ := lt_epsilon_zero.mp l
  · exact (not_lt_of_ge (zero_le (a:=x)) h).elim
  obtain ⟨w,s,f⟩ := tower_rank v r n
  obtain ⟨Q,e,t⟩ := realize_of_le_rank f (add_le_add le_rfl h.le)
  exact ⟨Q,valid_path w e,fun k=>stable_path w (s k) e,t⟩

theorem extend_all (v : Valid P) (r : HasRankRaw P a) : a+ε₀≤allRankSup := by
  rw [←Above.sup_power,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  exact fun n=>Above.below_all (tower_rank v r n).1 (tower_rank v r n).2.2

theorem extend_stable (v : Valid P) (h : Stable P) (r : HasRankRaw P a) : a+ε₀≤stableSup := by
  rw [←Above.sup_power,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  exact fun n=>stable_le (tower_rank v r n).1 ((tower_rank v r n).2.1 h) (tower_rank v r n).2.2

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.tower_solid
#print axioms LogicUnity.CrossRepo.BOPath.Projection.tower_pure
#print axioms LogicUnity.CrossRepo.BOPath.Projection.tower_rank
#print axioms LogicUnity.CrossRepo.BOPath.Projection.extend
#print axioms LogicUnity.CrossRepo.BOPath.Projection.extend_all
#print axioms LogicUnity.CrossRepo.BOPath.Projection.extend_stable
