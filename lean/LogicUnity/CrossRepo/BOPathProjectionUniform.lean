import LogicUnity.CrossRepo.BOPathProjectionSweep

/-!
# If stable ranks miss anything they are cofinal at bounded depth and width

A single witness controls both bounds. Every output of its first M
satisfies them, even over unbounded fundamental indices.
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
open RawAncestrySignatures RawOrderedCopy RawCompletionCost RawStableSweep
open RawCompletionLocality RawPersistentPrefix RawStablePrefixAccess
open RawStableCopy Relation
variable {d h u z p q : ℕ} {r r' : Row × ℕ}

theorem Profile.first (v : Valid P) (t : Profile P d n) (e : FirstMExit P Q) :
    Profile Q (4*d) (n+4*d) := by
  obtain ⟨R,p,_,u⟩ := e
  have w := valid_path v (show Reaches P R from p.mono fun _ _ h=>h.1)
  exact (t.from v w (before_from v p)).materialize w u

theorem output_profile (v : Valid P) (e : FirstMExit P Q) :
    Profile Q (4*P.length) (5*P.length+2) := by
  rw [show 5*P.length+2=P.length+2+4*P.length by omega]
  exact (basic_profile v).first v e

def Saturated (d n : ℕ) : Prop :=
  ∀ x<stableSup,∃ Q y, Valid Q ∧ Stable Q ∧ Profile Q d n ∧ HasRankRaw Q y ∧ x<y

theorem saturates (v : Valid P) (r : HasRankRaw P a) (e : stableSup≤a) :
    Saturated (4*P.length) (5*P.length+2) := by
  intro x h
  obtain ⟨Q,y,m,t,g⟩ := (reaches_cut v r).mp e x h
  exact ⟨Q,y,valid_path v (literal_exit m),exit_stable v m,output_profile v m,t,g⟩

theorem bounded_if_gap (l : stableSup<allRankSup) :
    ∃ n,Saturated (4*n) (5*n+2) := by
  obtain ⟨P,v,r⟩ := all_spectrum.mpr l
  exact ⟨_,saturates v r le_rfl⟩

theorem equal_of_width_bounds
    (k : ∀ n, ∃ x<stableSup, ∀ P a,Valid P → Stable P →
      (∀ r∈P,r.1.length≤n) → HasRankRaw P a → a≤x) :
    allRankSup=stableSup := by
  apply stable_below.eq_or_lt.elim Eq.symm
  intro l
  obtain ⟨n,t⟩ := bounded_if_gap l
  obtain ⟨x,b,g⟩ := k (5*n+2)
  obtain ⟨Q,y,v,s,p,r,h⟩ := t x b
  exact (h.not_ge (g Q y v s p.width r)).elim

theorem equal_of_depth_bounds
    (k : ∀ n, ∃ x<stableSup, ∀ P a,Valid P → Stable P →
      (∀ p,p≤P.length → depth P p≤n) → HasRankRaw P a → a≤x) :
    allRankSup=stableSup := by
  apply stable_below.eq_or_lt.elim Eq.symm
  intro l
  obtain ⟨n,t⟩ := bounded_if_gap l
  obtain ⟨x,b,g⟩ := k (4*n)
  obtain ⟨Q,y,v,s,p,r,h⟩ := t x b
  exact (h.not_ge (g Q y v s p.chain r)).elim

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.Profile.first
#print axioms LogicUnity.CrossRepo.BOPath.Projection.output_profile
#print axioms LogicUnity.CrossRepo.BOPath.Projection.saturates
#print axioms LogicUnity.CrossRepo.BOPath.Projection.bounded_if_gap
#print axioms LogicUnity.CrossRepo.BOPath.Projection.equal_of_width_bounds
#print axioms LogicUnity.CrossRepo.BOPath.Projection.equal_of_depth_bounds
