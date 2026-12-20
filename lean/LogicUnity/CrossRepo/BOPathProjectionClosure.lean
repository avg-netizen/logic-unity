import LogicUnity.CrossRepo.BOPathProjectionNormal
import LogicUnity.CrossRepo.BOPathSeriesCutoff

/-!
# The gap is exactly failure of closure under adding ε₀

Adding a compact BO block above any stable tape leaves the result
strictly below the stable supremum.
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

open RawFrozenSuffixCopy RawStableCopy RawIsolatedProduct
open Alexander313.Carlson (coreBound)

theorem solid_extension (e : x<stableSup) (d : Above.Solid D b) : x+b<stableSup := by
  obtain ⟨P,v,s,r⟩ := stable_spectrum.mpr e
  exact below_stable (inflate_valid v d.ok) (stable_after_copy d.ok d.st v.starts s)
    (add_isolated v s d.ok d.iso r d.rank)

theorem core_room (e : x<stableSup) : x+coreBound<stableSup := solid_extension e Above.seed

theorem epsilon_room (e : x<stableSup) : x+ε₀<stableSup :=
  ((isNormal_add_right x).strictMono Series.core_large).trans (core_room e)

theorem stable_cover_iff : allRankSup=stableSup ↔
    ∀ P a,Valid P → HasRankRaw P a → ∃ Q,Valid Q ∧ Stable Q ∧ HasRankRaw Q a := by
  constructor
  · intro h P a v r
    exact stable_spectrum.mpr ((below_all v r).trans_eq h)
  · intro h
    refine le_antisymm ?_ stable_below
    apply Ordinal.iSup_le
    intro p
    exact (stable_spectrum.mp (h _ _ p.property.1 p.property.2.choose_spec)).le

theorem add_iff (e : ε₀≤b) (l : b≤coreBound) :
    allRankSup=stableSup ↔ ∀ P a,Valid P → HasRankRaw P a →
      ∃ Q,Valid Q ∧ HasRankRaw Q (a+b) := by
  constructor
  · intro h P a v r
    have z := core_room ((below_all v r).trans_eq h)
    exact all_spectrum.mpr (((add_le_add le_rfl l).trans_lt z).trans_eq h.symm)
  intro h
  exact stable_below.eq_or_lt.elim Eq.symm fun u=>by
    obtain ⟨P,v,r⟩ := all_spectrum.mpr u
    have k := all_spectrum.mp (h P _ v r)
    exact (k.not_ge (upper.trans (add_le_add le_rfl e))).elim

theorem add_epsilon_iff : allRankSup=stableSup ↔
    ∀ P a,Valid P → HasRankRaw P a → ∃ Q,Valid Q ∧ HasRankRaw Q (a+ε₀) :=
  add_iff le_rfl Series.core_large.le

theorem add_core_iff : allRankSup=stableSup ↔
    ∀ P a,Valid P → HasRankRaw P a → ∃ Q,Valid Q ∧ HasRankRaw Q (a+coreBound) :=
  add_iff Series.core_large.le le_rfl

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.solid_extension
#print axioms LogicUnity.CrossRepo.BOPath.Projection.core_room
#print axioms LogicUnity.CrossRepo.BOPath.Projection.epsilon_room
#print axioms LogicUnity.CrossRepo.BOPath.Projection.stable_cover_iff
#print axioms LogicUnity.CrossRepo.BOPath.Projection.add_iff
#print axioms LogicUnity.CrossRepo.BOPath.Projection.add_epsilon_iff
#print axioms LogicUnity.CrossRepo.BOPath.Projection.add_core_iff
