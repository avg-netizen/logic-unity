import LogicUnity.CrossRepo.BOPathIntervalFull
import LogicUnity.CrossRepo.BOPathProjectionClosure

/-!
# Closure of the positive image stage under all raw ranks
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}

open Projection (calls rank_le_calls)
open JointPinsFullDemandReduction
open SubtleOmega (imageSystem)
open Projection (stableSup all_spectrum stable_below below_stable upper)

theorem shift (t : Full) (w : Valid P) (h : x<posStageOneI) :
    x+1+calls P < posStageOneI := by
  rw [posStageOneI_eq_iSup_fullFactTop t] at h
  obtain ⟨k,l⟩ := Ordinal.lt_iSup_iff.mp h
  exact ((add_le_add (add_le_add l.le le_rfl) le_rfl).trans
    (full_cost t w k)).trans_lt (leastTopFact_lt_posStageOneI (fullFactTop_spec t _))

theorem pos (t : Full) : 0 < posStageOneI :=
  zero_le.trans_lt (leastTopFact_lt_posStageOneI (fullFactTop_spec t 0))

theorem shift_rank (t : Full) (h : x<posStageOneI) (l : y<allRankSup) :
    x+y<posStageOneI := by
  obtain ⟨P,v,r⟩ := all_spectrum.mpr l
  exact (add_le_add le_self_add (rank_le_calls r)).trans_lt (shift t v h)

theorem below (t : Full) : allRankSup ≤ posStageOneI := by
  by_contra! h
  simpa using shift_rank t (pos t) h

theorem principal (t : Full) (e : allRankSup=posStageOneI) : IsPrincipal (·+·) allRankSup :=
  fun _ _ h k => (shift_rank t (h.trans_eq e) k).trans_eq e.symm

theorem epsilon_lt : ε₀<stableSup :=
  Series.core_large.trans (below_stable Above.seed.ok Above.seed.st Above.seed.rank)

theorem collapse (h : IsPrincipal (·+·) allRankSup) : allRankSup=stableSup :=
  stable_below.eq_or_lt.elim Eq.symm (fun l =>
    ((h l (epsilon_lt.trans l)).not_ge upper).elim)

theorem strictly (t : Full) (h : stableSup<allRankSup) : allRankSup<posStageOneI :=
  (below t).lt_of_ne fun e => h.ne (collapse (principal t e)).symm


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.shift
#print axioms LogicUnity.CrossRepo.BOPath.Interval.pos
#print axioms LogicUnity.CrossRepo.BOPath.Interval.shift_rank
#print axioms LogicUnity.CrossRepo.BOPath.Interval.below
#print axioms LogicUnity.CrossRepo.BOPath.Interval.principal
#print axioms LogicUnity.CrossRepo.BOPath.Interval.epsilon_lt
#print axioms LogicUnity.CrossRepo.BOPath.Interval.collapse
#print axioms LogicUnity.CrossRepo.BOPath.Interval.strictly
