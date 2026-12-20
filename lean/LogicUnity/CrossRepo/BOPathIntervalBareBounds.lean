import LogicUnity.CrossRepo.BOPathIntervalWidths

/-!
# The bare construction is countable and no higher than the internal minimum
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

variable {v : Fin (n+1) → O} {s : ℕ}

namespace Bare

variable (t : Available)

theorem small (k : ℕ) : width t k < ω₁ := by
  obtain ⟨_,_,d⟩ := t k
  obtain ⟨_,a,_,q,_⟩ := compress d
  exact (width_le t q).trans_lt a

theorem countable : stage t < ω₁ := by
  apply Ordinal.iSup_lt_omega_one
  intro k
  have o := one_lt_omega0.trans omega0_lt_omega_one
  induction k with
  | zero => exact zero_lt_one.trans o
  | succ k ih =>
    rw [start]
    exact isPrincipal_add_omega 1 (isPrincipal_add_omega 1 ih o) (small t k)

theorem width_min (s : Feasible) (k : ℕ) : width t k ≤ minTop s k := by
  obtain ⟨T,v,p,d,u⟩ := realizes_min s k
  exact width_le t ⟨from_inside p _,v,d,u.le⟩

theorem below_min (s : Feasible) : stage t ≤ minStage s :=
  stage_le t (min_principal s) (min_one s) (fun k=>(width_min t s k).trans_lt (min_lt s _))

theorem cost (w : Valid P) : calls P ≤ width t (P.length+1) := by
  obtain ⟨T,_,v,d,e⟩ := fits_width t (P.length+1)
  have h := calls_below T.chainImage w (d.cert w (s:=0) (by omega))
  exact h.trans ((d.1.monotone (Fin.le_last _)).trans e)

theorem lower : allRankSup ≤ stage t := by
  refine Ordinal.iSup_le fun p=>?_
  exact ((rank_le_calls p.property.2.choose_spec).trans (cost t p.property.1)).trans
    (width_lt t _).le

theorem above_one : 1 < stage t :=
  (one_lt_omega0.trans ((omega0_lt_epsilon 0).trans epsilon_lt)).trans_le
    (Projection.stable_below.trans (lower t))

end Bare


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.small
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.countable
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.width_min
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.below_min
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.cost
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.lower
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Bare.above_one
