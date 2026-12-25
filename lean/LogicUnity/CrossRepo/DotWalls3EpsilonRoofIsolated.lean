import LogicUnity.CrossRepo.DotWalls3EpsilonRoofBase
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open DotWallsPositiveCode RoadWalls3EpsLaw Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {n:ℕ}
local notation "R" => canon (· ≤ n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R C
local notation "w" => lhB R C
local notation "k" => kappaB R C
variable {i b:O}

/-- At an arbitrary isolated epsilon index, assuming only the
strictly earlier walls are positive, the wall is precisely the
least nested roof of ANY positive demand whose own value is
past the previous epsilon. In particular it is itself positive. -/
theorem isolated_epsilon_roof (hn:2≤n) (hi:i < I) (e:ω^i=i)
    (earlier:∀ j < i,w j∈canonicalRange n) (bi:b < i)
    (gap:∀ j, b < j → j < i → ω^j ≠ j) :
    w i=k i*ω+k i ∧ w i∈canonicalRange n := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have B:=epsilon_base hn hi e earlier
  have bound:=epsilon_roof_lower hn hi e earlier
  have pos : w b ∈ PosMinSet R n := by rw [posMinSet_eq_canonicalRange one hR];exact earlier b bi
  obtain ⟨q,D,hD⟩:=pos
  obtain ⟨u,sat,eu⟩:=hD.1
  have top:=B.nested_top sat (eu.symm ▸ lhB_lt_kappaB_of_lt hR one bi hi)
  obtain ⟨v,vp,⟨x,xn⟩,low⟩:=nested_value hn ⟨_,_,top⟩
  have vw:v≤w i:=(low _ _ top).trans bound
  have eq:v=w i:=by
    rcases vw.lt_or_eq with vv|vv
    · have wall:=signedMinSet_subset_hardWall hR one (posMinSet_subset_signedMinSet R n vp)
      obtain ⟨j,hj,ej⟩:=exists_index_of_mem_wallsBelow (rows:=R) (B:=C)
        ⟨vv.trans (lhB_lt_B hi),wall⟩
      have ji:j < i:=by
        by_contra! h
        rcases h.lt_or_eq with h|rfl
        · exact (lhB_strictMono h hj).not_gt (ej.symm ▸ vv)
        · exact vv.ne ej.symm
      exact False.elim (no_nested hn bi hi earlier gap hD v x ⟨j,ji,ej.ge⟩ xn)
    · exact vv
  exact ⟨le_antisymm (eq ▸ low _ _ top) bound,eq ▸ (by rw [←posMinSet_eq_canonicalRange one hR];exact vp)⟩

#print axioms isolated_epsilon_roof
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
