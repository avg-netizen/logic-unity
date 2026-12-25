import LogicUnity.CrossRepo.DotWalls3EpsilonRoofNoContinued
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence DotWallsPositiveCode RoadWalls3EpsLaw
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

/-- Exact roof at every isolated limit of epsilon numbers.
No special assumption about the first R3 pair is needed.
The extra point is demanded by a positive three-part wrapper:
a second-row pair containing an earlier pattern, with its
source still reaching one further point. -/
theorem isolated_limit_epsilon_roof (hn:2≤n) (hi:i < I) (e:ω^i=i)
    (earlier:∀ j < i,w j∈canonicalRange n)
    (lim:LimitEps i) (bi:b < i)
    (gap:∀ j,b < j→j < i→¬LimitEps j) :
    w i=k i*ω+k i+1 ∧ w i∈canonicalRange n := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have B:=epsilon_base hn hi e earlier
  have bound:k i*ω+k i+1≤w i:=Order.add_one_le_of_lt (limit_epsilon_roof_strict hn hi e earlier lim.2)
  have pos:w b ∈ PosMinSet R n:=by rw [posMinSet_eq_canonicalRange one hR];exact earlier b bi
  obtain ⟨q,D,hD⟩:=pos
  obtain ⟨u,sat,eu⟩:=hD.1
  have nested:=B.nested_top sat (eu.symm ▸ lhB_lt_kappaB_of_lt hR one bi hi)
  have top:Continued R n q D (k i*ω) (k i*ω+k i) (k i*ω+k i+1):=
    ⟨nested,lt_add_one _,limit_epsilon_tail_reach hn hi e earlier lim.2⟩
  obtain ⟨v,vp,⟨x,y,T⟩,low⟩:=continued_value hn ⟨_,_,_,top⟩
  have vw:v≤w i:=(low _ _ _ top).trans bound
  have eq:v=w i:=by
    rcases vw.lt_or_eq with vv|vv
    · have wall:=signedMinSet_subset_hardWall hR one (posMinSet_subset_signedMinSet R n vp)
      obtain ⟨j,hj,ej⟩:=exists_index_of_mem_wallsBelow (rows:=R) (B:=C) ⟨vv.trans (lhB_lt_B hi),wall⟩
      have ji:j < i:=by
        by_contra! h
        rcases h.lt_or_eq with h|rfl
        · exact (lhB_strictMono h hj).not_gt (ej.symm ▸ vv)
        · exact vv.ne ej.symm
      exact False.elim (no_continued hn bi hi earlier gap hD v x y ⟨j,ji,ej.ge⟩ T)
    · exact vv
  exact ⟨le_antisymm (eq ▸ low _ _ _ top) bound,eq ▸ (by rw [←posMinSet_eq_canonicalRange one hR];exact vp)⟩

theorem least_missing_index_limit_of_limits (hn:2≤n) {H:O} (hH:H < C)
    (bad:Walls3GlobalBoundBarrier.IsLeastNonPosWall R n H) :
    ∃ i < I,w i=H∧ω^i=i∧LimitEps i∧∀ b < i,∃ j,b < j∧j < i∧LimitEps j := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  obtain ⟨i,hi,eq,e,lim⟩:=least_missing_index_limit_of_epsilons hn hH bad
  have pe:∀ j < i,w j∈canonicalRange n:=by
    intro j ji
    rw [←posMinSet_eq_canonicalRange one hR]
    exact bad.2.2 _ (eq ▸ lhB_strictMono ji hi) (lhB_wall (ji.trans hi))
  have L:LimitEps i:=⟨eps_pos e,lim⟩
  refine ⟨i,hi,eq,e,L,fun b bi=>?_⟩
  by_contra! gap
  have h:= (isolated_limit_epsilon_roof hn hi e pe L bi gap).2
  apply bad.2.1
  rw [←eq,posMinSet_eq_canonicalRange one hR];exact h

#print axioms isolated_limit_epsilon_roof
#print axioms least_missing_index_limit_of_limits
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
