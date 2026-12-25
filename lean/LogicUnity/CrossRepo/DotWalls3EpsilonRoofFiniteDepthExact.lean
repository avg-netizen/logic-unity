import LogicUnity.CrossRepo.DotWalls3EpsilonRoofNoContinuedN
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

/-- The single uniform law for every finite derivative depth.
Every isolated point of the d-th derivative has the exact roof
κ·ω+κ+d, and is a genuine positive value. The only hypothesis
on earlier walls is positivity, not a recursive calibration. -/
theorem finite_depth_roof_exact (hn:2≤n) (d:ℕ) {i:O} (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:Depth d i) (N:¬Depth (d+1) i) :
    w i=k i*ω+k i+(d:O) ∧ w i∈canonicalRange n := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  induction d using Nat.strong_induction_on generalizing i with
  | h d ih =>
    have e:=depth_eps H
    obtain ⟨b,bi,gap⟩:=depth_gap H N
    by_cases dp:0 < d
    · have B:=epsilon_base hn hi e earlier
      have bound:=depth_roof_lower hn hi earlier H
      have pos:w b ∈ PosMinSet R n:=by rw [posMinSet_eq_canonicalRange one hR];exact earlier b bi
      obtain ⟨q,D,hD⟩:=pos
      obtain ⟨u,sat,eu⟩:=hD.1
      have nested:=B.nested_top sat (eu.symm ▸ lhB_lt_kappaB_of_lt hR one bi hi)
      have top:ContinuedN R n q D d (k i*ω) (k i*ω+k i) (k i*ω+k i+(d:O)):=
        ⟨nested,le_rfl,depth_tail_reach hn d hi earlier H⟩
      obtain ⟨v,vp,⟨x,y,T⟩,low⟩:=continuedN_value hR hn dp ⟨_,_,_,top⟩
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
          have exactLower:∀ m < d,∀ t < I,(∀ a < t,w a∈canonicalRange n)→Depth m t→¬Depth (m+1) t→w t=k t*ω+k t+(m:O):=
            fun m md t tI pe HD ND=>(ih m md tI pe HD ND).1
          exact False.elim (no_continuedN hn dp exactLower bi hi earlier gap hD v x y ⟨j,ji,ej.ge⟩ T)
        · exact vv
      exact ⟨le_antisymm (eq ▸ low _ _ _ top) bound,eq ▸ (by rw [←posMinSet_eq_canonicalRange one hR];exact vp)⟩
    · have eq:d=0:=by omega
      subst d
      simpa using isolated_epsilon_roof hn hi e earlier bi gap

theorem least_missing_index_all_depths (hn:2≤n) {H:O} (hH:H < C)
    (bad:Walls3GlobalBoundBarrier.IsLeastNonPosWall R n H):
    ∃ i < I,w i=H∧∀ d,Depth d i := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  obtain ⟨i,hi,eq,e⟩:=DotWalls3Transfinite.least_missing_wall_index_epsilon hn hH bad
  have pe:∀ j < i,w j∈canonicalRange n:=by
    intro j ji
    rw [←posMinSet_eq_canonicalRange one hR]
    exact bad.2.2 _ (eq ▸ lhB_strictMono ji hi) (lhB_wall (ji.trans hi))
  refine ⟨i,hi,eq,fun d=>?_⟩
  induction d with
  | zero => exact e
  | succ d hd =>
    by_contra N
    have h: w i∈canonicalRange n:=(finite_depth_roof_exact hn d hi pe hd N).2
    apply bad.2.1
    rw [←eq,posMinSet_eq_canonicalRange one hR];exact h

#print axioms finite_depth_roof_exact
#print axioms least_missing_index_all_depths
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
