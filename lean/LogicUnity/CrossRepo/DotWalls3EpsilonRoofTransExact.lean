import LogicUnity.CrossRepo.DotWalls3EpsilonRoofNoGlued
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence DotWallsPositiveCode RoadWalls3EpsLaw
open scoped Ordinal
variable {n:ℕ}
local notation "R" => canon (· ≤ n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R C
local notation "w" => lhB R C
local notation "k" => kappaB R C

/-- For EVERY ordinal derivative counter d strictly below i,
if i is isolated at exactly depth d, the exact wall is
κ(i)·ω+κ(i)+w(d), where w is the actual wall enumerator.
The earlier walls must be positive; no further calibration
or recursive description of w(d) is assumed. -/
theorem transDepth_roof_exact (hn:2≤n) (d:O) {i:O} (di:d < i) (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n)
    (H:TransDepth d i) (N:¬TransDepth (d+1) i):
    w i=k i*ω+k i+w d ∧ w i∈canonicalRange n := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  induction d using WellFoundedLT.induction generalizing i with
  | ind d ih =>
    have eps:=transDepth_eps H
    obtain ⟨b,bi,gap⟩:=transDepth_gap H N
    let c:=max b d
    have ci:c < i:=max_lt bi di
    have dc:d≤c:=le_max_right _ _
    have gap':∀ j,c < j→j < i→¬TransDepth d j:=fun j cj ji=>gap j ((le_max_left _ _).trans_lt cj) ji
    have B:=epsilon_base hn hi eps earlier
    have bound:=transDepth_roof_lower hn di hi earlier H
    have dL:w d < k i:=lhB_lt_kappaB_of_lt hR one di hi
    have pos:w c ∈ PosMinSet R n:=by rw [posMinSet_eq_canonicalRange one hR];exact earlier c ci
    have posd:w d∈PosMinSet R n:=by rw [posMinSet_eq_canonicalRange one hR];exact earlier d di
    obtain ⟨q,D,hD⟩:=pos
    obtain ⟨p,E,hE,u,us,u0,ul⟩:=anchored_demand posd
    obtain ⟨t,ts,tl⟩:=hD.1
    have nested:=B.nested_top ts (tl.symm ▸ lhB_lt_kappaB_of_lt hR one ci hi)
    let cap:=k i*ω+k i
    have top:Glued R n q p D E (k i*ω) cap (cap+w d):=by
      refine ⟨nested,⟨fun a=>cap+u a,⟨?_,?_⟩,by simp [u0],congrArg (fun a=>cap+a) ul⟩,transDepth_tail_reach hn d di hi earlier H⟩
      · intro a b ab
        exact (add_lt_add_iff_left _).2 (us.1 ab)
      · intro a b r demand
        have rel:=us.2 a b r demand
        have le:=rowsN_le hR (by omega) rel
        have bl:u b≤k i:=((us.1.monotone (Fin.le_last _)).trans_eq ul).trans dL.le
        exact (postcap_shift B le bl (by omega) (by omega)).2 rel
    obtain ⟨v,vp,⟨x,y,T⟩,low⟩:=glued_value hn ⟨_,_,_,top⟩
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
        have exLower:∀ m < d,∀ j < I,m < j→(∀ t < j,w t∈canonicalRange n)→TransDepth m j→¬TransDepth (m+1) j→w j=k j*ω+k j+w m:=
          fun m md j jj mj pe HD ND=>(ih m md mj jj pe HD ND).1
        exact False.elim (no_glued hn dc ci hi exLower earlier gap' hD hE v x y ⟨j,ji,ej.ge⟩ T)
      · exact vv
    exact ⟨le_antisymm (eq ▸ low _ _ _ top) bound,eq ▸ (by rw [←posMinSet_eq_canonicalRange one hR];exact vp)⟩

theorem least_missing_index_self_depth (hn:2≤n) {H:O} (hH:H < C)
    (bad:Walls3GlobalBoundBarrier.IsLeastNonPosWall R n H):
    ∃ i < I,w i=H∧TransDepth i i := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  obtain ⟨i,hi,eq,e⟩:=DotWalls3Transfinite.least_missing_wall_index_epsilon hn hH bad
  have pe:∀ j < i,w j∈canonicalRange n:=by
    intro j ji
    rw [←posMinSet_eq_canonicalRange one hR]
    exact bad.2.2 _ (eq ▸ lhB_strictMono ji hi) (lhB_wall (ji.trans hi))
  refine ⟨i,hi,eq,?_⟩
  by_contra N
  obtain ⟨m,mi,HD,ND⟩:=transDepth_below e N
  have h:w i∈canonicalRange n:=(transDepth_roof_exact hn m mi hi pe HD ND).2
  apply bad.2.1
  rw [←eq,posMinSet_eq_canonicalRange one hR];exact h

#print axioms transDepth_roof_exact
#print axioms least_missing_index_self_depth
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
