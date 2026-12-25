import LogicUnity.CrossRepo.DotWalls3EpsilonRoofNoForkGlued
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

/-- Full transfinite derivative law at the ZETA level,
including all isolated limits of zeta indices. -/
theorem zDepth_roof_exact (hn:2≤n) (d:O) {i:O} (di:d < i) (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n)
    (H:ZDepth d i) (N:¬ZDepth (d+1) i):
    w i=forkCap (k i)+w d ∧ w i∈canonicalRange n := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  induction d using WellFoundedLT.induction generalizing i with
  | ind d ih =>
    have fix:ε_ i=i:=markDepth_mark (M:=fun j:O=>ε_ j=j) H
    obtain ⟨b,bi,gap⟩:=markDepth_gap H N
    let c:=max b d
    have ci:c < i:=max_lt bi di
    have dc:d≤c:=le_max_right _ _
    have gap':∀ j,c < j→j < i→¬ZDepth d j:=fun j cj ji=>gap j ((le_max_left _ _).trans_lt cj) ji
    have B:=long_base_of_self_depth hn hi earlier (self_depth_iff_epsilon_fixed.2 fix)
    have bound:=zDepth_roof_lower hn di hi earlier H
    have dL:w d < k i:=lhB_lt_kappaB_of_lt hR one di hi
    have pos:w c ∈ PosMinSet R n:=by rw [posMinSet_eq_canonicalRange one hR];exact earlier c ci
    have posd:w d∈PosMinSet R n:=by rw [posMinSet_eq_canonicalRange one hR];exact earlier d di
    obtain ⟨q,D,hD⟩:=pos
    obtain ⟨p,E,hE,u,us,u0,ul⟩:=anchored_demand posd
    obtain ⟨t,ts,tl⟩:=hD.1
    let L:=k i
    let Q:=ForkCoord.root L
    let Fcap:=forkCap L
    have tL:∀ a,t a < L:=fun a=>((ts.1.monotone (Fin.le_last _)).trans_eq tl).trans_lt (lhB_lt_kappaB_of_lt hR one ci hi)
    have nested:Nested R n q D Q (Q+L):=by
      refine ⟨B.Q_rowTwo,fun a=>Q+(1+t a),⟨?_,?_⟩,?_,?_⟩
      · intro a b ab;exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (ts.1 ab))
      · intro a b r demand
        have rel:=ts.2 a b r demand
        have le:=rowsN_le hR (by omega) rel
        exact (shift_second B (zero_lt_one.trans_le le_self_add) ((add_le_add_iff_left _).2 le)
          (B.base.one_add_lt (tL b)).le (by omega) (by omega)).2
          ((hardWall_shiftN hR hn B.base.wall_one le (by omega) (by omega)).2 rel)
      · exact lt_add_of_pos_right _ (zero_lt_one.trans_le le_self_add)
      · exact (add_lt_add_iff_left _).2 (B.base.one_add_lt (tL _))
    have fork:ForkNested R n q D Q (Q+L) Fcap:=
      ⟨nested,lt_add_of_pos_right _ B.base.pos,B.Q_second_rowTwo⟩
    have top:ForkGlued R n q p D E Q (Q+L) Fcap (Fcap+w d):=by
      refine ⟨fork,⟨fun a=>Fcap+u a,⟨?_,?_⟩,by simp [u0],congrArg (fun a=>Fcap+a) ul⟩,
        zDepth_tail_reach hn d di hi earlier H⟩
      · intro a b ab;exact (add_lt_add_iff_left _).2 (us.1 ab)
      · intro a b r demand
        have rel:=us.2 a b r demand
        exact (global_postfork_shift B (rowsN_le hR (by omega) rel) (by omega) (by omega)).2 rel
    obtain ⟨v,vp,⟨x,y,z,T⟩,low⟩:=fork_glued_value hn ⟨_,_,_,_,top⟩
    have vw:v≤w i:=(low _ _ _ _ top).trans bound
    have eq:v=w i:=by
      rcases vw.lt_or_eq with vv|vv
      · have wall:=signedMinSet_subset_hardWall hR one (posMinSet_subset_signedMinSet R n vp)
        obtain ⟨j,hj,ej⟩:=exists_index_of_mem_wallsBelow (rows:=R) (B:=C) ⟨vv.trans (lhB_lt_B hi),wall⟩
        have ji:j < i:=by
          by_contra! h
          rcases h.lt_or_eq with l|rfl
          · exact (lhB_strictMono l hj).not_gt (ej.symm ▸ vv)
          · exact vv.ne ej.symm
        have exLower:∀ m < d,∀ j < I,m < j→(∀ t < j,w t∈canonicalRange n)→ZDepth m j→¬ZDepth (m+1) j→w j=forkCap (k j)+w m:=
          fun m md j jj mj pe HD ND=>(ih m md mj jj pe HD ND).1
        exact False.elim (no_fork_glued hn dc ci hi exLower earlier gap' hD hE v x y z ⟨j,ji,ej.ge⟩ T)
      · exact vv
    exact ⟨le_antisymm (eq ▸ low _ _ _ _ top) bound,eq ▸ (by rw [←posMinSet_eq_canonicalRange one hR];exact vp)⟩

theorem least_missing_index_zeta_self_depth (hn:2≤n) {H:O} (hH:H < C)
    (bad:Walls3GlobalBoundBarrier.IsLeastNonPosWall R n H):
    ∃ i < I,w i=H∧ZDepth i i := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  obtain ⟨i,hi,eq,fix⟩:=least_missing_index_epsilon_fixed hn hH bad
  have pe:∀ j < i,w j∈canonicalRange n:=by
    intro j ji
    rw [←posMinSet_eq_canonicalRange one hR]
    exact bad.2.2 _ (eq ▸ lhB_strictMono ji hi) (lhB_wall (ji.trans hi))
  refine ⟨i,hi,eq,?_⟩
  by_contra N
  obtain ⟨m,mi,HD,ND⟩:=markDepth_below (M:=fun j:O=>ε_ j=j) fix N
  have h:w i∈canonicalRange n:=(zDepth_roof_exact hn m mi hi pe HD ND).2
  apply bad.2.1
  rw [←eq,posMinSet_eq_canonicalRange one hR];exact h

#print axioms zDepth_roof_exact
#print axioms least_missing_index_zeta_self_depth
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
