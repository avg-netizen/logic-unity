import LogicUnity.CrossRepo.DotWalls3EpsilonRoofNoFork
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
variable {i b:O}

/-- Every isolated self-depth epsilon index has the exact
two-target fork roof. The analogous pure-order-two Q₂
shape is now embedded around an arbitrary earlier demand.
This is uniform in order and in the isolated fixed index. -/
theorem isolated_self_depth_roof (hn:2≤n) (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:TransDepth i i)
    (bi:b < i) (gap:∀ j,b < j→j < i→ε_ j≠j):
    w i=(k i*ω+k i)*ω+k i+k i ∧ w i∈canonicalRange n := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have B:=long_base_of_self_depth hn hi earlier H
  let L:=k i
  let Q:=(L*ω+L)*ω
  have lQ:L≤Q:=B.base.L_lt_top.le.trans (le_self_add.trans (Ordinal.le_mul_left _ omega0_pos))
  have upto:R 1 Q (Q+L+L):=B.Q_after_reach L le_rfl
  have bound:Q+L+L≤w i:=B.greatest _ (rowsN_trans hR le_rfl one
    ((rowsN_laws1 hR one).between B.one lQ B.long) upto)
  have pos:w b∈PosMinSet R n:=by rw [posMinSet_eq_canonicalRange one hR];exact earlier b bi
  obtain ⟨q,D,hD⟩:=pos
  obtain ⟨u,sat,eu⟩:=hD.1
  have uL:∀ a,u a < L:=fun a=>((sat.1.monotone (Fin.le_last _)).trans_eq eu).trans_lt (lhB_lt_kappaB_of_lt hR one bi hi)
  have nested:Nested R n q D Q (Q+L):=by
    refine ⟨B.Q_rowTwo,fun a=>Q+(1+u a),⟨?_,?_⟩,?_,?_⟩
    · intro a b ab
      exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (sat.1 ab))
    · intro a b r d
      have rel:=sat.2 a b r d
      have le:=rowsN_le hR (by omega) rel
      exact (shift_second B (zero_lt_one.trans_le le_self_add) ((add_le_add_iff_left _).2 le)
        (B.base.one_add_lt (uL b)).le (by omega) (by omega)).2
        ((hardWall_shiftN hR hn B.base.wall_one le (by omega) (by omega)).2 rel)
    · exact lt_add_of_pos_right _ (zero_lt_one.trans_le le_self_add)
    · exact (add_lt_add_iff_left _).2 (B.base.one_add_lt (uL _))
  have top:ForkNested R n q D Q (Q+L) (Q+L+L):=
    ⟨nested,lt_add_of_pos_right _ B.base.pos,B.Q_second_rowTwo⟩
  obtain ⟨v,vp,⟨x,y,T⟩,low⟩:=fork_value hn ⟨_,_,_,top⟩
  have vw:v≤w i:=(low _ _ _ top).trans bound
  have eq:v=w i:=by
    rcases vw.lt_or_eq with vv|vv
    · have wall:=signedMinSet_subset_hardWall hR one (posMinSet_subset_signedMinSet R n vp)
      obtain ⟨j,hj,ej⟩:=exists_index_of_mem_wallsBelow (rows:=R) (B:=C) ⟨vv.trans (lhB_lt_B hi),wall⟩
      have ji:j < i:=by
        by_contra! h
        rcases h.lt_or_eq with l|rfl
        · exact (lhB_strictMono l hj).not_gt (ej.symm ▸ vv)
        · exact vv.ne ej.symm
      exact False.elim (no_fork_nested hn bi hi earlier gap hD v x y ⟨j,ji,ej.ge⟩ T)
    · exact vv
  exact ⟨le_antisymm (eq ▸ low _ _ _ top) bound,eq ▸ (by rw [←posMinSet_eq_canonicalRange one hR];exact vp)⟩

theorem least_missing_index_limit_of_zeta (hn:2≤n) {H:O} (hH:H < C)
    (bad:Walls3GlobalBoundBarrier.IsLeastNonPosWall R n H):
    ∃ i < I,w i=H∧ε_ i=i∧∀ b < i,∃ j,b < j∧j < i∧ε_ j=j := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  obtain ⟨i,hi,eq,D⟩:=least_missing_index_self_depth hn hH bad
  have pe:∀ j < i,w j∈canonicalRange n:=by
    intro j ji
    rw [←posMinSet_eq_canonicalRange one hR]
    exact bad.2.2 _ (eq ▸ lhB_strictMono ji hi) (lhB_wall (ji.trans hi))
  refine ⟨i,hi,eq,self_depth_epsilon_fixed D,fun b bi=>?_⟩
  by_contra! gap
  have h: w i∈canonicalRange n:=(isolated_self_depth_roof hn hi pe D bi gap).2
  apply bad.2.1
  rw [←eq,posMinSet_eq_canonicalRange one hR];exact h

#print axioms isolated_self_depth_roof
#print axioms least_missing_index_limit_of_zeta
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
