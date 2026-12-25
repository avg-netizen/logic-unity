import LogicUnity.CrossRepo.DotWalls3TransfiniteGeneralExactIndex

/-! Self-extension: from a completed R3 wall tower through exponent a,
the actual index of its top is C·ω^a. Its entire positive initial
wall enumeration supplies a new tower through that index. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open RnCarlsonRecurrence (AddIndecomp)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)
open LogicUnity.CrossRepo.R3CoreAgreement
open Alexander313.Carlson (coreBound)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

structure R3Bootstrap (R:Rows) (T a:O):Prop where
  pos:0 < a
  room:∀ i,0 < i→i ≤ a→indexedR R (coreBoundN 3) T i≤towerM T i
  complete:PositiveThrough R 3 (indexedWall R (coreBoundN 3) T a)
  idx:towerM (canonicalAnswer 2) a < thetaB R (coreBoundN 3)
  index_eq:lhB R (coreBoundN 3) (towerM (canonicalAnswer 2) a)=indexedWall R (coreBoundN 3) T a

theorem first_target_complete {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T):
    PositiveThrough R 3 T := by
  intro y yt hw
  rcases yt.lt_or_eq with lt|rfl
  · have mem: y∈canonicalRange 2:=(wall_below_first_target_iff hR first zt edge lt).1 hw
    rw [posMinSet_eq_canonicalRange (by decide:1≤3) hR]
    exact canonicalRange_subset_of_le (by decide:1≤2) (by decide:2≤3) mem
  · exact first_row3_target_mem_posMinSet hR zt edge first

theorem bootstrap_build {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z J:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (jp:0 < J) (JB:J < thetaB R (coreBoundN 3))
    (positive:∀ i ≤ J,lhB R (coreBoundN 3) i∈PosMinSet R 3)
    (room:∀ i,0 < i→i ≤ J→indexedR R (coreBoundN 3) T i≤towerM T i):
    R3Bootstrap R T J := by
  let B:=coreBoundN 3
  let C:=canonicalAnswer 2
  have big:coreBound < T:=(coreBound_lt_third_source hR zt edge).trans zt
  have tp:0 < T:=zero_le.trans_lt big
  have Cp:0 < C:=zero_lt_canonicalAnswerN (by decide)
  have pos:T∈PosMinSet R 3:=first_row3_target_mem_posMinSet hR zt edge first
  have hw:HardWall R T:=signedMinSet_subset_hardWall hR (by decide)
    (posMinSet_subset_signedMinSet R 3 pos)
  have tb:T < B:=by
    rw [posMinSet_eq_canonicalRange (by decide:1≤3) hR] at pos
    obtain ⟨c,hc,eq⟩:=pos
    rw [←eq]
    exact canonicalValue_lt_coreBoundN hc
  have stage:=wallStage_indexed_general hR (by decide) (coreBoundN_add_indecomp (by decide:1≤3))
    JB tp hw (first_third_root_eq_coreBound hR first zt edge).2
    (first_row3_target_mem_posMinSet hR zt edge first) positive room
  have within:∀ i ≤ J,indexedWall R B T i < B:=by
    intro i ij
    rcases eq_zero_or_pos i with rfl|ip
    · simpa [indexedWall] using tb
    · rw [indexedWall_eq ip]
      have p: towerM T i+indexedR R B T i∈PosMinSet R 3:=(stage i ip ij).positive
      rw [posMinSet_eq_canonicalRange (by decide:1≤3) hR] at p
      obtain ⟨c,hc,eq⟩:=p
      rw [←eq]
      exact canonicalValue_lt_coreBoundN hc
  obtain ⟨CB,HC⟩:=first_target_index hR first zt edge tb
  obtain ⟨jB,jeq⟩:=indexed_tower_actual_index hR (by decide) (coreBoundN_add_indecomp (by decide:1≤3))
    tp Cp CB HC stage room within J le_rfl
  exact ⟨jp,room,indexed_tower_complete hR (by decide) tp hw (first_target_complete hR first zt edge)
    stage room J le_rfl,jB,jeq⟩

theorem bootstrap_initial {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T):
    R3Bootstrap R T (canonicalAnswer 2) := by
  let C:=canonicalAnswer 2
  let B:=coreBoundN 3
  have big:coreBound < T:=(coreBound_lt_third_source hR zt edge).trans zt
  have tp:0 < T:=zero_le.trans_lt big
  have pos:T∈PosMinSet R 3:=first_row3_target_mem_posMinSet hR zt edge first
  have tb:T < B:=by
    rw [posMinSet_eq_canonicalRange (by decide:1≤3) hR] at pos
    obtain ⟨c,hc,eq⟩:=pos
    rw [←eq];exact canonicalValue_lt_coreBoundN hc
  obtain ⟨CB,HC⟩:=first_target_index hR first zt edge tb
  have ll:∀ i ≤ C,lhB R B i≤T:=by
    intro i ic
    rcases ic.lt_or_eq with lt|eq
    · exact HC ▸ (lhB_strictMono lt CB).le
    · rw [eq,HC]
  apply bootstrap_build hR first zt edge (zero_lt_canonicalAnswerN (by decide)) CB
  · intro i ic
    exact first_target_complete hR first zt edge _ (ll i ic) (lhB_wall (ic.trans_lt CB))
  · intro i ip ic
    calc indexedR R B T i≤T+T := (add_le_add_iff_left _).2 (ll i ic)
      _=T*2:=by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
      _≤T*ω:=(Ordinal.isNormal_mul_right tp).monotone (by exact_mod_cast (Ordinal.natCast_lt_omega0 2).le)
      _≤towerM T i:=by
        have a1:1 ≤ i:=Order.one_le_iff_pos.2 ip
        simpa [towerM] using (towerM_mono tp).monotone a1

theorem bootstrap_step {R:Rows} (hR:presents (· ≤ 3) false R)
    {T z a:O} (first:RowTargetsAbove R 3 T) (zt:z < T) (edge:R 3 z T)
    (old:R3Bootstrap R T a):
    R3Bootstrap R T (towerM (canonicalAnswer 2) a) := by
  let C:=canonicalAnswer 2
  let B:=coreBoundN 3
  let J:=towerM C a
  let Q:=indexedWall R B T a
  have tp:0 < T:=zero_le.trans_lt ((coreBound_lt_third_source hR zt edge).trans zt)
  have Cp:0 < C:=zero_lt_canonicalAnswerN (by decide)
  have Jp:0 < J:=mul_pos Cp (Ordinal.opow_pos _ Ordinal.omega0_pos)
  have hH:T≤Q:=by
    have le:towerM T 0≤towerM T a:=(towerM_mono tp).monotone zero_le
    exact (show T≤towerM T a by simpa [towerM] using le).trans (towerM_le_indexedWall R B T a)
  have Qp:0 < Q:=tp.trans_le hH
  have bound:∀ i ≤ J,lhB R B i≤Q:=by
    intro i ij
    rcases ij.lt_or_eq with lt|eq
    · change lhB R (coreBoundN 3) i ≤ indexedWall R (coreBoundN 3) T a
      rw [←old.index_eq]
      exact (lhB_strictMono lt old.idx).le
    · rw [eq,old.index_eq]
  apply bootstrap_build hR first zt edge Jp old.idx
  · intro i ij
    exact old.complete _ (bound i ij) (lhB_wall (ij.trans_lt old.idx))
  · intro i ip ij
    by_cases ia:i ≤ a
    · exact old.room i ip ia
    · have ai:a < i:=not_le.mp ia
      have aa:a+1 ≤ i:=Order.add_one_le_of_lt ai
      calc indexedR R B T i≤Q+Q:=add_le_add hH (bound i ij)
        _=Q*2:=by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
        _≤Q*ω:=(Ordinal.isNormal_mul_right Qp).monotone (by exact_mod_cast (Ordinal.natCast_lt_omega0 2).le)
        _=towerM T (a+1):=indexedWall_mul_omega (old.room a old.pos le_rfl)
        _≤towerM T i:=(towerM_mono tp).monotone aa

#print axioms bootstrap_initial
#print axioms bootstrap_step
end LogicUnity.CrossRepo.DotWalls3Transfinite
