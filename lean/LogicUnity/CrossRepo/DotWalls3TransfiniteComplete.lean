import LogicUnity.CrossRepo.DotWalls3TransfiniteGeneralIndex

/-! Positive-wall completeness propagates through an entire
indexed tower. Successors use literal hard-wall translations
through all finite blocks, limits use cofinal earlier stages. -/
namespace LogicUnity.CrossRepo.DotWalls3Transfinite
open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralWallShiftKappa DotWallsPositiveCode RnGeneralCarlsonRecurrence
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem)
open RnCarlsonRecurrence (AddIndecomp)
open Walls3GlobalBoundBarrier Walls3MulOmegaPowOmega Walls3CaseBElimination Walls3OmegaPowOmegaClosure
open scoped Ordinal

variable {rows:Rows} {n:ℕ}

def PositiveThrough (rows:Rows) (n:ℕ) (W:O):Prop:=
  ∀ y≤W,HardWall rows y→y∈PosMinSet rows n

private theorem pick_mul_block {W y:O} (wp:0 < W) (yp:0 < y) (ym:y < W*ω):
    ∃ k:ℕ,W*(k:O) < y∧y≤W*(k:O)+W := by
  have eq:W*ω=⨆ k:ℕ,W*(k:O):=by
    rw [←Ordinal.iSup_natCast]
    exact (Ordinal.isNormal_mul_right wp).map_iSup ⟨ω,by rintro _ ⟨k,rfl⟩;exact (Ordinal.natCast_lt_omega0 k).le⟩
  rw [eq] at ym
  obtain ⟨j,hj⟩:=Ordinal.lt_iSup_iff.1 ym
  let ex:∃ j:ℕ,y≤W*(j:O):=⟨j,hj.le⟩
  let m:=Nat.find ex
  have hm:y≤W*(m:O):=Nat.find_spec ex
  have mne:m≠0:=by intro H;rw [H,Nat.cast_zero,mul_zero] at hm;exact yp.not_ge hm
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero mne
  refine ⟨k,?_,?_⟩
  · by_contra! no
    have le:m≤k:=Nat.find_min' ex no
    omega
  · rw [hk,Nat.cast_succ,mul_add,mul_one] at hm
    exact hm

theorem complete_below_mul_omega (hR:presents (· ≤ n) false rows) (hn:1≤n)
    {W:O} (wp:0 < W) (hw:HardWall rows W) (all:PositiveThrough rows n W):
    ∀ y < W*ω,HardWall rows y→y∈PosMinSet rows n := by
  intro y ym hy
  rcases eq_zero_or_pos y with rfl|yp
  · exact zero_mem_posMinSet hR hn
  obtain ⟨k,kw,wk⟩:=pick_mul_block wp yp ym
  let b:=W*(k:O)
  have bw:HardWall rows b:=hardWall_mul_nat hR hn hw k
  have bp:b∈PosMinSet rows n:=posMinSet_mul_nat hR hn (all W le_rfl hw) k
  have eq:b+(y-b)=y:=Ordinal.add_sub_cancel_of_le kw.le
  have rem:y-b≤W:=(add_le_add_iff_left b).1 (by rwa [eq])
  have rw':HardWall rows (y-b):=(wall_add_iff_of_wall_N hR hn bw _).1 (eq.symm ▸ hy)
  have p:=posMinSet_add_of_mem hR hn bp (all _ rem rw')
  rwa [eq] at p

noncomputable def indexedWall (rows:Rows) (B H a:O):O:=
  if a=0 then H else towerM H a+indexedR rows B H a

theorem indexedWall_zero (R:Rows) (B H:O):indexedWall R B H 0=H:=by simp [indexedWall]
theorem indexedWall_eq {B H a:O} (ap:0 < a):
    indexedWall rows B H a=towerM H a+indexedR rows B H a:=by simp [indexedWall,ap.ne']
theorem towerM_le_indexedWall (rows:Rows) (B H a:O):towerM H a ≤ indexedWall rows B H a:=by
  rcases eq_zero_or_pos a with rfl|ap
  · simp [indexedWall,towerM]
  · rw [indexedWall_eq ap];exact le_self_add

theorem indexedWall_mul_omega {B H a:O} (room:indexedR rows B H a≤towerM H a):
    indexedWall rows B H a*ω=towerM H (a+1):=by
  rcases eq_zero_or_pos a with rfl|ap
  · simp [indexedWall,towerM]
  · rw [indexedWall_eq ap,indexed_tower_succ_identity room]

theorem stage_complete (hR:presents (· ≤ n) false rows) (hn:1≤n)
    {M r:O} (S:WallStage rows n M r)
    (old:∀ y < M,HardWall rows y→y∈PosMinSet rows n):
    PositiveThrough rows n (M+r) := by
  intro y top hw
  rcases lt_or_ge y M with low|high
  · exact old y low hw
  rcases top.lt_or_eq with lt|eq
  · exact False.elim (hw M high (M+r) lt S.reach)
  · exact eq ▸ S.positive

theorem indexed_tower_complete (hR:presents (· ≤ n) false rows) (hn:1≤n)
    {B H J:O} (hp:0 < H) (hw:HardWall rows H) (complete:PositiveThrough rows n H)
    (stage:∀ a,0 < a→a≤J→WallStage rows n (towerM H a) (indexedR rows B H a))
    (room:∀ a,0 < a→a≤J→indexedR rows B H a≤towerM H a) :
    ∀ a≤J,PositiveThrough rows n (indexedWall rows B H a) := by
  intro a
  induction a using Ordinal.limitRecOn with
  | zero=>intro _;simpa [indexedWall] using complete
  | add_one a ih =>
    intro aJ
    have aj:a≤J:=(lt_add_one a).le.trans aJ
    have ap:0 < a+1:=zero_le.trans_lt (lt_add_one a)
    rw [indexedWall_eq ap]
    apply stage_complete hR hn (stage _ ap aJ)
    rcases eq_zero_or_pos a with rfl|a0
    · simpa [towerM] using complete_below_mul_omega hR hn hp hw complete
    · have old:=ih aj
      have prior:=stage a a0 aj
      have wp:0 < indexedWall rows B H a:=
        (mul_pos hp (Ordinal.opow_pos _ Ordinal.omega0_pos)).trans_le (towerM_le_indexedWall rows B H a)
      have wwall:HardWall rows (indexedWall rows B H a):=by rw [indexedWall_eq a0];exact prior.wall
      rw [←indexedWall_mul_omega (room a a0 aj)]
      exact complete_below_mul_omega hR hn wp wwall old
  | limit a lim ih=>
    intro aJ
    haveI:Small.{0} (Set.Iio a):=small_Iio _
    rw [indexedWall_eq lim.bot_lt]
    apply stage_complete hR hn (stage a lim.bot_lt aJ)
    intro y ym yw
    rw [←towerM_limit hp lim] at ym
    obtain ⟨i,hi⟩:=Ordinal.lt_iSup_iff.1 ym
    exact ih i.1 i.2 (i.2.le.trans aJ) y
      (hi.le.trans (towerM_le_indexedWall rows B H i.1)) yw

#print axioms indexed_tower_complete
end LogicUnity.CrossRepo.DotWalls3Transfinite
