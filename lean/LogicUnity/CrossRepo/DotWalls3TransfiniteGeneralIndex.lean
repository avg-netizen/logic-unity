import LogicUnity.CrossRepo.DotWalls3TransfiniteExactIndex

/-! A general tower driven by the actual order-n hard-wall
enumerator (not just the order-two part). The sole reach hypothesis
is positive endpoints in the chosen initial index interval; the
arithmetic room hypothesis keeps the exponent law literal. -/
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

theorem lhB_one_exact (hR:presents (· ≤ n) false rows) (hn:1≤n)
    {B:O} (hB:0 < B) (h1:1 < thetaB rows B):
    lhB rows B 1=1 := by
  have hz:=lhB_zero hR hn hB
  have one_le:1≤lhB rows B 1:=Order.one_le_iff_pos.2
    (hz ▸ lhB_strictMono zero_lt_one h1)
  have oneB:1 < B:=one_le.trans_lt (lhB_lt_B h1)
  have oneW:Wall (rows 1) 1:=by
    have p:1∈PosMinSet rows n:=by
      simpa using add_one_mem_posMinSet hR hn (zero_mem_posMinSet hR hn)
    exact signedMinSet_subset_hardWall hR hn (posMinSet_subset_signedMinSet rows n p)
  obtain ⟨i,ib,eq⟩:=exists_index_of_mem_wallsBelow (rows:=rows) (B:=B) ⟨oneB,oneW⟩
  have ip:0 < i:=by
    apply pos_iff_ne_zero.2
    intro z
    rw [z,hz] at eq
    exact zero_ne_one eq
  have il: i≤1:=by
    by_contra! bad
    exact (lhB_strictMono bad ib).not_ge (eq.symm ▸ one_le)
  have ie:i=1:=le_antisymm il (Order.one_le_iff_pos.2 ip)
  rwa [ie] at eq

theorem lhB_succ_exact (hR:presents (· ≤ n) false rows) (hn:2≤n)
    {B a:O} (hB:AddIndecomp B) (as':a+1 < thetaB rows B):
    lhB rows B (a+1)=lhB rows B a+1 := by
  have aB:a < thetaB rows B:=(lt_add_one a).trans as'
  have oneB:1 < thetaB rows B:=(show 1≤a+1 from le_add_self).trans_lt as'
  rw [lhB_add hR hn hB aB oneB,lhB_one_exact hR (by omega) hB.1 oneB]

noncomputable def indexedR (rows:Rows) (B H a:O):O:=H+lhB rows B a

theorem indexedR_limit {B H a:O} (hR:presents (· ≤ n) false rows)
    (hn:1≤n) (lim:Order.IsSuccLimit a) (al:a < thetaB rows B):
    (⨆ i:Set.Iio a,indexedR rows B H i.1)=H+kappaB rows B a := by
  haveI:Small.{0} (Set.Iio a):=small_Iio _
  haveI:Nonempty (Set.Iio a):=⟨⟨0,lim.bot_lt⟩⟩
  unfold indexedR
  rw [←(Ordinal.isNormal_add_right H).map_iSup Ordinal.bddAbove_of_small,
    iSup_lhB_eq_kappaB_limit hR hn lim al]

theorem indexed_tower_succ_identity {B H a:O}
    (room:indexedR rows B H a≤towerM H a):
    (towerM H a+indexedR rows B H a)*ω=towerM H (a+1):=by
  rw [mul_omega_add_of_le room]
  unfold towerM
  rw [mul_assoc,←Ordinal.opow_succ,Order.succ_eq_add_one]

theorem indexed_tower_wall_lt_next {B H a:O} (hp:0 < H)
    (room:indexedR rows B H a≤towerM H a):
    towerM H a+indexedR rows B H a < towerM H (a+1):=by
  rw [←indexed_tower_succ_identity room]
  have p:0 < towerM H a+indexedR rows B H a:=
    (mul_pos hp (Ordinal.opow_pos _ Ordinal.omega0_pos)).trans_le le_self_add
  simpa only [mul_one] using (Ordinal.isNormal_mul_right p).strictMono Ordinal.one_lt_omega0

theorem wallStage_indexed_general (hR:presents (· ≤ n) false rows) (hn:2≤n)
    {B H J:O} (hB:AddIndecomp B) (JB:J < thetaB rows B)
    (hp:0 < H) (hw:HardWall rows H) (absorb:root (rows 1) H+H=H)
    (hP:H∈PosMinSet rows n)
    (positive:∀ a≤J,lhB rows B a∈PosMinSet rows n)
    (room:∀ a,0 < a→a≤J→indexedR rows B H a≤towerM H a) :
    ∀ a,0 < a→a≤J→WallStage rows n (towerM H a) (indexedR rows B H a) := by
  have hn1:1≤n:=by omega
  have posR:∀ a≤J,indexedR rows B H a∈PosMinSet rows n:=
    fun a h=>posMinSet_add_of_mem hR hn1 hP (positive a h)
  intro a
  induction a using Ordinal.limitRecOn with
  | zero=>intro p _;exact False.elim (lt_irrefl 0 p)
  | add_one a ih =>
    intro ap aJ
    have aj:a≤J:=(lt_add_one a).le.trans aJ
    have at':a+1 < thetaB rows B:=aJ.trans_lt JB
    rcases eq_zero_or_pos a with rfl|apos
    · have prior:=root_absorb_omega_pow_tower hR hn1 hp hw absorb hP 0
      dsimp only at prior
      simp only [Nat.zero_add,Nat.cast_one] at prior
      rcases prior with ⟨l,m,e,f,p,w,t⟩
      have oneB:1 < thetaB rows B:=by simpa using at'
      simpa [towerM,indexedR,lhB_one_exact hR hn1 hB.1 oneB] using
        (show WallStage rows n (H*ω^(1:O)) (H+1) from ⟨l,m,e,f,p,w,t⟩)
    · have S:=ih apos aj
      have E:=wallStage_succ hR hn1 S (hp.trans_le le_self_add : 0 < indexedR rows B H a) (posR a aj)
      rwa [indexed_tower_succ_identity (room a apos aj),
        show indexedR rows B H a+1=indexedR rows B H (a+1) by
          rw [indexedR,indexedR,lhB_succ_exact hR hn hB at',add_assoc]] at E
  | limit a lim ih=>
    intro ap aJ
    have aB:a < thetaB rows B:=aJ.trans_lt JB
    have spec:=kappaB_spec hR hn1 aB
    have le:=kappaB_le_lhB hR hn1 (B:=B) (α:=a)
    have reach:rows 1 (H+kappaB rows B a) (indexedR rows B H a):=
      (shift_iff_N hR hn1 hw _ _ le 1 le_rfl hn1).2 spec.2.1
    exact wallStage_limit hR hn1 lim (towerM H) (indexedR rows B H)
      (fun i j hij _=>towerM_mono hp hij)
      (fun i j hij hj=>(Ordinal.isNormal_add_right H).strictMono (lhB_strictMono hij (hj.trans aB)))
      (towerM_limit hp lim) (indexedR_limit hR hn1 lim aB)
      (fun i ip il=>ih i il ip (il.le.trans aJ))
      (fun i ip il=>(indexed_tower_wall_lt_next hp (room i ip (il.le.trans aJ))).trans
        (towerM_mono hp (by simpa [Order.succ_eq_add_one] using lim.succ_lt il)))
      (hp.trans_le le_self_add) ((add_le_add_iff_left H).2 le) reach (posR a aJ)

#print axioms wallStage_indexed_general
end LogicUnity.CrossRepo.DotWalls3Transfinite
