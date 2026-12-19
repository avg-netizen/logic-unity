import LogicUnity.CrossRepo.DotWilkenBridgePowerTerminal
import LogicUnity.CrossRepo.DotWilkenBridgeNativePairFold

namespace LogicUnity.CrossRepo.DotWilkenBridgeTerminalIncoming
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RnKappaIndex (laws)
open DotWilkenBridgeBlockFold DotWilkenBridgeNativeCellFold DotWilkenBridgeNativePairFold
open DotWilkenBridgePowerStarts DotWilkenBridgePowerTerminal

theorem powerTail_zero_address {R : Rows} (hR : presents (·≤2) false R)
    {α η : O} (aA : α<A) (ep : (ω:O)^α=α) (p : 0<η)
    (M : muVal R α=(ω:O)^η) (small : (ω:O)^η<α) :
    powerTail R α η 0= address R α ((ω:O)^η) η 0 := by
  unfold powerTail address
  rw [nuVal_power_exact_of_small hR aA ep (M.symm ▸ small) p M.ge,mul_add]

theorem power_terminal_start_mem_bar {R : Rows} (hR : presents (·≤2) false R)
    {α η : O} (aA : α<A) (ep : (ω:O)^α=α) (p : 0<η)
    (M : muVal R α=(ω:O)^η) (small : (ω:O)^η<α) :
    address R α ((ω:O)^η) η 0∈blockJBar R α ((ω:O)^η) := by
  rw [blockJBar,M,if_neg (lt_irrefl _)]
  refine ⟨le_self_add.trans le_self_add,?_⟩
  rw [←powerTail_zero_address hR aA ep p M small]
  exact (terminal_wall_power_bounds hR aA ep p M.symm (M.symm ▸ small)).1

/-- Only ν-block starts below the last grid cell can reach its
left endpoint in the native first row. -/
theorem incoming_to_power_terminal_start {R : Rows} (hR : presents (·≤2) false R)
    {α η x : O} (aA : α<A) (ep : (ω:O)^α=α) (p : 0<η)
    (M : muVal R α=(ω:O)^η) (small : (ω:O)^η<α)
    (lt : x<address R α ((ω:O)^η) η 0)
    (reach : R 1 x (address R α ((ω:O)^η) η 0)) :
    ∃ ξ≤muVal R α, x=nuVal R α ξ := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let m : O := (ω:O)^η
  let k := kappaVal R α
  let b := address R α m η 0
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have Mb := power_terminal_start_mem_bar hR aA ep p M small
  have bcomp := (mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨m,M.ge,Mb⟩
  have Kx : k≤x := by
    by_contra! bad
    exact (kappaVal_spec hR aA).1 x bad ((laws hR).between reach bad.le bcomp.1)
  obtain ⟨ξ,ξm,bar⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1
    (show x∈RnCarlsonRecurrence.CompI R α from ⟨Kx,lt.le.trans bcomp.2⟩)
  let v := nuVal R α ξ
  let q := slot v k x
  let r := rem v k x
  have E : address R α ξ q r=x := slot_split (in_bar_lower bar)
  have rk : r<k := rem_lt kp
  have xbar : address R α ξ q r∈blockJBar R α ξ := E.symm ▸ bar
  have Y : address R α ξ q r≤powerTail R α η 0 :=
    E.symm ▸ lt.le.trans_eq (powerTail_zero_address hR aA ep p M small).symm
  have qa := (power_tail_rebase_address hR aA aA ep ep p M M small small (M ▸ ξm)
    rk kp xbar Y (terminal_wall_power_bounds hR aA ep p M.symm (M.symm ▸ small)).1).1
  refine ⟨ξ,ξm,?_⟩
  by_contra! nz
  have positive : 0<q ∨ 0<r := by
    by_contra! h
    apply nz
    rw [←E,nonpos_iff_eq_zero.1 h.1,nonpos_iff_eq_zero.1 h.2]
    simp [address]
  have test := non_initial_row1_same_address_cell hR aA ep ξm M.ge qa rk kp positive
    xbar Mb (E.symm ▸ reach)
  have addrLe : b≤address R α ξ q r := by
    rw [test.1,test.2]
    exact (add_le_add_iff_left _).2 zero_le
  exact lt.not_ge (E ▸ addrLe)

theorem incoming_row2_to_power_terminal_start {R : Rows} (hR : presents (·≤2) false R)
    {α η x : O} (aA : α<A) (ep : (ω:O)^α=α) (p : 0<η)
    (M : muVal R α=(ω:O)^η) (small : (ω:O)^η<α)
    (lt : x<address R α ((ω:O)^η) η 0)
    (reach : R 2 x (address R α ((ω:O)^η) η 0)) :
    x=nuVal R α ((ω:O)^η) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  obtain ⟨ξ,ξμ,X⟩ := incoming_to_power_terminal_start hR aA ep p M small lt
    (RnSerialCalibration.rows2_rows1 hR reach)
  rw [X] at reach
  have Mb := power_terminal_start_mem_bar hR aA ep p M small
  have H := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai ξμ).1 reach
  have le : ξ≤(ω:O)^η := M ▸ ξμ
  rcases le.lt_or_eq with sm|eq
  · exact False.elim ((bars_strict hR aA ep M.ge sm H.1 Mb).false)
  · exact X.trans (congrArg (nuVal R α) eq)

#print axioms incoming_to_power_terminal_start
#print axioms incoming_row2_to_power_terminal_start
end LogicUnity.CrossRepo.DotWilkenBridgeTerminalIncoming
