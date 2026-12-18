import LogicUnity.CrossRepo.DotRelativeOrderReduction

namespace LogicUnity.CrossRepo.DotRelativeBoundedChains
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2)
open RnCarlson2016Part1Sec2 DotWilkenHeight RelativeKappaWallRecurrence RelativeBelowEpsilon
open RelativeRowTwoSkeleton RelativeOrderReductionChart RelativeOrderReductionExpand
open DotRelativeLocalCompletion DotRelativeCellExpand DotRelativeFirstProject DotRelativeProjectCover
open DotRelativeOrderReduction

/-- n proper second-row edges with the final point at most the cap. -/
def ChainBound (ρ cap : O) : ℕ→O→Prop
  | 0,x=>x≤cap
  | n+1,x=>∃ y,x<y ∧ rel2 ρ x y ∧ ChainBound ρ cap n y

theorem chainBound_le {ρ cap x : O} {n : ℕ} (P : ChainBound ρ cap n x) : x≤cap := by
  induction n generalizing x with
  | zero => exact P
  | succ n ih =>
    obtain ⟨y,xy,_,P⟩ := P
    exact xy.le.trans (ih P)

/-- Every finite strict second-row chain on the grid transfers in
both directions, at the actual cap and with no ordinal estimate. -/
theorem bounded_chain_chart_iff {ρ α ν L M : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (S : BlockStart ρ (relKappa ρ α) L ν M) :
    ∀ n x,0<x → α∣x →
      (ChainBound α (rlow ρ α ν M) n x ↔ ChainBound ρ M n (rchart ρ α ν x)) := by
  let l := rchart ρ α ν
  let low := rlow ρ α ν
  have m : StrictMono l := rchart_strictMono C.hk C.ap
  have adj (x : O) : l x≤M ↔ x≤low M := rchart_le_iff (ρ:=ρ) (α:=α) (ν:=ν) C.p C.hk C.ap S.le
  intro n
  induction n with
  | zero =>
    intro x x0 xd
    exact (adj x).symm
  | succ n ih =>
    intro x x0 xd
    constructor
    · intro B
      obtain ⟨y,xy,r,tail⟩ := B
      have yd := strict_rel2_target_dvd C.ap xy r
      have yM := (adj y).2 (chainBound_le tail)
      exact ⟨l y,m xy,(chart_order_reduction C W S x0 yM).2.1 r,
        (ih y (x0.trans xy) yd).1 tail⟩
    · intro B
      obtain ⟨z,xz,r,tail⟩ := B
      have zM := chainBound_le tail
      have dz := dvd2_of_noAcross (kappa_pos C.hk C.ap) C.T (rchart_grid_dvd C S.dvd xd) r
      have vz := (rchart_base_le x).trans xz.le
      have ⟨zD,E⟩ := grid_lower_exact C S.dvd vz dz
      have yz : x<low z := m.lt_iff_lt.1 (xz.trans_eq E.symm)
      have dd : α∣low z := by change α∣rlow ρ α ν z; rw [zD]; exact dvd_mul_right _ _
      have yM : l (low z)≤M := E.trans_le zM
      exact ⟨low z,yz,(chart_order_reduction C W S x0 yM).2.2 (E.symm ▸ r),
        (ih _ (x0.trans yz) dd).2 (E.symm ▸ tail)⟩

/-- Prefixing with the actual ν-point is exactly one additional edge.
This is the relative analogue of the native terminal-chain recursion
at a single block, for all finite lengths. -/
theorem chart_prefix_one_edge_iff {ρ α ν L M : O} (C : ChartHyp ρ α)
    (W : WallSupply ρ α) (S : BlockStart ρ (relKappa ρ α) L ν M) (n : ℕ) :
    ChainBound ρ M (n+1) ν ↔
      ∃ x,0<x ∧ α∣x ∧ ChainBound α (rlow ρ α ν M) n x := by
  let l := rchart ρ α ν
  let low := rlow ρ α ν
  have m : StrictMono l := rchart_strictMono C.hk C.ap
  have l0 : l 0=ν := rchart_zero' C.ap
  constructor
  · intro P
    obtain ⟨z,vz,r,tail⟩ := P
    have zD := dvd2_of_noAcross (kappa_pos C.hk C.ap) C.T S.dvd r
    obtain ⟨E,eq⟩ := grid_lower_exact C S.dvd vz.le zD
    have x0 : 0<low z := m.lt_iff_lt.1 (l0.trans_lt (vz.trans_eq eq.symm))
    have xD : α∣low z := by change α∣rlow ρ α ν z; rw [E]; exact dvd_mul_right _ _
    exact ⟨low z,x0,xD,(bounded_chain_chart_iff C W S n _ x0 xD).2 (eq.symm ▸ tail)⟩
  · rintro ⟨x,x0,d,P⟩
    have tail := (bounded_chain_chart_iff C W S n x x0 d).1 P
    have νx := l0.symm.trans_lt (m x0)
    exact ⟨l x,νx,S.second _ νx.le (chainBound_le tail) (rchart_grid_dvd C S.dvd d),tail⟩

#print axioms bounded_chain_chart_iff
#print axioms chart_prefix_one_edge_iff
end LogicUnity.CrossRepo.DotRelativeBoundedChains
