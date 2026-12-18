import LogicUnity.CrossRepo.DotRelativeBoundedChains

namespace LogicUnity.CrossRepo.DotLinkSixRelativeMinimum
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel2)
open DotWilkenHeight RelativeKappaWallRecurrence RelativeRowTwoSkeleton
open RelativeOrderReductionChart DotRelativeOrderReduction
open DotRelativeLocalCompletion DotRelativeCellExpand DotRelativeProjectCover DotRelativeFirstProject RelativeOrderReductionExpand

/-- At the actual terminal chart of a first chain, deleting the ν vertex
yields the first shorter chain in the new base, not merely a chain
bounded by the chart. -/
theorem least_relative_tail_in_chart {ρ α ν t : O} {d : ℕ}
    (C : ChartHyp ρ α) (W : WallSupply ρ α)
    (B : BlockStart ρ (relKappa ρ α) t ν t)
    (first : IsLeast {z : O | RelativeChainTop ρ (d+1) z} t)
    {f : Fin ((d+1)+2)→O} (S : StrictMono f)
    (E : ∀ i j, i≤j → rel2 ρ (f i) (f j))
    (front : f nativeChainFirst=ν) (last : f nativeChainLast=t)
    (D : ∀ i, relKappa ρ α∣f i) :
    IsLeast {z : O | RelativeChainTop α d z} (rlow ρ α ν t) := by
  let F := rchart ρ α ν
  let lo := rlow ρ α ν
  have sm : StrictMono F := rchart_strictMono C.hk C.ap
  have f0 : F 0=ν := rchart_zero' C.ap
  let g (i : Fin (d+2)) := lo (f i.succ)
  have loB (i : Fin (d+2)) : ν<f i.succ := front ▸ S (by exact Nat.succ_pos _)
  have actual (i : Fin (d+2)) : F (g i)=f i.succ :=
    (grid_lower_exact C B.dvd (loB i).le (D i.succ)).2
  have pos (i : Fin (d+2)) : 0<g i :=
    sm.lt_iff_lt.1 (f0.trans_lt ((loB i).trans_eq (actual i).symm))
  have gS : StrictMono g := fun i j ij=>sm.lt_iff_lt.1
    ((actual i).trans_lt ((S (Fin.succ_lt_succ_iff.2 ij)).trans_eq (actual j).symm))
  have gE (i j : Fin (d+2)) (h : i≤j) : rel2 α (g i) (g j) := by
    have upper : F (g j)≤t := (actual j).trans_le
      ((S.monotone (nativeChain_le_last _)).trans_eq last)
    have r := (chart_order_reduction C W B (pos i) upper).2
    change (rel2 α (g i) (g j) ↔ rel2 ρ (F (g i)) (F (g j))) at r
    rw [actual,actual] at r
    exact r.2 (E _ _ (Fin.succ_le_succ_iff.2 h))
  have lastg : g nativeChainLast=lo t := congrArg lo (show f (nativeChainLast (n:=d)).succ=t from last)
  refine ⟨⟨g,gS,gE,lastg⟩,?_⟩
  intro u U
  by_contra! small
  obtain ⟨h,hS,hE,hlast⟩ := U
  have Fu : F u<t := (sm small).trans_eq (grid_lower_exact C B.dvd B.le (last ▸ D nativeChainLast)).2
  have hbd (j) : F (h j)≤F u := sm.monotone ((hS.monotone (nativeChain_le_last j)).trans_eq hlast)
  have hp (j) := (relative_chain_positive_grid C.ap hS hE j).1
  have hd (j) := (relative_chain_positive_grid C.ap hS hE j).2
  let k : Fin ((d+1)+2)→O := Fin.cases ν (F ∘ h)
  have ks : StrictMono k := by
    intro i j ij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (lt_irrefl _ ij).elim
      | succ j => exact f0.symm.trans_lt (sm (hp j))
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) ij).elim
      | succ j => exact sm (hS (Fin.succ_lt_succ_iff.1 ij))
  have kr (i j) (ij : i≤j) : rel2 ρ (k i) (k j) := by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact rel2_refl ρ ν
      | succ j =>
        exact B.second _ (rchart_base_le _) ((hbd j).trans Fu.le) (rchart_grid_dvd C B.dvd (hd j))
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (Nat.not_succ_le_zero _ ij).elim
      | succ j =>
        exact (chart_order_reduction C W B (hp i) ((hbd j).trans Fu.le)).2.1
          (hE i j (Fin.succ_le_succ_iff.1 ij))
  have U' : RelativeChainTop ρ (d+1) (F u) :=
    ⟨k,ks,kr,congrArg F hlast⟩
  exact Fu.not_ge (first.2 U')

#print axioms least_relative_tail_in_chart
end LogicUnity.CrossRepo.DotLinkSixRelativeMinimum
