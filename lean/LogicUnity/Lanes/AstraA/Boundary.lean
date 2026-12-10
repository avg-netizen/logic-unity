import LogicUnity.Lanes.AstraA.Sibling

namespace LogicUnity.Lanes.AstraA
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5

private theorem fixes_lower {z : O} (hz : 0 < z) {n : ℕ} (h : scale (n+1) z = z) :
    scale n z = z := by
  have hh := veblenWith_veblenWith_of_lt (calibrates n).normal hz (0 : O)
  change veblenWith (scale n) 0 (scale (n+1) z) = scale (n+1) z at hh
  rwa [veblenWith_zero,h] at hh

private theorem fixed_rung {n k : ℕ} (h : n ≤ k) :
    scale n (scale (k+1) ω) = scale (k+1) ω := by
  have hk : scale k (scale (k+1) ω) = scale (k+1) ω := by
    have he := veblenWith_veblenWith_of_lt (calibrates k).normal omega0_pos (0 : O)
    rwa [veblenWith_zero] at he
  have pos : 0 < scale (k+1) ω := veblenWith_pos (calibrates k).normal (calibrates k).positive
  induction h using Nat.decreasingInduction with
  | self => exact hk
  | of_succ _ _ ih => exact fixes_lower pos ih

/-- An intrinsic characterization independent of pattern recursion. -/
theorem sibling_least : IsLeast {z : O | ∀ n, scale n z = z} siblingOrdinal := by
  constructor
  · intro n
    rw [sibling_formula, (calibrates n).normal.map_iSup Ordinal.bddAbove_of_small]
    apply le_antisymm _ ((calibrates n).normal.strictMono.le_apply |>.trans_eq
      ((calibrates n).normal.map_iSup Ordinal.bddAbove_of_small))
    apply Ordinal.iSup_le
    intro k
    let j := max n k
    have le : scale (k+1) ω ≤ scale (j+1) ω := by
      change diagonal (scale k) ω ≤ diagonal (scale j) ω
      rw [← push_zero (calibrates k), ← push_zero (calibrates j)]
      exact (action_strict 0).monotone (Nat.succ_le_succ (le_max_right ..))
    exact ((calibrates n).normal.monotone le).trans ((fixed_rung (le_max_left n k)).le.trans
      (Ordinal.le_iSup (fun i : ℕ => scale (i+1) ω) j))
  · intro z hz
    have e : ω ^ z = z := hz 0
    have pos : 0 < z := (opow_pos z omega0_pos).trans_eq e
    have le : ω ≤ z := by
      have H := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 pos)
      rwa [opow_one,e] at H
    rw [sibling_formula]
    exact Ordinal.iSup_le fun i => ((calibrates (i+1)).normal.monotone le).trans_eq (hz _)

def twoCopies : Pat := (beforeMarker ++ enc5 (markers 1) 5 3 4 6) ++ [([3,4,5,6,8,9],3)]

def copyWithChild : Pat := (beforeMarker ++ enc5 (markers 1) 5 3 4 6) ++ [nodeRow 7 8]

theorem raw_rank_twoCopies : HasRankRaw twoCopies siblingOrdinal :=
  .trans (by decide) (by decide : M twoCopies = some sibling) raw_rank_sibling

theorem child_lower {α : O} (h : HasRankRaw copyWithChild α) : siblingOrdinal ≤ α := by
  have c : Raw.case copyWithChild = .limit := by decide
  cases h with
  | zero b | del b _ | succ b _ | trans b _ _ => rw [c] at b; cases b
  | lim f q _ he hr =>
    have eq : some (q 0) = some twoCopies :=
      (he 0).symm.trans (by decide : E copyWithChild 1 = some twoCopies)
    have rank := hr 0
    rw [Option.some.inj eq] at rank
    rw [← hasRankRaw_unique rank raw_rank_twoCopies]
    exact Ordinal.le_iSup f 0

end LogicUnity.Lanes.AstraA

#print axioms LogicUnity.Lanes.AstraA.sibling_least
#print axioms LogicUnity.Lanes.AstraA.raw_rank_twoCopies
#print axioms LogicUnity.Lanes.AstraA.child_lower
