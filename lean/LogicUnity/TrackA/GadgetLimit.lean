import LogicUnity.TrackA.GadgetAllLevels

/-!
# LogicUnity.TrackA.GadgetLimit

The nested-gadget rows climb exactly to the next pending-copy pattern (A-R45): with
`x = 0` the rows of `k` markers with `d + 1` pending copies and a closing leaf have rank
`veblenWith ((Sd d)^[k] (ω^·)) 1 0`, the least fixed point of `(Sd d)^[k] (ω^·)`; their
supremum over `k` is `P_(d+2) = B (d+2) g₀ 0`, the rank of the pattern with `d + 2` bare
pending copies (`flat_rank_iff`).
-/

namespace LogicUnity.TrackA

open Ordinal Order LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
  LogicUnity.Lanes.OpusA4

theorem gadget_level_sup (d : ℕ) :
    ⨆ k : ℕ, veblenWith ((Sd d)^[k] (scale 0)) 1 0 = B (d + 2) (action 0) 0 := by
  set f : ℕ → Ordinal.{0} → Ordinal.{0} := fun k => (Sd d)^[k] (scale 0) with hfdef
  have hn : ∀ k, IsNormal (f k) := fun k => (cal_level d k).normal
  have hsucc : ∀ k, f (k + 1) = Sd d (f k) := fun k => Function.iterate_succ_apply' _ _ _
  have down : ∀ k z, f (k + 1) z = z → f k z = z := fun k z hz =>
    (good_all d).down (cal_level d k) z (by rw [← hsucc]; exact hz)
  have fixd : ∀ j k, j ≤ k → ∀ z, f k z = z → f j z = z := by
    intro j k hjk
    induction k with
    | zero => intro z hz; rw [Nat.le_zero.1 hjk]; exact hz
    | succ k ih =>
      intro z hz
      rcases Nat.lt_or_eq_of_le hjk with h | h
      · exact ih (Nat.lt_succ_iff.1 h) z (down k z hz)
      · rw [h]; exact hz
  let v : ℕ → Ordinal.{0} := fun k => nfp (f k) 0
  have hv : ∀ k, veblenWith (f k) 1 0 = v k := fun k => by
    rw [veblenWith_one (hn k), deriv_zero_right]
  have vfix : ∀ k, f k (v k) = v k := fun k => nfp_fp (hn k) 0
  have vle : ∀ k z, f k z = z → v k ≤ z := fun k z hz =>
    nfp_le_fp (hn k).monotone (zero_le : (0 : Ordinal.{0}) ≤ z) hz.le
  have vmono : Monotone v := monotone_nat_of_le_succ fun k =>
    vle k _ (down k _ (vfix (k + 1)))
  have P := P_least_common d
  change IsLeast {z : Ordinal.{0} | ∀ n : ℕ, f n z = z} (B (d + 2) (action 0) 0) at P
  have e : ⨆ k : ℕ, veblenWith ((Sd d)^[k] (scale 0)) 1 0 = ⨆ k, v k := by
    congr 1; funext k; exact hv k
  rw [e]
  apply le_antisymm
  · exact Ordinal.iSup_le fun k => vle k _ (P.1 k)
  · apply P.2
    intro n
    apply le_antisymm _ (hn n).strictMono.le_apply
    rw [(hn n).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro k
    rcases le_total n k with h | h
    · rw [fixd n k h _ (vfix k)]; exact Ordinal.le_iSup v k
    · exact ((hn n).monotone (vmono h)).trans ((vfix n).le.trans (Ordinal.le_iSup v n))

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.gadget_level_sup
