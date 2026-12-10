import LogicUnity.TrackA.SigmaRows
import LogicUnity.TrackA.BridgeGadget

/-!
# LogicUnity.TrackA.SigmaGadget

The gadget family one level up (A-R45): `k` two-copy markers, then `x` bare ordinary
markers, then a leaf limit row, have Qi's rank `veblenWith (fam k) (1 + x) 0` — the
`(1+x)`-th Veblen level over the base `fam k` at `0`, exactly as `bridge_gadget_succ` gives
`veblenWith (scale n) (1 + x) 0` one level down. `x = 0` recovers `σ_(k−1)`.
-/

namespace LogicUnity.TrackA

open Ordinal Order LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
  LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.OpusA4

/-- `k` two-copy markers, `x` bare markers, closed by a leaf limit row. -/
def gadget2Rows (k x : ℕ) : Pat :=
  (atUnit .nil .nil (.node (markerSeq 0 x (markerSeq 2 k .nil)) .nil)).rows

theorem B_zero_iter (g : Op) : ∀ x : ℕ, (B 0)^[x] g = MH g x
  | 0 => by simp [MH_zero]
  | x + 1 => by
    rw [Function.iterate_succ_apply', B_zero_iter g x, Nat.cast_succ, MH_add_one]
    rfl

theorem raw_gadget2 (k x : ℕ) :
    HasRankRaw (gadget2Rows k x) (veblenWith (fam k) (1 + x) 0) := by
  have c := cal k
  have hr := (atUnit .nil .nil (.node (markerSeq 0 x (markerSeq 2 k .nil)) .nil)).rank
  rw [atUnit_val] at hr
  change HasRankRaw (gadget2Rows k x)
    ((0 : Ordinal.{0}) + ω ^ ω ^ (Hier ((markerSeq 0 x (markerSeq 2 k .nil)).eval.op)
      (ω ^ (0 : Ordinal.{0})) 0)) at hr
  rw [zero_add, markerSeq_op, markerSeq_op, opow_zero, B_zero_iter] at hr
  change HasRankRaw (gadget2Rows k x)
    (ω ^ ω ^ (Hier (MH (LogicUnity.Lanes.OpusA4.h k) x) 1 0)) at hr
  have hv : Hier (MH (LogicUnity.Lanes.OpusA4.h k) x) 1 0 = veblenWith (fam k) (1 + x) 0 := by
    have hl : ¬ IsSuccLimit (x : Ordinal.{0}) := not_isSuccLimit_natCast x
    exact least_point c.normal c.positive (one_add_ne_zero _)
      ((Relative.relative_main c.normal c.expansive c.epsilon c.nextFixed _).1 hl 0)
  rw [hv] at hr
  have hpos : (0 : Ordinal.{0}) < 1 + x := pos_iff_ne_zero.2 (one_add_ne_zero _)
  have eps : ω ^ veblenWith (fam k) (1 + x) 0 = veblenWith (fam k) (1 + x) 0 := by
    apply c.epsilon
    have H := veblenWith_veblenWith_of_lt c.normal hpos (0 : Ordinal.{0})
    rwa [veblenWith_zero] at H
  rwa [eps, eps] at hr

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.raw_gadget2
