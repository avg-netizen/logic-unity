import LogicUnity.TrackA.SigmaGadget
import LogicUnity.Lanes.OpusA4.General

/-!
# LogicUnity.TrackA.GadgetAllLevels

The gadget family at every level (A-R45): `k` markers, each with `d + 1` bare pending
copies, then `x` bare ordinary markers, then a leaf limit row, have Qi's rank
`veblenWith ((Sd d)^[k] (scale 0)) (1 + x) 0` — the `(1+x)`-th Veblen level over the base
obtained by applying the level-`d` transformer `Sd d` (A-R42, `Lanes/OpusA4/General.lean`)
`k` times to `ω^·`. `d = 0` is `bridge_gadget_succ` (pending markers), `d = 1` is
`raw_gadget2` (two-copy markers).
-/

namespace LogicUnity.TrackA

open Ordinal Order LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
  LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.OpusA4

/-- The calibrated pair after `k` markers of level `d`. -/
theorem cal_level (d : ℕ) : ∀ k : ℕ,
    Calibrates ((Sd d)^[k] (scale 0)) ((B (d + 1))^[k] (action 0))
  | 0 => calibrates 0
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (good_all d).cal (cal_level d k)

/-- `k` markers with `d + 1` bare pending copies, `x` bare markers, closed by a leaf. -/
def gadgetLevelRows (d k x : ℕ) : Pat :=
  (atUnit .nil .nil (.node (markerSeq 0 x (markerSeq (d + 1) k .nil)) .nil)).rows

theorem raw_gadget_level (d k x : ℕ) :
    HasRankRaw (gadgetLevelRows d k x) (veblenWith ((Sd d)^[k] (scale 0)) (1 + x) 0) := by
  have c := cal_level d k
  have hr := (atUnit .nil .nil (.node (markerSeq 0 x (markerSeq (d + 1) k .nil)) .nil)).rank
  rw [atUnit_val] at hr
  change HasRankRaw (gadgetLevelRows d k x)
    ((0 : Ordinal.{0}) + ω ^ ω ^ (Hier ((markerSeq 0 x (markerSeq (d + 1) k .nil)).eval.op)
      (ω ^ (0 : Ordinal.{0})) 0)) at hr
  rw [zero_add, markerSeq_op, markerSeq_op, opow_zero, B_zero_iter] at hr
  change HasRankRaw (gadgetLevelRows d k x)
    (ω ^ ω ^ (Hier (MH ((B (d + 1))^[k] (action 0)) x) 1 0)) at hr
  have hv : Hier (MH ((B (d + 1))^[k] (action 0)) x) 1 0 =
      veblenWith ((Sd d)^[k] (scale 0)) (1 + x) 0 := by
    have hl : ¬ IsSuccLimit (x : Ordinal.{0}) := not_isSuccLimit_natCast x
    exact least_point c.normal c.positive (one_add_ne_zero _)
      ((Relative.relative_main c.normal c.expansive c.epsilon c.nextFixed _).1 hl 0)
  rw [hv] at hr
  have hpos : (0 : Ordinal.{0}) < 1 + x := pos_iff_ne_zero.2 (one_add_ne_zero _)
  have eps : ω ^ veblenWith ((Sd d)^[k] (scale 0)) (1 + x) 0 =
      veblenWith ((Sd d)^[k] (scale 0)) (1 + x) 0 := by
    apply c.epsilon
    have H := veblenWith_veblenWith_of_lt c.normal hpos (0 : Ordinal.{0})
    rwa [veblenWith_zero] at H
  rwa [eps, eps] at hr

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.cal_level
#print axioms LogicUnity.TrackA.raw_gadget_level
