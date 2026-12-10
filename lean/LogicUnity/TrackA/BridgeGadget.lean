import LogicUnity.TrackA.BridgeArc
import LogicUnity.Lanes.AstraA.Pending

/-!
# LogicUnity.TrackA.BridgeGadget

The application-side half of the translation of the two-arc family above the `Γ₀` gadget
(notes A-R36 §5).

Reflection side: nodes `0 < a < b < c = b + a`, arcs `b ≤₁ c` and `a ≤₁ top`,
`top = b·m + a·j`.  The translation: a unit at an empty node whose limit forest consists of
`m` bare pending markers (a transfer row whose only child is the pending copy), then one
ordinary marker per further summand, then a limit row.

With `scale n` = the lane's `fₙ` (`f₀ = ω^·`, `f_{n+1}(a) = veblenWith fₙ a 0`):

* `bridge_gadget_succ` — `n` pending markers, ordinary markers of exponents `es` with
  `shapeOrd es` not a limit, and a limit row: rank `veblenWith (scale n) (1 + shapeOrd es) 0`.
* `bridge_gadget_limit` — the same without the limit row when `shapeOrd es` is a limit:
  rank `veblenWith (scale n) (shapeOrd es) 0`.
* `bridge_gadget_zero` — `n` pending markers and a limit row: the least fixed point of
  `scale n` above 0, `veblenWith (scale n) 1 0`; for `n = 1` this is `Γ₀`.
-/

namespace LogicUnity.TrackA.Raw

open Ordinal Order U5 LogicUnity.Lanes.AstraA

/-- `n` leaf children, as a term of `U5`. -/
def leavesK5 : ℕ → U5
  | 0 => .nil
  | n + 1 => .child (leavesK5 n) .nil

theorem t5_leavesK5 : ∀ n : ℕ, t5 (leavesK5 n) = (n : Ordinal.{0})
  | 0 => by simp [leavesK5, t5, val5]
  | n + 1 => by
    show t5 (leavesK5 n) + ω ^ (0 : Ordinal.{0}) = _
    rw [t5_leavesK5 n, opow_zero, Nat.cast_succ]

theorem kids5_leavesK5 : ∀ n : ℕ, Kids5 (leavesK5 n)
  | 0 => .nil
  | n + 1 => .child (kids5_leavesK5 n) .nil

/-- Ordinary markers with the exponents `es`, in order, after the limit forest `l`. -/
def markersOf5 : List ℕ → U5 → U5
  | [], l => l
  | e :: es, l => markersOf5 es (.tr l (leavesK5 e))

theorem op_markersOf5 : ∀ (es : List ℕ) (l : U5),
    op5 (markersOf5 es l) = MH (op5 l) (shapeOrd es)
  | [], l => by rw [markersOf5, shapeOrd, MH_zero]
  | e :: es, l => by
    rw [markersOf5, op_markersOf5 es, shapeOrd, ← MH_add (lt_op5 l)]
    show MH (MH (op5 l) (ω ^ t5 (leavesK5 e))) _ = _
    rw [t5_leavesK5]

theorem wfF5_markersOf5 : ∀ (es : List ℕ) {l : U5}, WfF5 l → WfF5 (markersOf5 es l)
  | [], _, h => h
  | e :: es, _, h => wfF5_markersOf5 es (.tr h (kids5_leavesK5 e))

/-- `n` pending markers, then the ordinary markers of `es`. -/
def gadgetTerm (n : ℕ) (es : List ℕ) : U5 := .unit .nil (markersOf5 es (LogicUnity.Lanes.AstraA.markers n))

/-- The same followed by a leaf limit row. -/
def gadgetTermSucc (n : ℕ) (es : List ℕ) : U5 :=
  .unit .nil (.child (markersOf5 es (LogicUnity.Lanes.AstraA.markers n)) .nil)

theorem top_place5 {x : U5} (h : Wf5 x) : Top5 (place5 x) :=
  .child .nil (.child .nil h)

/-- The least point above 0 fixed by the levels below `o ≠ 0` is `veblenWith f o 0`. -/
theorem least_point {f : Ordinal.{0} → Ordinal.{0}} (hf : IsNormal f) (hpos : 0 < f 0)
    {o : Ordinal.{0}} (ho : o ≠ 0) {x : Ordinal.{0}}
    (h : IsLeast (Relative.Points f o 0) x) : x = veblenWith f o 0 := by
  refine h.unique ⟨⟨veblenWith_pos hf hpos, fun j hj => veblenWith_veblenWith_of_lt hf hj 0⟩, ?_⟩
  rintro σ ⟨_, hσ⟩
  obtain ⟨a, rfl⟩ := (mem_range_veblenWith hf ho).2 hσ
  exact (veblenWith_le_veblenWith_iff_right hf).2 zero_le

theorem eps_level (n : ℕ) {o : Ordinal.{0}} (ho : 0 < o) :
    ω ^ veblenWith (scale n) o 0 = veblenWith (scale n) o 0 := by
  apply (calibrates n).epsilon
  have H := veblenWith_veblenWith_of_lt (calibrates n).normal ho (0 : Ordinal.{0})
  rwa [veblenWith_zero] at H

theorem one_add_ne_zero (x : Ordinal.{0}) : (1 : Ordinal.{0}) + x ≠ 0 := by
  intro h
  have : (1 : Ordinal.{0}) ≤ 1 + x := le_self_add
  rw [h] at this
  exact absurd this (by norm_num)

/-- **`n` pending markers, ordinary markers of a non-limit shape, a limit row.** -/
theorem bridge_gadget_succ (n : ℕ) (es : List ℕ) (h : ¬ IsSuccLimit (shapeOrd es)) :
    HasRankRaw (pat5 (place5 (gadgetTermSucc n es)))
      (veblenWith (scale n) (1 + shapeOrd es) 0) := by
  have c := calibrates n
  have hv : t5 (gadgetTermSucc n es) = veblenWith (scale n) (1 + shapeOrd es) 0 := by
    show Hier (op5 (markersOf5 es (LogicUnity.Lanes.AstraA.markers n))) (ω ^ (0 : Ordinal.{0})) 0 = _
    rw [op_markersOf5, op_markers, opow_zero]
    exact least_point c.normal c.positive (one_add_ne_zero _)
      ((Relative.relative_main c.normal c.expansive c.epsilon c.nextFixed _).1 h 0)
  have hpos : (0 : Ordinal.{0}) < 1 + shapeOrd es := pos_iff_ne_zero.2 (one_add_ne_zero _)
  rw [raw_rank5 (top_place5 (x := gadgetTermSucc n es)
      (.unit .nil (.root (wfF5_markersOf5 es (wf_markers n)) .nil))),
    t5_place5, hv, eps_level n hpos, eps_level n hpos]

/-- **`n` pending markers, ordinary markers of a limit shape.** -/
theorem bridge_gadget_limit (n : ℕ) (es : List ℕ) (h : IsSuccLimit (shapeOrd es)) :
    HasRankRaw (pat5 (place5 (gadgetTerm n es))) (veblenWith (scale n) (shapeOrd es) 0) := by
  have c := calibrates n
  have e1 : 1 + shapeOrd es = shapeOrd es := one_add_of_omega0_le (omega0_le_of_isSuccLimit h)
  have hv : t5 (gadgetTerm n es) = veblenWith (scale n) (shapeOrd es) 0 := by
    show op5 (markersOf5 es (LogicUnity.Lanes.AstraA.markers n)) (t5 nil) = _
    rw [op_markersOf5, op_markers]
    have H := (Relative.relative_main c.normal c.expansive c.epsilon c.nextFixed _).2 h 0
    rw [e1] at H
    exact least_point c.normal c.positive h.ne_bot H
  have hpos : (0 : Ordinal.{0}) < shapeOrd es := pos_iff_ne_zero.2 h.ne_bot
  rw [raw_rank5 (top_place5 (x := gadgetTerm n es)
      (.unit .nil (wfF5_markersOf5 es (wf_markers n)))),
    t5_place5, hv, eps_level n hpos, eps_level n hpos]

/-- `n` pending markers and a limit row: the least fixed point of `scale n`. -/
theorem bridge_gadget_zero (n : ℕ) :
    HasRankRaw (pat5 (place5 (gadgetTermSucc n []))) (veblenWith (scale n) 1 0) := by
  have := bridge_gadget_succ n [] (fun h => h.ne_bot rfl)
  rwa [shapeOrd, add_zero] at this

/-- One pending marker and a limit row: `Γ₀`. -/
theorem bridge_gadget_gamma0 :
    HasRankRaw (pat5 (place5 (gadgetTermSucc 1 []))) (Γ₀ : Ordinal.{0}) := by
  have h := bridge_gadget_zero 1
  have e : veblenWith (scale 1) 1 = gamma := by
    rw [veblenWith_one (calibrates 1).normal]
    rfl
  rwa [e] at h

end LogicUnity.TrackA.Raw

#print axioms LogicUnity.TrackA.Raw.bridge_gadget_succ
#print axioms LogicUnity.TrackA.Raw.bridge_gadget_limit
#print axioms LogicUnity.TrackA.Raw.bridge_gadget_zero
#print axioms LogicUnity.TrackA.Raw.bridge_gadget_gamma0
