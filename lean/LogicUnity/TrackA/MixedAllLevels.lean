import LogicUnity.TrackA.GadgetLimit
import LogicUnity.Lanes.AstraA5.MixedRows

/-!
# LogicUnity.TrackA.MixedAllLevels

Mixed tops at every nesting level (A-R45): markers carrying `d + 1` bare pending copies
followed by `e` ordinary leaves — one marker per exponent `e` of a list `es` — have Qi's
rank `Lv (Sd d) (ω^·) τ 0` when `τ = shapeOrd es` is a limit: the first point of the `τ`-th
level of the level-`d` hierarchy.  `d = 0` is the A-R40 translation (`raw_mixed_limit`,
base hierarchy `level`).
-/

namespace LogicUnity.TrackA

open Ordinal Order LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
  LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.OpusA4

/-- `d + 1` bare pending copies followed by `e` ordinary leaves. -/
def pendingBodyD (d e : ℕ) : Body := Term.rep (fun b => .node b .nil) e (bare (d + 1))

theorem pendingD_data (d e : ℕ) :
    (pendingBodyD d e).eval.val = e ∧ (pendingBodyD d e).eval.stem = B (d + 1) := by
  constructor
  · simp only [pendingBodyD, Term.rep_node_val, (bare_data (d + 1)).1, Term.eval, opow_zero,
      one_mul, zero_add]
  · exact (Term.rep_node_stem ..).trans (bare_data (d + 1)).2

def highMarkersD (d : ℕ) : List ℕ → Forest → Forest
  | [], l => l
  | e :: es, l => highMarkersD d es (.mark l (pendingBodyD d e))

theorem highD_op (d : ℕ) (es : List ℕ) (l : Forest) :
    (highMarkersD d es l).eval.op = it (B (d + 1)) (shapeOrd es) l.eval.op := by
  induction es generalizing l with
  | nil => exact (iter_zero ..).symm
  | cons e es ih =>
    rw [highMarkersD, ih]
    change it (B (d + 1)) (shapeOrd es)
      (it (pendingBodyD d e).eval.stem (ω ^ (pendingBodyD d e).eval.val) l.eval.op) = _
    rw [(pendingD_data d e).1, (pendingD_data d e).2]
    exact iter_add (raises_B (d + 1)) l.expansive.1 ..

def openRowsD (d : ℕ) (es : List ℕ) : Pat := (atUnit .nil .nil (highMarkersD d es .nil)).rows

theorem raw_mixed_level (d : ℕ) (es : List ℕ) (hl : IsSuccLimit (shapeOrd es)) :
    HasRankRaw (openRowsD d es) (Lv (Sd d) (scale 0) (shapeOrd es) 0) := by
  have h := (atUnit .nil .nil (highMarkersD d es .nil)).rank
  simp only [atUnit_val, Term.eval, zero_add, highD_op] at h
  change HasRankRaw (openRowsD d es) (ω ^ ω ^ (it (B (d + 1)) (shapeOrd es) (action 0) 0)) at h
  have C := calibrationG (good_all d) (calibrates 0) (shapeOrd es)
  have NR := C.2.1 hl 0
  have hval : it (B (d + 1)) (shapeOrd es) (action 0) 0 = Lv (Sd d) (scale 0) (shapeOrd es) 0 := by
    apply NR.unique
    refine ⟨⟨C.1.positive, ⟨0, rfl⟩⟩, ?_⟩
    rintro z ⟨_, ⟨b, rfl⟩⟩
    exact C.1.normal.monotone (bot_le : (⊥ : Ordinal.{0}) ≤ b)
  rw [hval] at h
  have eps : ω ^ Lv (Sd d) (scale 0) (shapeOrd es) 0 = Lv (Sd d) (scale 0) (shapeOrd es) 0 := by
    have hpos : (0 : Ordinal.{0}) < shapeOrd es := pos_iff_ne_zero.2 hl.ne_bot
    rw [Lv_limit _ _ hl]
    have H : IsNormal (Lv (Sd d) (scale 0) 0) := by
      rw [Lv_zero]; exact isNormal_opow one_lt_omega0
    have fp := derivFamily_fp (f := fun j : Set.Iio (shapeOrd es) => Lv (Sd d) (scale 0) j.1)
      (i := ⟨0, hpos⟩) H 0
    change Lv (Sd d) (scale 0) 0 _ = _ at fp
    rw [Lv_zero] at fp
    exact fp
  rwa [eps, eps] at h

/-- The high part, then `x` bare markers, then a leaf limit row. -/
def closedRowsD (d : ℕ) (es : List ℕ) (x : ℕ) : Pat :=
  (atUnit .nil .nil (.node (markerSeq 0 x (highMarkersD d es .nil)) .nil)).rows

/-- Successor (non-limit) high part: rank `veblenWith (Lv (Sd d) (ω^·) τ) (1 + x) 0`. -/
theorem raw_mixed_level_succ (d : ℕ) (es : List ℕ) (hn : ¬ IsSuccLimit (shapeOrd es)) (x : ℕ) :
    HasRankRaw (closedRowsD d es x)
      (veblenWith (Lv (Sd d) (scale 0) (shapeOrd es)) (1 + x) 0) := by
  have C := calibrationG (good_all d) (calibrates 0) (shapeOrd es)
  have c : Calibrates (Lv (Sd d) (scale 0) (shapeOrd es)) (it (B (d + 1)) (shapeOrd es) (action 0)) := by
    have := C.1; unfold wrkG at this; rwa [if_neg hn] at this
  have hr := (atUnit .nil .nil (.node (markerSeq 0 x (highMarkersD d es .nil)) .nil)).rank
  rw [atUnit_val] at hr
  change HasRankRaw (closedRowsD d es x)
    ((0 : Ordinal.{0}) + ω ^ ω ^ (Hier ((markerSeq 0 x (highMarkersD d es .nil)).eval.op)
      (ω ^ (0 : Ordinal.{0})) 0)) at hr
  rw [zero_add, markerSeq_op, highD_op, opow_zero, B_zero_iter] at hr
  change HasRankRaw (closedRowsD d es x)
    (ω ^ ω ^ (Hier (MH (it (B (d + 1)) (shapeOrd es) (action 0)) x) 1 0)) at hr
  have hv : Hier (MH (it (B (d + 1)) (shapeOrd es) (action 0)) x) 1 0 =
      veblenWith (Lv (Sd d) (scale 0) (shapeOrd es)) (1 + x) 0 := by
    have hl : ¬ IsSuccLimit (x : Ordinal.{0}) := not_isSuccLimit_natCast x
    exact least_point c.normal c.positive (one_add_ne_zero _)
      ((Relative.relative_main c.normal c.expansive c.epsilon c.nextFixed _).1 hl 0)
  rw [hv] at hr
  have hpos : (0 : Ordinal.{0}) < 1 + x := pos_iff_ne_zero.2 (one_add_ne_zero _)
  have eps : ω ^ veblenWith (Lv (Sd d) (scale 0) (shapeOrd es)) (1 + x) 0 =
      veblenWith (Lv (Sd d) (scale 0) (shapeOrd es)) (1 + x) 0 := by
    apply c.epsilon
    have H := veblenWith_veblenWith_of_lt c.normal hpos (0 : Ordinal.{0})
    rwa [veblenWith_zero] at H
  rwa [eps, eps] at hr

/-- Every `P_(d+2) = B (d+2) (action 0) 0` is the rank of literal rows: a single marker
carrying `d + 1` bare pending copies and one ordinary leaf. -/
theorem raw_P (d : ℕ) : HasRankRaw (openRowsD d [1]) (B (d + 2) (action 0) 0) := by
  have hs : shapeOrd [1] = ω := by
    simp only [shapeOrd, Nat.cast_one, opow_one, add_zero]
  have h := raw_mixed_level d [1] (by rw [hs]; exact isSuccLimit_omega0)
  rwa [hs, ← P_eq_Lv] at h

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.raw_mixed_level
#print axioms LogicUnity.TrackA.raw_mixed_level_succ
#print axioms LogicUnity.TrackA.raw_P
