import LogicUnity.Lanes.AstraA5.Calibration

/-! Literal translation of the high summands in a mixed top. The ordinary leaves
under T are siblings of K, so E repeats one whole truncated pending marker. -/
namespace LogicUnity.Lanes.AstraA5

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3

/-- A local K followed by e ordinary leaves, all under one marker. -/
def pendingBody (e : ℕ) : Body := Term.rep (fun b => .node b .nil) e (bare 1)

theorem pending_data (e : ℕ) :
    (pendingBody e).eval.val = e ∧ (pendingBody e).eval.stem = B 1 := by
  constructor
  · simp only [pendingBody,Term.rep_node_val,(bare_data 1).1,Term.eval,opow_zero,
        one_mul,zero_add]
  · exact (Term.rep_node_stem ..).trans (bare_data 1).2

def highMarkers : List ℕ → Forest → Forest
  | [], l => l
  | e::es, l => highMarkers es (.mark l (pendingBody e))

theorem high_op (es : List ℕ) (l : Forest) :
    (highMarkers es l).eval.op = it (B 1) (shapeOrd es) l.eval.op := by
  induction es generalizing l with
  | nil => exact (iter_zero ..).symm
  | cons e es ih =>
    rw [highMarkers,ih]
    change it (B 1) (shapeOrd es)
      (it (pendingBody e).eval.stem (ω^(pendingBody e).eval.val) l.eval.op) = _
    rw [(pending_data e).1,(pending_data e).2]
    exact iter_add (raises_B 1) l.expansive.1 .. 

def lowMarkers (n : ℕ) (l : Forest) : Forest := markerSeq 0 n l

theorem low_op (n : ℕ) (l : Forest) : (lowMarkers n l).eval.op = MH l.eval.op n := by
  induction n with
  | zero => exact (MH_zero _).symm
  | succ n ih =>
    change (Term.rep _ (n+1) l).eval.op = _
    rw [Term.rep_succ]
    change (bare 0).eval.act (lowMarkers n l).eval.op = _
    rw [bare_act,ih,Nat.cast_succ,MH_add_one]; rfl

/-- The high part alone. The base, root, owner and unit are included by atUnit.rows. -/
def openRows (es : List ℕ) : Pat := (atUnit .nil .nil (highMarkers es .nil)).rows

/-- The same high part with x ordinary transfer rows and one closing N(5). -/
def closedRows (es : List ℕ) (x : ℕ) : Pat :=
  (atUnit .nil .nil (.node (lowMarkers x (highMarkers es .nil)) .nil)).rows

theorem raw_open_action (es : List ℕ) :
    HasRankRaw (openRows es) (ω^ω^(stage (shapeOrd es) 0)) := by
  have h := (atUnit .nil .nil (highMarkers es .nil)).rank
  simpa only [atUnit_val,Term.eval,zero_add,high_op,openRows,stage] using h

theorem raw_closed_action (es : List ℕ) (x : ℕ) :
    HasRankRaw (closedRows es x) (ω^ω^(Hier (MH (stage (shapeOrd es)) x) 1 0)) := by
  have h := (atUnit .nil .nil (.node (lowMarkers x (highMarkers es .nil)) .nil)).rank
  simpa only [atUnit_val,Term.eval,opow_zero,zero_add,low_op,high_op,closedRows,stage] using h

/-- At a limit high coefficient with no a-tail, the result is the first common fixed point. -/
theorem raw_mixed_limit (es : List ℕ) (hl : IsSuccLimit (shapeOrd es)) :
    HasRankRaw (openRows es) (level (shapeOrd es) 0) := by
  have h := raw_open_action es
  have eps := (stage_limit_least hl 0).1.2 0 (pos_iff_ne_zero.2 hl.ne_bot)
  rw [level_zero] at eps
  change ω^(stage (shapeOrd es) 0) = _ at eps
  rwa [eps,eps,stage_limit_zero hl] at h

/-- At finite or successor high coefficients use the original bridge's 1+x convention. -/
theorem raw_mixed_successor (es : List ℕ) (hn : ¬ IsSuccLimit (shapeOrd es)) (x : ℕ) :
    HasRankRaw (closedRows es x) (veblenWith (level (shapeOrd es)) (1+(x : O)) 0) := by
  have h := raw_closed_action es x
  rwa [← working_other hn,calibrated_tail (transfinite_calibration _).1] at h

/-- At a limit high coefficient the first ordinary marker converts the next-range
action to the calibrated base. The Veblen index is exactly the positive a-count. -/
theorem raw_mixed_limit_tail (es : List ℕ) (hl : IsSuccLimit (shapeOrd es)) (x : ℕ) :
    HasRankRaw (closedRows es (x+1)) (veblenWith (level (shapeOrd es)) ((x+1 : ℕ) : O) 0) := by
  have e : ((x+1 : ℕ) : O) = 1+(x : O) := by rw [Nat.add_comm,Nat.cast_add,Nat.cast_one]
  have op : MH (stage (shapeOrd es)) ((x+1 : ℕ) : O) =
      MH (working (shapeOrd es)) x := by
    rw [working_limit hl,← MH_one,MH_add (stage_exp _),e]
  have h := raw_closed_action es (x+1)
  rwa [op,calibrated_tail (transfinite_calibration _).1,← e] at h

/-- Literal dyadic expansion, with arbitrary preceding roots, owner items and
markers in the unit. The new address on each K is supplied by the row encoder. -/
theorem E_pending_height (r : Roots) (i : Items) (l : Forest) (e m : ℕ) :
    E (atUnit r i (.mark l (pendingBody (e+1)))).rows m =
    some (atUnit r i (Term.rep (fun f => .mark f (pendingBody e)) (2^m) l)).rows := by
  let h := Term.Lim.node (i := r) (Term.Lim.node (i := .nil)
    (Term.Lim.unit (i := i) (Term.Lim.markLeaf l (pendingBody e))))
  have he : pendingBody (e+1) = .node (pendingBody e) .nil := Term.rep_succ ..
  rw [he]
  exact (h.raw Cursor.root Placed.root.bound).2 m

/-- The two higher indecomposables d < e. -/
theorem raw_omega_squared :
    HasRankRaw (openRows [2]) (level (ω^(2 : O)) 0) := by
  have h : shapeOrd [2] = ω^(2 : O) := by simp [shapeOrd]
  have lim : IsSuccLimit (ω^(2 : O)) := isSuccLimit_opow_left isSuccLimit_omega0 (by norm_num)
  exact h ▸ raw_mixed_limit [2] (h ▸ lim)

/-- The mixed top d+b. -/
theorem raw_omega_plus_one :
    HasRankRaw (closedRows [1,0] 0) (veblenWith (diagonal lambdaFamily) 1 0) := by
  have e : shapeOrd [1,0] = ω+1 := by simp [shapeOrd]
  have h := raw_mixed_successor [1,0] (e ▸ not_limit_succ ω) 0
  simpa only [e,level_succ,level_omega,Nat.cast_zero,add_zero] using h

/-- The mixed top d+a. -/
theorem raw_omega_then_a :
    HasRankRaw (closedRows [1] 1) (veblenWith lambdaFamily 1 0) := by
  have e : shapeOrd [1] = ω := by simp [shapeOrd]
  have h := raw_mixed_limit_tail [1] (e ▸ isSuccLimit_omega0) 0
  simpa [e,level_omega] using h

end LogicUnity.Lanes.AstraA5

#print axioms LogicUnity.Lanes.AstraA5.raw_mixed_limit
#print axioms LogicUnity.Lanes.AstraA5.raw_mixed_successor
#print axioms LogicUnity.Lanes.AstraA5.raw_mixed_limit_tail
#print axioms LogicUnity.Lanes.AstraA5.E_pending_height
#print axioms LogicUnity.Lanes.AstraA5.raw_omega_squared
#print axioms LogicUnity.Lanes.AstraA5.raw_omega_plus_one
#print axioms LogicUnity.Lanes.AstraA5.raw_omega_then_a
