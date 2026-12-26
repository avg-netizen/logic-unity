import LogicUnity.CrossRepo.CodexForwardWindow

/-!
# The sole possible full-residue answer

The same low residue cannot hit one column at two different
heights unless the higher numeral is the last lift of the lower one.
At every intermediate level the numeral must take the upper half:
the lower choice would already realize the previous height. This
eliminates the minimization in the forward test even above 4d.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open AppFiniteSourceSupply
open RealizeTapePointwise (pow_le pow_lt exp_le Triple numeral_at)
open RealizeTapePointwise.Width (red_eq)
open GeminiWitnessForwardBand (slice_residue_eq_seed_iff)

variable {b r z x y n q d k : ℕ}

theorem upper_residue (p : 2^k < y) (l : y ≤ 2^(k+1)) :
    y = 2^k + PositiveResidue (2^k) y := by
  rw [pow_succ] at l
  have e : y-1 = (y-1-2^k)+2^k := by omega
  unfold PositiveResidue
  rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : y-1-2^k < 2^k)]
  omega

/-- Arbitrary column, arbitrary lower row and exact heights.
In particular this has no totality or dyadic alignment assumption. -/
theorem column_unique (br : b < r) (rz : r ≤ z)
    (xp : 0 < x) (xr : x ≤ 2^r) (yp : 0 < y) (yz : y ≤ 2^z)
    (lo : Column b r x) (hi : Column b z y)
    (same : PositiveResidue (2^r) y = x) :
    y = move r z x := by
  let f := shiftWord (y-1)
  have ev : evalL z f = y := numeral_at yp yz
  have ev' : evalL (z+1) f = y := numeral_at yp (yz.trans (pow_le (Nat.le_succ _)))
  have endpt : actN (z+1) f b = z := (cell (br.le.trans rz)).mpr (by rw [ev'];exact hi)
  suffices all : ∀ k, r ≤ k → k ≤ z → evalL k f = move r k x by
    exact ev.symm.trans (all z rz le_rfl)
  intro k l
  induction k,l using Nat.le_induction with
  | base =>
    intro _
    rw [move_self,←AppMovingObserver.evalL_residue rz,ev]
    exact same
  | succ k l ih =>
    intro kz
    have prev := ih (by omega)
    have lower : Column b k (move r k x) := by
      rcases l.eq_or_lt with e|lt
      · rw [←e,move_self];exact lo
      exact (move_column lt br xp xr).mpr lo
    have top : 2^k < evalL (k+1) f := by
      by_contra! small
      have eq := (RealizeTapePointwise.at_most (Nat.le_succ _) small).trans prev
      have hit : actN (k+1) f b = k := (cell (br.le.trans l)).mpr (by rw [eq];exact lower)
      rw [actN_project (show k+1≤z+1 by omega),endpt] at hit
      omega
    rw [upper_residue top (evalL_range _ _).2,AppMovingObserver.evalL_residue (Nat.le_succ _),
      prev,move,move,pow_succ]
    have := pow_le l
    omega

theorem Range.full_unique (a : Range q d n) (H : Leveled)
    (s : Fits q d n y) (dv : 2^(2^(q+d+d)) ∣ y - seed q d) :
    y = move (2^(q+(d+d))) (2^(q+n)) (seed q d) := by
  have r := (a.bottom_row H (x:=seed q d)).mpr rfl
  have sx : seed q d ≤ y := by
    rw [←(slice_residue_eq_seed_iff a.room).mpr s.2.2.1]
    unfold PositiveResidue
    exact Nat.succ_le_of_lt ((Nat.mod_le _ _).trans_lt (Nat.pred_lt s.1.ne'))
  rw [Nat.add_assoc q d d] at dv
  have m := (Nat.modEq_zero_iff_dvd.mpr dv).add_right (seed q d)
  rw [Nat.sub_add_cancel sx,Nat.zero_add] at m
  have br : 2^(q+d) < 2^(q+(d+d)) := pow_lt (by have := a.room;omega)
  exact column_unique br (pow_le (Nat.add_le_add_left a.bottom q))
    r.1 r.2.1.le s.1 s.2.1.le r.2.2.2 s.2.2.2
    ((red_eq s.1 r.1 m).trans (positiveResidue_identity r.1 r.2.1.le))

theorem Range.last_good (a : Range q d n) (H : Leveled)
    (_s : Fits q d n y) (eq : y = move (2^(q+(d+d))) (2^(q+n)) (seed q d))
    {i : ℕ} (ih : i < d) : Base q d i y := by
  have u : Base q d i (seed q d) := by
    have b := (a.bottom_row H (x:=seed q d)).mpr rfl
    exact (slice_residue_eq_seed_iff a.room).mp (positiveResidue_identity b.1
      ((Nat.le_succ _).trans (a.toFrame.seed_size.2.le.trans
        (pow_le ((pow_le (Nat.le_add_right ..)).trans (Nat.le_succ _))))))
  rw [eq]
  rcases a.bottom.eq_or_lt with e|lt
  · rw [←e,move_self];exact u
  exact (base_move (pow_lt (Nat.add_lt_add_left lt q))
    (a.toFrame.below ih) a.toFrame.seed_size.1).mpr u

theorem Range.only_pass (a : Range q d n) (H : Leveled)
    (wide : 4 ≤ d)
    (full : ∀ y, Fits q d n y → Base q d (d-1) y → 2^(2^(q+d+d)) ∣ y - seed q d) :
    Every H q d n ↔ ∀ x, Fits q d n x →
      x = move (2^(q+(d+d))) (2^(q+n)) (seed q d) := by
  rw [a.arithmetic_all H (by omega)]
  constructor
  · intro all x sx
    obtain ⟨y,l,sy,ok⟩ := all x sx
    have eq := a.full_unique H sy (full y sy ok)
    rcases a.bottom.eq_or_lt with e|lt
    · rw [←e,move_self]
      rw [←e] at sx
      exact a.only H sx
    exact (a.last_interval H lt).mp ⟨sx,((a.last_interval H lt).mpr eq).2.trans_le l⟩
  exact fun all x sx => ⟨x,le_rfl,sx,a.last_good H sx (all x sx) (by omega)⟩

theorem Range.bad_iff_failure (a : Range q d n) (H : Leveled)
    (wide : 4 ≤ d)
    (full : ∀ y, Fits q d n y → Base q d (d-1) y → 2^(2^(q+d+d)) ∣ y - seed q d) :
    ¬ Every H q d n ↔ ∃ i < d, ∃ x, Fits q d n x ∧ ¬ Base q d i x := by
  constructor
  · intro fail
    by_contra! all
    exact fail ((a.arithmetic_all H (by omega)).mpr
      (fun x sx => ⟨x,le_rfl,sx,all _ (by omega) x sx⟩))
  rintro ⟨i,ih,x,s,bad⟩ ok
  exact bad (a.last_good H s ((a.only_pass H wide full).mp ok x s) ih)

theorem Range.window_iff (a : Range q d n) (H : Leveled)
    (wide : 8 ≤ d) (n8 : n ≤ 8*d) :
    ¬ Every H q d n ↔ Triple (2^(q+d+d/2)) (2^(q+d+d)) (2^(q+n)) :=
  (a.bad_iff_failure H (by omega) fun _ s ok =>
    (a.window_residue wide n8 (by omega) (by omega) s).mp ok).trans
      (a.bad_window_iff H (by omega) n8)

theorem Range.window_failure (a : Range q d n) (H : Leveled)
    (wide : 8 ≤ d) (n8 : n ≤ 8*d)
    (t : Triple (2^(q+d+d/2)) (2^(q+d+d)) (2^(q+n))) :
    ¬ DyadicTests.Universal H :=
  fun all => (a.window_iff H wide n8).mpr t fun L p ne =>
    all _ _ (a.step H p ne) _ (a.front H L)

theorem Range.capped_iff (a : Range q d n) (H : Leveled)
    (wide : 4 ≤ d) (cap : q+n < q+d+d-8+2^2059) :
    ¬ Every H q d n ↔ ∃ i < d, ∃ x, Fits q d n x ∧ ¬ Base q d i x :=
  a.bad_iff_failure H wide fun x s ok =>
    Slice.full_residue (z:=2^(q+n)) s a.toFrame wide
      (pow_le (by have := a.bottom;omega)) (pow_lt cap) (by omega) (by omega) ok

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.column_unique
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.full_unique
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.window_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.capped_iff
