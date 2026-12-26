import LogicUnity.CrossRepo.CodexForwardReturn

/-!
# The only possible breaks in an aligned block

All seven interior dyadic levels move together. Testing any one of them
is equivalent to testing that the first stays below the next aligned
level. In particular at the last block of any raised gap, all layout
tests reduce to one test seven positions from the end.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeQiUniversality
open RealizeTapePointwise (Triple pow_lt pow_le jump_pow)
open DyadicRows (Picks)

variable {q n d i j t : ℕ} {H : Leveled} {f : (initial H).A} {L : List ℕ}

theorem Frame.eight_dvd (r : Frame q d) (wide : 8 ≤ d) : 8 ∣ d := by
  obtain ⟨u,rfl⟩ := r.gap
  exact pow_dvd_pow 2 (RealizeTapePointwise.exp_le (j:=u) (i:=3) wide)

/-- All seven interior images are fixed by the upper bound on the first.
This holds even if the lower endpoint of this block is not pinned. -/
theorem Holds.eight_block (w : Holds H q d n f) (r : Frame q d)
    (dv : 8 ∣ t) (td : t+8 ≤ d) (small : n < d+t+2^2059)
    (cap : (initial H).act f (2^(q+t+1)) < 2^(q+d+t+8)) (v : j ≤ t+7) :
    (initial H).act f (2^(q+j)) = 2^(q+d+j) := by
  have dd := r.eight_dvd (by omega)
  have dq := dd.trans r.divides
  have src := eight_return (dvd_add dq dv)
  have target := dvd_add (dvd_add dq dd) dv
  have upper : (initial H).act f (2^(q+t+8)) < 2^(q+d+t+2^2059) := by
    have b := ((initial H).act_strictMono f).monotone
      (pow_le (show q+t+8 ≤ q+d by omega))
    exact (b.trans_eq w.endpt).trans_lt (pow_lt (by omega))
  have tr := carry_triple (jump_pow (q+t+7)) f
  rw [w.zero] at tr
  have low : 2^(q+d+t+1) ≤ (initial H).act f (2^(q+t+1)) := w.lower (t+1)
  have price := return_bound target src low cap upper (pow_lt (by omega)) tr
  exact fill w.zero w.first (le_antisymm price (w.lower (t+7))) v

theorem Holds.interior_iff (w : Holds H q d n f) (r : Frame q d)
    (dv : 8 ∣ t) (td : t+8 ≤ d) (small : n < d+t+2^2059)
    (l : t+1 ≤ i) (u : i ≤ t+7) :
    (initial H).act f (2^(q+i)) = 2^(q+d+i) ↔
      (initial H).act f (2^(q+t+1)) < 2^(q+d+t+8) := by
  constructor
  · intro eq
    exact (fill w.zero w.first eq l).trans_lt (pow_lt (by omega))
  exact fun h => w.eight_block r dv td small h u

/-- The first eight positions are fixed throughout this band,
independently of the width d. -/
theorem Holds.first_eight (w : Holds H q d n f) (r : Frame q d)
    (wide : 8 ≤ d) (small : n < d+2^2059) (v : j < 8) :
    (initial H).act f (2^(q+j)) = 2^(q+d+j) := by
  have e : (initial H).act f (2^(q+1)) = 2^(q+d+1) := w.2 1 (by simp [pins])
  exact w.eight_block r (dvd_zero 8) wide small (e.trans_lt (pow_lt (by omega))) (by omega)

theorem Range.pass_first_eight (r : Range q d n) (H : Leveled) (p : Picks d (i::L))
    (wide : 8 ≤ d) (small : n < d+2^2059) (v : i < 8) :
    Pass H q d n (i::L) :=
  (r.head H p).mpr ((r.winner_ok H).first_eight r.toFrame wide small v)

theorem Range.pass_block (r : Range q d n) (H : Leveled) (p : Picks d (i::L))
    (dv : 8 ∣ t) (td : t+8 ≤ d) (small : n < d+t+2^2059)
    (l : t+1 ≤ i) (u : i ≤ t+7) :
    Pass H q d n (i::L) ↔ Check q d n (t+1) := by
  rw [r.head H p,r.check H (by omega)]
  exact ((r.winner_ok H).interior_iff r.toFrame dv td small l u).trans
    ((r.winner_ok H).interior_iff r.toFrame dv td small le_rfl (by omega)).symm

theorem Range.every_seventh_from_last (r : Range q d n) (H : Leveled)
    (wide : 8 ≤ d) (small : n < d+(d-8)+2^2059) :
    Every H q d n ↔ Check q d n (d-7) := by
  have dv := Nat.dvd_sub (r.toFrame.eight_dvd wide) (dvd_refl 8)
  rw [show d-7 = d-8+1 by omega,r.one_layout H (by omega)]
  exact r.pass_block H (singleton (by omega) (by omega)) dv (by omega) small (by omega) (by omega)

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.every_seventh_from_last
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.pass_first_eight
