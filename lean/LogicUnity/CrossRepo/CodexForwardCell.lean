import LogicUnity.CrossRepo.CodexForwardEndpoint

/-!
# A single canonical table cell

At the first raised endpoint the exact decision of F for all layouts
is an equality test on one explicitly specified cell. No scan over
rows or quantification over possible words is needed in the test.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open AppFiniteSourceSupply
open RealizeTapePointwise (Returns pow_le pow_lt Triple triple_iff pairWord pair_actions numeral_at)

variable {p n c q d : ℕ}

def JumpCell (c R W : ℕ) : Prop :=
  value (2^(W+1)) (2^R - 2^c) (2^R) = 2^W

theorem triple_iff_jump_cell (ret : Returns (2^(p+n)) (2^p))
    (cp : 0 < c) (cr : c < 2^(p+n)) :
    Triple c (2^(p+n)) (2^(p+n+n)) ↔ JumpCell c (2^(p+n)) (2^(p+n+n)) := by
  let R := 2^(p+n)
  let W := 2^(p+n+n)
  have rw' : R ≤ W := pow_le (Nat.le_add_right ..)
  have rn : R < W+1 := Nat.lt_succ_of_le rw'
  have c0 : 0 < 2^R - 2^c := Nat.sub_pos_of_lt (pow_lt cr)
  have ev : evalL (W+1) (pairWord c R) = 2^R - 2^c :=
    numeral_at c0 ((Nat.sub_le ..).trans (pow_le rn.le))
  unfold JumpCell
  rw [←ev,←cell rw']
  constructor
  · intro t
    exact (DotWitnessRaisedBand.canonical_triple ret cp cr t le_rfl).2.2.1
  intro e
  obtain ⟨s,t⟩ := pair_actions cr rn
  exact (triple_iff (cr.trans rn) rn (Nat.lt_succ_self _)).mpr ⟨_,s,t,e⟩

theorem Frame.shifted_cell (r : Frame q d) :
    Shifted q d ↔ JumpCell (2^(q+d+d/2)) (2^(q+d+d)) (2^(q+4*d)) := by
  unfold Shifted
  rw [Nat.add_assoc q d d,show q+4*d = q+(d+d)+(d+d) by omega]
  exact triple_iff_jump_cell r.full_return (Nat.two_pow_pos _) (pow_lt (by have := r.room;omega))

theorem Range.four_iff_cell (r : Range q d (4*d)) (H : Leveled)
    (wide : 4 ≤ d) :
    ¬ Every H q d (4*d) ↔
      value (2^(2^(q+4*d)+1)) (2^(2^(q+d+d)) - 2^(2^(q+d+d/2)))
        (2^(2^(q+d+d))) = 2^(2^(q+4*d)) :=
  (r.four_iff_shifted H wide).trans r.toFrame.shifted_cell

theorem Range.universal_cell (r : Range q d (4*d)) (H : Leveled)
    (wide : 4 ≤ d) (all : DyadicTests.Universal H) :
    ¬JumpCell (2^(q+d+d/2)) (2^(q+d+d)) (2^(q+4*d)) :=
  fun hit => r.shifted_failure H wide (r.toFrame.shifted_cell.mpr hit) all

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.four_iff_cell
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.universal_cell
