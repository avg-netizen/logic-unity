import LogicUnity.CrossRepo.CodexForwardSeparation
import LogicUnity.CrossRepo.CodexForwardSuffix
import LogicUnity.CrossRepo.DotWitnessForkRecordBadBound

/-!
# The solver comparison at the first raised endpoint

At n = 4d an oversized feasible answer already forces a failure.
The comparison is strict across every pair of low and high profiles.
This uses Dot's upper bound on any bad numeral and the full-cut lower
bound for every good one.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeQiUniversality
open RealizeTapePointwise (pow_lt pow_le Triple)
open DotWitnessForkRecord (slice_bad_bound)

variable {q d i x y : ℕ} {H : Leveled} {f : (initial H).A}

theorem Range.bad_beats_good (r : Range q d (4*d)) (H : Leveled)
    (wide : 4 ≤ d) (small : q+4*d < q+d+d-8+2^2059)
    (last : d ≤ i+7) (ih : i < d)
    (sx : Fits q d (4*d) x) (bad : ¬ Base q d i x)
    (sy : Fits q d (4*d) y) (good : Base q d i y) :
    x < 2^(2^(q+d+d)) ∧ 2^(2^(q+d+d)) + seed q d ≤ y ∧ x < y := by
  have b := slice_bad_bound H r ih sx bad
  rw [←Nat.add_assoc q d d] at b
  have lo : x < 2^(2^(q+d+d)) := b.trans_le (Nat.sub_le ..)
  have s : Slice q d (2^(q+4*d)) y := sy
  have hi := s.good_above_cut r H wide (pow_lt (by omega)) (pow_lt small) last ih good
  exact ⟨lo,hi,lo.trans_le ((Nat.le_add_right ..).trans hi)⟩

/-- There is no numeral comparison left at the top request.
Any non-tight feasible word defeats every tight one. -/
theorem Range.every_four_iff_all (r : Range q d (4*d)) (H : Leveled)
    (wide : 4 ≤ d) (small : q+4*d < q+d+d-8+2^2059) :
    Every H q d (4*d) ↔ ∀ x, Fits q d (4*d) x → Base q d (d-1) x := by
  rw [r.arithmetic_all H (by omega)]
  constructor
  · intro e x sx
    by_contra bad
    obtain ⟨y,l,sy,good⟩ := e x sx
    exact (r.bad_beats_good H wide small (by omega) (by omega) sx bad sy good).2.2.not_ge l
  exact fun h x sx => ⟨x,le_rfl,sx,h x sx⟩

theorem Range.four_failure (r : Range q d (4*d)) (H : Leveled)
    (wide : 4 ≤ d) (small : q+4*d < q+d+d-8+2^2059)
    (sx : Fits q d (4*d) x) (bad : ¬ Base q d (d-1) x) :
    ¬ DyadicTests.Universal H :=
  obstruction H r (by omega) (by omega) sx fun _ l good sy =>
    (r.bad_beats_good H wide small (by omega) (by omega) sx bad sy good).2.2.not_ge l

theorem Range.split_failure (r : Range q d (4*d)) (H : Leveled)
    (wide : 4 ≤ d) (small : q+4*d < q+d+d-8+2^2059)
    (l : 2 ≤ i) (ih : i < d)
    (tr : Triple (2^(q+d+i)) (2^(q+(d+d))) (2^(q+4*d))) :
    ¬ DyadicTests.Universal H := by
  obtain ⟨y,sy,_,br,_⟩ := r.split H le_rfl (pow_lt (by omega)) l ih tr
  apply r.four_failure H wide small sy
  intro good
  obtain ⟨w,b⟩ := r.issued H (x:=y) sy
  apply br.2
  exact (b i ih).mp (fill w.zero w.first ((b _ (by omega)).mpr good) (by omega))

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.bad_beats_good
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.every_four_iff_all
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.split_failure
