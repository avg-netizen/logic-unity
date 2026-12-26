import LogicUnity.CrossRepo.CodexForwardInterval
import LogicUnity.CrossRepo.RealizeCompletionDyadicFloor

/-!
# Forward preservation below the next level

The hypotheses refer only to the input pins and the old address
span. There is no restriction on the number of requested positions,
the stride, the rest of the tape, or the original choice of numeral.
The absolute dyadic bound applies to rows starting at address zero
too. The old origin remains available by lowering through the triple
from that origin to the last source and the penultimate pin.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Step

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (Triple origin read_lt pow_lt pow_le minimum_position)

variable {P : Pat} {k a b i j n : ℕ} {xs ys : List ℕ} {H : Leveled}
variable {s : Step P k} {f g : (initial H).A} {w : ℕ → ℕ} {c : ℕ}

theorem request_offset (s : Step P k) (hi : i ∈ ask P k) :
    s.lo+(i-s.lo) = i ∧ i-s.lo < s.span := by
  have v : s.lo < i ∧ i < s.hi := s.gap.2 _ hi
  unfold span
  omega

theorem Matches.request_below_next (d : s.Matches H xs f) (ad : Admitted P xs)
    (atC : s.Anchor xs c) (h : Thresholds c w) (l : w 0 ≤ read xs (k+1))
    (cap : read xs (k+2) < w (s.span+1)) (hi : i ∈ ask P k) :
    (initial H).act f (read xs i) = w (i-s.lo) := by
  obtain ⟨e,v⟩ := s.request_offset hi
  have eq := d.below_next ad atC h l cap v
  rwa [level,e] at eq

theorem Feasible.below_next (r : s.Feasible H xs ys) (ad : Admitted P xs)
    (atC : s.Anchor xs c) (h : Thresholds c w) (l : w 0 ≤ read xs (k+1))
    (cap : read xs (k+2) < w (s.span+1)) :
    ys = (ask P k).map (fun i => w (i-s.lo)) :=
  r.profile fun _ d _ hi => d.request_below_next ad atC h l cap hi

theorem forward_below_next (m : xs ∈ front H P)
    (atC : s.Anchor xs c) (h : Thresholds c w) (l : w 0 ≤ read xs (k+1))
    (cap : read xs (k+2) < w (s.span+1)) :
    forward H P k xs ∈ front H (target P k) :=
  s.profile_forward (L:=fun i => w (i-s.lo)) m fun _ d _ hi =>
    d.request_below_next ((exact_front H).mp m).1 atC h l cap hi

theorem forward_additive (m : xs ∈ front H P)
    (atC : s.Anchor xs c) (l : c+2^a ≤ read xs (k+1))
    (cap : read xs (k+2) < c+2^(a+s.span+1)) :
    forward H P k xs ∈ front H (target P k) :=
  forward_below_next m atC (additive_thresholds c a) l cap

theorem forward_exponential (m : xs ∈ front H P)
    (atC : s.Anchor xs c) (lo : 2^b ≤ c) (hi : c < 2^(b+1))
    (l : 2^(b+2^a) ≤ read xs (k+1))
    (cap : read xs (k+2) < 2^(b+2^(a+s.span+1))) :
    forward H P k xs ∈ front H (target P k) :=
  forward_below_next m atC (exponential_thresholds lo hi a) l cap

theorem all_rows_floor (s : Step P k) (H : Leveled) (ad : Admitted P xs) :
    read xs 0 + 2^(k+s.span) ≤ read xs (k+2) := by
  have u := s.fit
  have l := minimum_position (n:=k) ad (by rw [ad.length];omega)
  obtain ⟨f,d⟩ := s.admitted_matches H ad
  exact (d.above ad (s.original_anchor ad) (additive_thresholds _ k) l le_rfl).trans_eq d.level_end

/-- The old coordinates before the roof are forced, even if the
row moves the first address and the roof is above the floor. -/
theorem prefix_below_double (s : Step P k) (H : Leveled) (ad : Admitted P xs)
    (cap : read xs (k+2) < read xs 0 + 2^(k+s.span+1)) (li : i ≤ k) :
    read xs (i+1) = read xs 0 + 2^i := by
  have fit := s.fit
  have v : 0 < s.span := (Nat.zero_lt_succ _).trans_le s.span_ge
  have u := minimum_position (n:=k) ad (by rw [ad.length];omega)
  obtain ⟨f,d⟩ := s.admitted_matches H ad
  have fixed := d.below_next ad (s.original_anchor ad) (additive_thresholds _ k) u cap v
  rw [d.level_start] at fixed
  change read xs (k+1) = read xs 0 + 2^k at fixed
  have lower := minimum_position (n:=i) ad (by rw [ad.length];omega)
  refine le_antisymm ?_ lower
  have h := RealizeTapePointwise.factor (i:=i+1) (n:=k-i) ad (by omega)
    (by rw [ad.length];omega)
  rw [show i+1+(k-i) = k+1 by omega,fixed,Nat.add_sub_cancel_left] at h
  have diff : read xs (i+1) - read xs 0 ≤ 2^i := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (k-i))
    rwa [←pow_add,Nat.sub_add_cancel li]
  omega

theorem forward_below_double (s : Step P k) (m : xs ∈ front H P)
    (cap : read xs (k+2) < read xs 0 + 2^(k+s.span+1)) :
    forward H P k xs ∈ front H (target P k) := by
  have ad := ((exact_front H).mp m).1
  have fit := s.fit
  exact forward_additive m (s.original_anchor ad) (minimum_position ad (by rw [ad.length];omega)) cap

/-- An actual failure must cross both extra levels at every applicable
anchor. The first bound does not require choosing an anchor. -/
theorem failure_cost (s : Step P k) (m : xs ∈ front H P)
    (bad : forward H P k xs ∉ front H (target P k)) :
    read xs 0 + 2^(k+s.span+1) ≤ read xs (k+2) ∧
    ∀ c, s.Anchor xs c →
      (∀ a, c+2^a ≤ read xs (k+1) → c+2^(a+s.span+1) ≤ read xs (k+2)) ∧
      (∀ a b, 2^b ≤ c → c < 2^(b+1) → 2^(b+2^a) ≤ read xs (k+1) →
        2^(b+2^(a+s.span+1)) ≤ read xs (k+2)) :=
  ⟨le_of_not_gt (fun h => bad (s.forward_below_double m h)),fun _ anchor =>
    ⟨fun _ l => le_of_not_gt fun h => bad (forward_additive m anchor l h),
     fun _ _ u v l => le_of_not_gt fun h => bad (forward_exponential m anchor u v l h)⟩⟩

end LogicUnity.CrossRepo.RealizeCompletion.Step

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.all_rows_floor
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.prefix_below_double
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.failure_cost
