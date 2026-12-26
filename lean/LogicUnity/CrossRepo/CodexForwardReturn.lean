import LogicUnity.CrossRepo.CodexForwardEight
import LogicUnity.CrossRepo.CodexForwardBound

/-!
# Return intervals in arbitrary completion steps

Use a return to a pin whose image is in the top seven dyadic levels
before an aligned level q+8. All earlier source points with a zero
origin triple then land at or below level q+7. This works for arbitrary
row stride, request set, and non-power values of both source points.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (Triple Returns origin read_lt pow_lt pow_le minimum_position)

variable {P : Pat} {k a b i j n q t x c : ℕ} {xs ys : List ℕ} {H : Leveled}
variable {s : Step P k} {f g : (initial H).A}

theorem Raised.return_bound (dv : 8 ∣ q) (r : Returns x c)
    (lo : 2^(q+1) ≤ (initial H).act f c) (hi : (initial H).act f c < 2^(q+8))
    (cap : (initial H).act f x < 2^(q+2^2059)) (tx : t < x)
    (w : Triple 0 ((initial H).act f t) ((initial H).act f x)) :
    (initial H).act f t ≤ 2^(q+7) := by
  by_contra! large
  rcases lt_or_ge ((initial H).act f t) (2^(q+8)) with v|v
  · obtain ⟨z,l,u⟩ := over_cross H w large v
    exact (l.trans cap).not_ge (eight_cross dv (u.lower ((pow_le (by omega)).trans large.le)))
  have h := cross_from r hi (v.trans (((initial H).act_strictMono f).monotone
    (Nat.le_sub_one_of_lt tx)))
  exact cap.not_ge (eight_cross dv (h.lower lo))

namespace Step

/-- No condition on the size of the roof relative to the penultimate
pin except the relative column bound. -/
theorem Matches.return_profile (d : s.Matches H xs f) (ad : Admitted P xs)
    (zero : read xs 0 = 0) (dv : 8 ∣ q)
    (r : Returns (read xs s.hi) (read xs s.lo))
    (lo : 2^(q+1) ≤ read xs (k+1)) (hi : read xs (k+1) < 2^(q+8))
    (l : 2^a ≤ read xs (k+1)) (e : a+s.span = q+8)
    (cap : read xs (k+2) < 2^(q+2^2059)) (v : i < s.span) :
    s.level H xs f i = 2^(a+i) := by
  have h : s.Anchor xs 0 := zero ▸ s.original_anchor ad
  have th : Thresholds 0 (fun i => 2^(a+i)) := by
    simpa using additive_thresholds 0 a
  have above := d.above ad h th l v.le
  refine le_antisymm ?_ above
  let j := s.span-1
  have vj : j < s.span := by unfold j;omega
  have ej : a+j = q+7 := by unfold j;omega
  have b : s.level H xs f j ≤ 2^(a+j) := by
    have jj : s.lo+j < s.hi := by unfold span at vj;omega
    have p := s.pins
    have fit := s.fit
    have size := ad.length
    rw [ej]
    exact Raised.return_bound dv r (by rw [d.bounds.1];exact lo)
      (d.bounds.1.trans_lt hi) (d.bounds.2.trans_lt cap)
      (read_lt ad.sorted jj (by omega)) (d.triple ad h (Nat.le_add_right ..) jj le_rfl).1
  rcases (show i ≤ j by unfold j;omega).eq_or_lt with rfl|ij
  · exact b
  by_contra! big
  exact (th.inc (Nat.lt_succ_self j)).not_ge ((d.overshoot ad h th big ij vj.le).trans b)

theorem forward_return (s : Step P k) (m : xs ∈ front H P)
    (zero : read xs 0 = 0) (dv : 8 ∣ q)
    (r : Returns (read xs s.hi) (read xs s.lo))
    (lo : 2^(q+1) ≤ read xs (k+1)) (hi : read xs (k+1) < 2^(q+8))
    (l : 2^a ≤ read xs (k+1)) (e : a+s.span = q+8)
    (cap : read xs (k+2) < 2^(q+2^2059)) :
    forward H P k xs ∈ front H (target P k) := by
  apply s.profile_forward (L:=fun i => 2^(a+(i-s.lo))) m
  intro f d i req
  obtain ⟨eq,v⟩ := s.request_offset req
  have b := d.return_profile ((exact_front H).mp m).1 zero dv r lo hi l e cap v
  rwa [level,eq] at b

theorem forward_return_floor (s : Step P k) (m : xs ∈ front H P)
    (zero : read xs 0 = 0) (dv : 8 ∣ q)
    (r : Returns (read xs s.hi) (read xs s.lo))
    (e : k+s.span = q+8) (short : s.span ≤ 7)
    (hi : read xs (k+1) < 2^(q+8))
    (cap : read xs (k+2) < 2^(q+2^2059)) :
    forward H P k xs ∈ front H (target P k) := by
  have ad := ((exact_front H).mp m).1
  have fit := s.fit
  have l := minimum_position (n:=k) ad (by rw [ad.length];omega)
  rw [zero,Nat.zero_add] at l
  exact s.forward_return m zero dv r ((pow_le (by omega)).trans l) hi l e cap

end Step
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.forward_return
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.forward_return_floor
