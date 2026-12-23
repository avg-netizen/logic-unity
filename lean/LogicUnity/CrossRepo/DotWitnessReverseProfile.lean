import LogicUnity.CrossRepo.DotWitnessReverseGap
import LogicUnity.CrossRepo.RealizeCompletionRaise

namespace LogicUnity.CrossRepo.DotWitnessReverseProfile

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy AppMixedSuffix ReflectionCompletion
open RealizeTapeRecognition RealizeCompletion RoadmapFront DotWitnessReverseGap
open RealizeTapePointwise (pointwise_iff read_lt)

local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys us vs : List ℕ} {H : Leveled}

/-- The actual upper reply suffices for the screen: separation from
the *lower envelope* is not necessary. -/
theorem replies_of_upper_profile (s : Step P k) (Y : Admitted P ys)
    (F : s.Feasible H xs us) (G : s.Feasible H ys vs)
    (Bound : ∀ j (B : j < (ask P k).length),
      replyUpper s ys (ask P k)[j] ≤ us[j]'(B.trans_eq F.len.symm)) :
    vs ⊑ us := by
  apply List.forall₂_iff_get.mpr
  refine ⟨G.len.trans F.len.symm,?_⟩
  intro j a b
  have B := a.trans_eq G.len
  exact (reply_bounds s Y G B).2.trans (Bound j B)

/-- For a tight old gap, strict increase forces every reply exactly at
its left (and right) room bound. This uses actual feasible words. -/
theorem tight_bounds (s : Step P k) (X : Admitted P xs)
    (Tight : read xs (k+2) + read xs (gapLo (P[k]'s.fit)) =
      read xs (k+1) + read xs (gapHi (P[k]'s.fit)))
    {t : ℕ} (M : t ∈ ask P k) :
    replyUpper s xs t = replyLower s xs t := by
  obtain ⟨lo,hi⟩ := s.gap.2 t M
  have tb : t < xs.length := by rw [X.length]; have := s.fit; have := s.request_lt M; omega
  have hb : gapHi (P[k]'s.fit) < xs.length := by
    rw [X.length]
    have B := (gap_bounds (s.valid.rows k s.fit) s.suit).2.1
    have := s.fit
    omega
  have a := read_lt X.sorted lo tb
  have b := read_lt X.sorted hi hb
  unfold replyUpper replyLower
  omega

/-- Enlarging a chart by an increasing map cannot squeeze its
left numerical reply bound. This applies to all requests at once. -/
theorem lower_mono_map (s : Step P k) (X : Admitted P xs)
    {f : ℕ → ℕ} (F : StrictMono f) {t : ℕ} (M : t ∈ ask P k) :
    replyLower s xs t ≤ replyLower s (xs.map f) t := by
  have lo := (s.gap.2 t M).1
  have tb : t < xs.length := by rw [X.length]; have := s.fit; have := s.request_lt M; omega
  have ob : k+1 < xs.length := by rw [X.length]; have := s.fit; omega
  unfold replyLower
  rw [read_map ob,read_map tb,read_map (lo.trans tb)]
  have L := nat_expands F ((read_lt X.sorted lo tb).le)
  have O : read xs (k+1) ≤ f (read xs (k+1)) := F.le_apply
  omega

/-- A transport-generated strict dominator with a tight source gap
defeats every possible escaping candidate at the enlarged source,
not merely candidates obtained by transporting the original word. -/
theorem tight_map_no_escape (s : Step P k) (X : Admitted P xs)
    {f : ℕ → ℕ} (F : StrictMono f) (Y : Admitted P (xs.map f)) (N : xs ≠ xs.map f)
    (Tight : read xs (k+2) + read xs (gapLo (P[k]'s.fit)) =
      read xs (k+1) + read xs (gapHi (P[k]'s.fit))) :
    ¬ s.Escapes H (xs.map f) us := by
  intro E
  have lower : xs ⊑ xs.map f := by
    apply (pointwise_iff (by simp : xs.length = (xs.map f).length)).mpr
    intro i I
    rw [read_map I]
    exact F.le_apply
  let vs := chosen H P k xs
  have G : s.Feasible H xs vs := s.chosen_ok H X
  exact E.2 xs X lower N vs G (ordered_replies_of_gap s Y X E.1 G
    (fun t M => (tight_bounds s X Tight M).le.trans (lower_mono_map s X F M)))

#print axioms replies_of_upper_profile
#print axioms tight_bounds
#print axioms lower_mono_map
#print axioms tight_map_no_escape

end LogicUnity.CrossRepo.DotWitnessReverseProfile
