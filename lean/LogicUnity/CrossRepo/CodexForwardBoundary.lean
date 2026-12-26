import LogicUnity.CrossRepo.CodexForwardBound
import LogicUnity.CrossRepo.RealizeCompletionLowerRow

/-!
# One request suffices at the boundary, in every stride

At the next level all replies are totally ordered by pointwise
comparison. If the actual solver misses the lower level at any
request, check only the first such request. A witness hitting it
at the lower level proves failure, without a comparison on the
remaining slots. Failure also forces alignment of the anchor.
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

variable {P : Pat} {k a b i j n : ℕ} {xs ys us vs : List ℕ} {H : Leveled}
variable {s : Step P k} {f g : (initial H).A} {w : ℕ → ℕ} {c : ℕ}
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

theorem Matches.before_lower (d : s.Matches H xs f) (ad : Admitted P xs)
    (atC : s.Anchor xs c) (h : Thresholds c w) (l : w 0 ≤ read xs (k+1))
    (low : s.level H xs f j = w j) (ij : i ≤ j) (v : j ≤ s.span) :
    s.level H xs f i = w i := by
  rcases ij.eq_or_lt with rfl|lt
  · exact low
  apply le_antisymm _ (d.above ad atC h l (lt.le.trans v))
  by_contra! high
  exact (h.inc (Nat.lt_succ_self j)).not_ge ((d.overshoot ad atC h high lt v).trans_eq low)

theorem Matches.ordered (d : s.Matches H xs f) (e : s.Matches H xs g)
    (ad : Admitted P xs) (atC : s.Anchor xs c) (h : Thresholds c w)
    (l : w 0 ≤ read xs (k+1)) (cap : read xs (k+2) ≤ w (s.span+1))
    (better : s.level H xs f i < s.level H xs g i) (v : i < s.span)
    (jv : j < s.span) : s.level H xs f j ≤ s.level H xs g j := by
  have u : w i < w (i+1) := h.inc (Nat.lt_succ_self i)
  have lo : s.level H xs f i = w i := by
    rcases d.at_most_next ad atC h l cap v with r|r
    · exact r
    rcases e.at_most_next ad atC h l cap v with t|t <;> omega
  rcases le_or_gt j i with ji|ij
  · exact (d.before_lower ad atC h l lo ji v.le).trans_le (e.above ad atC h l jv.le)
  have ge := e.overshoot ad atC h (lo.symm.trans_lt better) ij jv.le
  rcases d.at_most_next ad atC h l cap jv with t|t
  · exact t.trans_le ((h.inc (Nat.lt_succ_self j)).le.trans ge)
  exact t.trans_le ge

theorem level_request (s : Step P k) (hi : i ∈ ask P k) (xs : List ℕ) (f : (initial H).A) :
    s.level H xs f (i-s.lo) = (initial H).act f (read xs i) := by
  rw [level,(s.request_offset hi).1]

private theorem answer_le (dom : ∀ i ∈ ask P k, (initial H).act f (read xs i) ≤
    (initial H).act g (read xs i)) :
    answerAt H P k xs f ⊑ answerAt H P k xs g := by
  rw [answerAt,answerAt,List.map_map,List.map_map]
  generalize ask P k = L at *
  induction L with
  | nil => exact .nil
  | cons i L ih =>
    exact .cons (dom i (by simp)) (ih fun j hj => dom j (List.mem_cons_of_mem _ hj))

theorem boundary_total (ad : Admitted P xs) (atC : s.Anchor xs c) (h : Thresholds c w)
    (l : w 0 ≤ read xs (k+1)) (cap : read xs (k+2) ≤ w (s.span+1))
    (u : s.Feasible H xs us) (v : s.Feasible H xs vs) : us ⊑ vs ∨ vs ⊑ us := by
  obtain ⟨f,d,rfl⟩ := u
  obtain ⟨g,e,rfl⟩ := v
  change s.Matches H xs f at d
  change s.Matches H xs g at e
  by_cases dom : ∀ i ∈ ask P k, (initial H).act f (read xs i) ≤ (initial H).act g (read xs i)
  · exact Or.inl (answer_le dom)
  push Not at dom
  obtain ⟨i,hi,better⟩ := dom
  rw [←s.level_request hi,←s.level_request hi] at better
  refine Or.inr (answer_le fun j hj => ?_)
  rw [←s.level_request hj,←s.level_request hj]
  exact e.ordered d ad atC h l cap better (s.request_offset hi).2 (s.request_offset hj).2

noncomputable def selectedAction (P : Pat) (k : ℕ) (H : Leveled) (xs : List ℕ) : (initial H).A :=
  term (initial H) (root H) (choice P k xs)

theorem selected_matches (s : Step P k) (H : Leveled) (ad : Admitted P xs) :
    s.Matches H xs (selectedAction P k H xs) :=
  tested_word H (choice_at ad s.fit)

theorem selected_reply (P : Pat) (k : ℕ) (H : Leveled) (xs : List ℕ) :
    chosen H P k xs = answerAt H P k xs (selectedAction P k H xs) := by
  rw [chosen,answerAt]
  apply List.map_congr_left
  intro i _
  rw [←image_eq,build,eval_pure]
  rfl

def Miss (s : Step P k) (H : Leveled) (xs : List ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  i ∈ ask P k ∧ w (i-s.lo) < s.level H xs (selectedAction P k H xs) (i-s.lo)

theorem boundary_failure_iff (m : xs ∈ front H P)
    (atC : s.Anchor xs c) (h : Thresholds c w)
    (l : w 0 ≤ read xs (k+1)) (cap : read xs (k+2) ≤ w (s.span+1)) :
    forward H P k xs ∉ front H (target P k) ↔
      ∃ i, IsLeast {j | s.Miss H xs w j} i ∧
        ∃ g, s.Matches H xs g ∧ s.level H xs g (i-s.lo) = w (i-s.lo) := by
  have ad := ((exact_front H).mp m).1
  have sel := s.selected_matches H ad
  constructor
  · intro bad
    obtain ⟨us,⟨g,d,rfl⟩,le,ne⟩ := (s.competitor_iff m).mp bad
    change s.Matches H xs g at d
    have diff : ∃ j ∈ ask P k, s.level H xs g (j-s.lo) <
        s.level H xs (selectedAction P k H xs) (j-s.lo) := by
      by_contra! dom
      have back : chosen H P k xs ⊑ answerAt H P k xs g := by
        rw [selected_reply]
        apply answer_le
        intro j hj
        rw [←s.level_request hj,←s.level_request hj]
        exact dom j hj
      apply ne
      exact RealizeCompletion.antisymm le back
    obtain ⟨j,hj,better⟩ := diff
    have v := (s.request_offset hj).2
    have lo := d.above ad atC h l v.le
    have ex : ∃ i, s.Miss H xs w i := ⟨j,hj,lo.trans_lt better⟩
    classical
    let i := Nat.find ex
    have first : IsLeast {j | s.Miss H xs w j} i :=
      ⟨Nat.find_spec ex, fun _ a => Nat.find_min' ex a⟩
    have ij : i ≤ j := first.2 ⟨hj,lo.trans_lt better⟩
    have low : s.level H xs g (j-s.lo) = w (j-s.lo) := by
      rcases d.at_most_next ad atC h l cap v with r|r
      · exact r
      have inc : w (j-s.lo) < w (j-s.lo+1) := h.inc (Nat.lt_succ_self (j-s.lo))
      rcases sel.at_most_next ad atC h l cap v with t|t <;> omega
    exact ⟨i,first,g,d,d.before_lower ad atC h l low (Nat.sub_le_sub_right ij _) v.le⟩
  rintro ⟨i,first,g,d,low⟩
  obtain ⟨hi,high⟩ := first.1
  have better := low.trans_lt high
  refine (s.competitor_iff m).mpr ⟨answerAt H P k xs g,⟨g,d,rfl⟩,?_,?_⟩
  · rw [selected_reply]
    apply answer_le
    intro j hj
    rw [←s.level_request hj,←s.level_request hj]
    exact d.ordered sel ad atC h l cap better (s.request_offset hi).2 (s.request_offset hj).2
  intro eq
  rw [selected_reply,answerAt,answerAt,List.map_map,List.map_map,List.map_inj_left] at eq
  exact better.ne (by rw [s.level_request hi,s.level_request hi];exact eq i hi)

theorem boundary_failure (m : xs ∈ front H P)
    (atC : s.Anchor xs c) (h : Thresholds c w)
    (l : w 0 ≤ read xs (k+1)) (cap : read xs (k+2) ≤ w (s.span+1))
    (bad : forward H P k xs ∉ front H (target P k)) :
    read xs (k+1) = w 0 ∧ read xs (k+2) = w (s.span+1) ∧
      ∃ x, Triple c x (w (s.span+1)) ∧ x < w (s.span+1) ∧ w (s.span-1) < x := by
  obtain ⟨i,first,g,r,low⟩ := (boundary_failure_iff m atC h l cap).mp bad
  obtain ⟨hi,high⟩ := first.1
  have v := (s.request_offset hi).2
  have ad := ((exact_front H).mp m).1
  have d := s.selected_matches H ad
  have u := r.before_lower ad atC h l low (Nat.zero_le _) v.le
  rw [r.level_start] at u
  have roof := le_antisymm cap ((d.overshoot ad atC h high v le_rfl).trans_eq d.level_end)
  have step := d.level_step ad atC (show s.span-1 < s.span by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s.span),d.level_end,roof] at step
  refine ⟨u,roof,_,step.1,step.2,?_⟩
  rcases (show i-s.lo ≤ s.span-1 by omega).eq_or_lt with e|lt
  · rwa [e] at high
  exact (h.inc (Nat.lt_succ_self _)).trans_le (d.overshoot ad atC h high lt (by omega))

theorem additive_boundary_failure (m : xs ∈ front H P)
    (atC : s.Anchor xs c) (l : c+2^a ≤ read xs (k+1))
    (cap : read xs (k+2) ≤ c+2^(a+s.span+1))
    (bad : forward H P k xs ∉ front H (target P k)) :
    read xs (k+1) = c+2^a ∧ read xs (k+2) = c+2^(a+s.span+1) ∧
      2^(a+s.span+1) ∣ c := by
  obtain ⟨u,v,x,tr,lt,high⟩ := boundary_failure m atC (additive_thresholds c a) l cap bad
  refine ⟨u,v,?_⟩
  have p := s.span_ge
  rw [show a+s.span+1=a+(s.span-1)+2 by omega]
  exact ((tr.gap_sharp lt high).2 (by rw [show a+(s.span-1)+2=a+(s.span+1) by omega])).2

theorem exponential_boundary_failure (m : xs ∈ front H P)
    (atC : s.Anchor xs c) (lo : 2^b ≤ c) (hi : c < 2^(b+1))
    (l : 2^(b+2^a) ≤ read xs (k+1)) (cap : read xs (k+2) ≤ 2^(b+2^(a+s.span+1)))
    (bad : forward H P k xs ∉ front H (target P k)) :
    read xs (k+1) = 2^(b+2^a) ∧ read xs (k+2) = 2^(b+2^(a+s.span+1)) ∧
      2^(a+s.span+1) ∣ b := by
  obtain ⟨u,v,x,tr,lt,high⟩ := boundary_failure m atC (exponential_thresholds lo hi a) l cap bad
  refine ⟨u,v,?_⟩
  have p := s.span_ge
  rw [show a+s.span+1=a+(s.span-1)+2 by omega]
  exact ((tr.price_sharp lt lo hi high).2
    (by rw [show a+(s.span-1)+2=a+(s.span+1) by omega])).2

end LogicUnity.CrossRepo.RealizeCompletion.Step

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.boundary_total
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.boundary_failure_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.additive_boundary_failure
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.exponential_boundary_failure
