import LogicUnity.CrossRepo.RealizeCompletionDyadicFloor

/-!
# Least charts on both sides of a sharp terminal step

At equality the computed reply is below every reply over *every*
input, including incomparable inputs. For a terminal step the
entire old chart is also least, so both minimal fronts are
singletons. The reply domination alone works with arbitrary tails.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}

open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt)

variable {us vs : List ℕ} {p q : ℕ}

open RealizeTapePointwise (Triple origin origin_gap factor)
variable {i n : ℕ} {s : Step P k}

namespace Step
variable {j t : ℕ} {f : (initial H).A}

open RealizeTapePointwise (Least minimum_position)

theorem AtFloor.reply_le (h : s.AtFloor xs) (w : s.Feasible H xs us)
    (a : Admitted P ys) (v : s.Feasible H ys vs) : us ⊑ vs := by
  rw [h.reply w]
  obtain ⟨f,r,rfl⟩ := v
  rw [List.map_map]
  have d : s.Matches H ys f := r
  have aux (is' : List ℕ) (g : ∀ i ∈ is', i ∈ ask P k) :
      is'.map s.dyadic ⊑ is'.map ((initial H).act f ∘ read ys) := by
    induction is' with
    | nil => exact .nil
    | cons i is' ih =>
      obtain ⟨l,u⟩ := s.gap.2 _ (g i (by simp))
      have e := d.dyadic_lower a h.2.1 l.le u.le
      exact .cons ((Nat.le_add_left _ _).trans e) (ih fun j y => g _ (List.mem_cons_of_mem _ y))
  exact aux _ fun _ x => x

theorem AtFloor.down (h : s.AtFloor xs) (a : Admitted P ys) (l : ys ⊑ xs) : s.AtFloor ys := by
  have v := s.fit
  exact ⟨a,h.2.1,((pointwise_iff l.length_eq).mp l (k+2) (by rw [a.length];omega)).trans h.2.2⟩

theorem AtFloor.reverse (m : zs ∈ front H (target P k)) (h : s.AtFloor (project P k zs)) :
    project P k zs ∈ front H P := by
  have e := s.escape_of_minimal m
  refine (exact_front H).mpr ⟨h.1,?_⟩
  intro ys a l
  have w := s.chosen_ok H a
  exact Classical.byContradiction fun ne =>
    e.2 _ a l ne _ w ((h.down a l).reply_le w h.1 e.1)

theorem AtFloor.preserves (h : s.AtFloor xs) (m : xs ∈ front H P) :
    forward H P k xs ∈ front H (target P k) := by
  exact (s.preservation_iff m).mpr fun _ d _ =>
    (h.reply d).trans (h.reply (s.chosen_ok H h.1)).symm

theorem AtFloor.least (h : s.AtFloor xs) (H : Leveled) (v : P.length = k+1) :
    Least P xs := by
  refine ⟨h.1,fun ys a => (pointwise_iff (h.1.length.trans a.length.symm)).mpr ?_⟩
  intro i b
  have d := h.1.length
  have e := a.length
  rcases Nat.eq_zero_or_pos i with rfl|t
  · rw [(h.ends H).1]
    exact Nat.zero_le _
  rcases (show i = k+2 ∨ i ≤ k+1 by omega) with rfl|u
  · rw [(h.ends H).2]
    exact (Nat.le_add_left _ _).trans (s.roof_floor H a h.2.1)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
  rw [h.earlier H (by omega : i ≤ k)]
  exact (Nat.le_add_left _ _).trans (minimum_position a (by omega))

theorem AtFloor.lift_least (h : s.AtFloor xs) (H : Leveled) (d : Least P xs) :
    Least (target P k) (forward H P k xs) := by
  have f := s.forward_ok H h.1
  refine ⟨f,fun zs a => ?_⟩
  rw [s.compare f.length a.length,s.old H h.1,s.new H h.1]
  have u := s.projected H a
  exact ⟨d.2 _ u,h.reply_le (s.chosen_ok H h.1) u (s.observed H a)⟩

theorem AtFloor.verdict (h : s.AtFloor xs) (H : Leveled) (v : P.length = k+1) :
    Least P xs ∧ Least (target P k) (forward H P k xs) ∧
    (∀ ys ∈ front H P, forward H P k ys ∈ front H (target P k)) ∧ Descends H P k := by
  have l := h.least H v
  have b := h.lift_least H l
  refine ⟨l,b,?_,?_⟩
  · intro ys m
    have w := (exact_front H).mp m
    rw [← w.2 _ l.1 (l.2 _ w.1)] at m ⊢
    exact h.preserves m
  intro zs m
  have q := (exact_front H).mp m
  rw [←q.2 _ b.1 (b.2 _ q.1),s.old H h.1]
  exact (exact_front H).mpr ⟨h.1,fun _ a z => antisymm z (l.2 _ a)⟩

end Step
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.AtFloor.reverse
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.AtFloor.verdict
