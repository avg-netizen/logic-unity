import LogicUnity.CrossRepo.RealizeCompletionRaisedFront

/-!
# Exactly one least outcome on a raised input

The ideal vector is feasible and below every vector at every input.
Thus the two fronts are singletons. F on these tapes asks whether
the original solver actually gives this ideal vector.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison hiding index
open RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}


open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt read_prefix read_attach read_end last_attach take_admitted
  tower tower_lt Triple doubled doubled_valid doubled_length powers powers_last
  base_valid base_sharp attach attach_iff attach_valid attach_length)
open RawCompletionPrefix (inserted_prefix)

namespace Raised
variable {Q : Pat} {i j m n b e p y q d N : ℕ} {r : Row × ℕ}

open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeRowSolver (witness)
open RealizeTapePointwise (jump_tower triple_iff pow_lt pow_le full_growth jump_pow Least)
open DyadicTests (admitted_snoc values values_min values_size values_pow last_values
  beginTape begin_length mark_eq)

variable {F : ℕ → ℕ} {L : List ℕ}


open RealizeTapePointwise (Scale minimum_position zero_gap geometric_iff)
open DyadicRows (Band scaling addr entries entries_read entries_zero last_entries
  initialRows prefix_size Picks prev index row tape)
open ReverseExample (stretch)
variable {f g : (initial H).A}

variable {us vs : List ℕ}
variable (s : Step (whole q d n L) (index q d))

theorem Range.at_row (h : Range q d n) (v : index q d < (whole q d n L).length) :
    (whole q d n L)[index q d] = row q d := by
  have b : index q d < (tape q d L).length := by rw [h.toFrame.size];omega
  exact ((List.prefix_append (tape q d L) [post q d n]).getElem b).symm.trans (h.toFrame.row_at b)

theorem Range.step (h : Range q d n) (H : Leveled) (p : Picks d L) (z : L ≠ []) :
    Step (whole q d n L) (index q d) :=
  (h.toFrame.active p z).on_extension (List.prefix_append ..) (h.admitted H L).valid

theorem Range.row_map (h : Range q d n) :
    (row q d).1.map (read (input q d n)) = pins q d n := by
  simp only [row,List.map_cons,List.map_nil,h.endpt,h.get (show q ≤ index q d by unfold index;omega),
    h.get (show q+1 ≤ index q d by unfold index;omega),show addr q d = q+d+1 from rfl,
    h.get (show q+d ≤ index q d by unfold index;omega),h.get le_rfl]
  rfl

theorem Range.matches (h : Range q d n) :
    s.Matches H (input q d n) f ↔ Holds H q d n f := by
  rw [Step.Matches,h.at_row,h.row_map]
  rfl

theorem Range.pos (h : Range q d n) : ¬ s.starts := by
  rw [Step.starts,h.at_row]
  change q+1 ≠ 0
  omega

theorem Range.low (h : Range q d n) : s.lo = q+2 := by rw [Step.lo,h.at_row];rfl
theorem Range.high (h : Range q d n) : s.hi = addr q d := by rw [Step.hi,h.at_row];rfl

include s in
theorem Range.request_offset (h : Range q d n)
    (b : i ∈ ask (whole q d n L) (index q d)) :
    ∃ j, 2 ≤ j ∧ j < d ∧ i = addr q j := by
  have t : s.lo < i ∧ i < s.hi := s.gap.2 _ b
  rw [h.low s,h.high s] at t
  unfold addr at *
  exact ⟨i-(q+1),by omega,by omega,by omega⟩

theorem Range.ideal_at (h : Range q d n) (v : 2 ≤ i) :
    s.dyadic (addr q i) = 2^(q+d+i) := by
  rw [Step.dyadic,h.low s]
  unfold index addr
  congr 1
  omega

theorem Range.ideal (h : Range q d n) (H : Leveled) :
    s.Feasible H (input q d n) ((ask (whole q d n L) (index q d)).map s.dyadic) := by
  obtain ⟨f,a,t⟩ := h.toFrame.supply H h.bottom
  refine ⟨f,(h.matches s).mpr a,?_⟩
  rw [List.map_map]
  apply List.map_congr_left
  intro i b
  obtain ⟨j,v,u,rfl⟩ := h.request_offset s b
  rw [Function.comp_apply,h.ideal_at s v,addr,h.get (by unfold index;omega)]
  exact t _ u

theorem Range.below (h : Range q d n) (a : Admitted (whole q d n L) xs)
    (w : s.Feasible H xs vs) :
    (ask (whole q d n L) (index q d)).map s.dyadic ⊑ vs := by
  obtain ⟨f,c,rfl⟩ := w
  have match_f : s.Matches H xs f := c
  rw [List.map_map]
  have aux (is' : List ℕ) (g : ∀ i ∈ is', i ∈ ask (whole q d n L) (index q d)) :
      is'.map s.dyadic ⊑ is'.map ((initial H).act f ∘ read xs) := by
    induction is' with
    | nil => exact .nil
    | cons i is' ih =>
      obtain ⟨l,u⟩ := s.gap.2 _ (g i (by simp))
      have e := match_f.dyadic_lower a (h.pos s) l.le u.le
      exact .cons ((Nat.le_add_left _ _).trans e) (ih fun j y => g _ (List.mem_cons_of_mem _ y))
  exact aux _ fun _ x => x

theorem Range.least_target (h : Range q d n) (H : Leveled) :
    Least (target (whole q d n L) (index q d))
      (splice (whole q d n L) (index q d) (input q d n)
        ((ask (whole q d n L) (index q d)).map s.dyadic)) := by
  have m := h.least H L
  have f := h.ideal s H
  have a := s.lift m.1 f
  refine ⟨a,fun ys b => ?_⟩
  rw [s.compare a.length b.length,s.project_splice m.1.length,s.replies_splice _ f.len]
  have u := s.projected H b
  exact ⟨m.2 _ u,h.below s u (s.observed H b)⟩

include s in
theorem Range.reverse (h : Range q d n) (H : Leveled) :
    Descends H (whole q d n L) (index q d) := by
  intro ys m
  have a := (exact_front H).mp m
  have r := h.least_target s H
  rw [←a.2 _ r.1 (r.2 _ a.1),s.project_splice (h.admitted H L).length]
  exact h.front H L

theorem Range.test (h : Range q d n) (H : Leveled) :
    forward H (whole q d n L) (index q d) (input q d n) ∈
      RoadmapFront.front H (target (whole q d n L) (index q d)) ↔
    chosen H (whole q d n L) (index q d) (input q d n) =
      (ask (whole q d n L) (index q d)).map s.dyadic := by
  have m := h.front H L
  have a := h.admitted H L
  rw [s.preservation_iff m]
  constructor
  · intro c
    exact (c _ (h.ideal s H) (h.below s a (s.chosen_ok H a))).symm
  intro e vs w g
  rw [e] at g ⊢
  exact antisymm g (h.below s a w)

end Raised
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.least_target
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.test
