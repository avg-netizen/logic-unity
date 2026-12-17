import LogicUnity.CrossRepo.JointPinsChart
import LogicUnity.CrossRepo.ReflectionCompletion

/-! Completion against the canonical joint-pin relation.

Qi's completion asks, for a row of `2l+1` points with step `l ≥ 2` and a point `u` just below the
middle entry, for a point just below the last one.  A relation in which roofs may be lowered has rows
whose last two points are next to each other, so no answer exists.  Hence no system with completion
contains all rows of `E`.  The part of a request that does not mention the roof can be answered. -/
namespace LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.ReflectionCompletion (ImageSys)
open LogicUnity.CrossRepo.SubtleReflection (HomogFor)

variable {Ω : Type*} [LinearOrder Ω]

/-- No completion at a row whose last two points are next to each other. -/
theorem no_image (S : ImageSys Ω) {xs : List Ω} {l : ℕ} {u e c : Ω} (f : S.Fact xs l)
    (len : xs.length = 2 * l + 1) (l2 : 2 ≤ l)
    (hu : (∀ x ∈ xs.take l, x < u) ∧ ∀ x ∈ xs.drop l, u < x)
    (he : e ∈ xs.dropLast) (hc : c ∈ xs.drop (2 * l)) (ec : e ⋖ c) : False := by
  obtain ⟨ys, ly, -, mem, -⟩ := S.image xs l [u] f len l2 (by simp) (by simp) (by simpa using hu)
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (by simpa using ly)
  obtain ⟨a, b⟩ := mem y (by simp)
  exact ec.2 (a e he) (b c hc)

variable [WellFoundedLT Ω]

/-- **The canonical relation is not contained in any system with completion**, once there is a chart
with six points. -/
theorem no_completion [NoMaxOrder Ω] {X : ℕ → Ω} (H : HomogFor types 5 X) :
    ¬ ∃ S : ImageSys Ω, ∀ xs l, Act xs l → S.Fact xs l := by
  rintro ⟨S, hS⟩
  have lt (i j) (ij : i < j) (hj : j ≤ 5) : X i < X j := H.1 i j ij hj
  obtain ⟨s, hs, m⟩ := wellFounded_lt.has_min {y | X 4 < y} (exists_gt (X 4))
  have cov : X 4 ⋖ s := ⟨hs, fun z a b => m z a b⟩
  have s5 : s ≤ X 5 := not_lt.mp (m (X 5) (lt 4 5 (by omega) le_rfl))
  let I : ℕ → ℕ := fun i => if i = 0 then 0 else if i = 1 then 1 else 3
  let J : ℕ → ℕ := fun i => if i = 0 then 3 else if i = 1 then 4 else 5
  have row : E 2 (X ∘ I) (X ∘ J) := chart H
    (by intro i j ij j2; simp only [I]; split_ifs <;> omega)
    (by intro i j ij j2; simp only [J]; split_ifs <;> omega)
    (by intro i i2; simp only [I, J]; split_ifs <;> omega) (by simp [J])
  have low := row.weaken (e := X 3) (c := s) (by simp [I]) ((lt 3 4 (by omega) (by omega)).trans hs).le
    (by simpa [J] using s5) (by
      intro i i2
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simpa [J] using (lt 3 4 (by omega) (by omega)).trans hs
      · simpa [J] using hs) (.inl (by omega))
  have act : Act [X 0, X 1, X 3, X 4, s] 2 := by
    refine ⟨by omega, 2, fun i => [X 0, X 1, X 3, X 4, s].getD i s, by simp [List.range_succ], ?_⟩
    refine low.congr (fun i hi => ?_) fun i hi => ?_
    all_goals
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      all_goals simp [I, J]
  refine no_image S (u := X 2) (e := X 4) (c := s) (hS _ _ act) (by simp) le_rfl ?_ (by simp)
    (by simp) cov
  simp only [List.take, List.drop, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨by rintro x (rfl | rfl) <;> exact lt _ _ (by omega) (by omega),
    by rintro x (rfl | rfl | rfl)
       exacts [lt 2 3 (by omega) (by omega), lt 2 4 (by omega) (by omega),
         (lt 2 4 (by omega) (by omega)).trans hs]⟩

/-- **The first part of a request is always answered**: for `u` between the last two lower entries,
the next point `w` after `y (n-1)` matches `u`. -/
theorem first_answer {n : ℕ} {x y : ℕ → Ω} (h : E (n + 1) x y) {u w : Ω} (xu : x n < u)
    (uw : u ≤ w) (cov : y n ⋖ w) :
    E (n + 1) (Function.update x (n + 1) u) (Function.update y (n + 1) w) := by
  classical
  have xo (i) (hi : i ≤ n) : Function.update x (n + 1) u i = x i :=
    Function.update_of_ne (by omega) _ _
  have yo (i) (hi : i ≤ n) : Function.update y (n + 1) w i = y i :=
    Function.update_of_ne (by omega) _ _
  have xl (i) (hi : i ≤ n) : x i ≤ x n := by
    rcases hi.eq_or_lt with rfl | l
    exacts [le_rfl, (h.shape.left i n l (by omega)).le]
  have yl (i) (hi : i ≤ n) : y i ≤ y n := by
    rcases hi.eq_or_lt with rfl | l
    exacts [le_rfl, (h.shape.right i n l (by omega)).le]
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i j ij jn
    rw [xo i (by omega)]
    by_cases c : j = n + 1
    · subst c; rw [Function.update_self]; exact (xl i (by omega)).trans_lt xu
    · rw [xo j (by omega)]; exact h.shape.left i j ij jn
  · intro i j ij jn
    rw [yo i (by omega)]
    by_cases c : j = n + 1
    · subst c; rw [Function.update_self]; exact (yl i (by omega)).trans_lt cov.lt
    · rw [yo j (by omega)]; exact h.shape.right i j ij jn
  · intro i hi
    by_cases c : i = n + 1
    · subst c; simpa using uw
    · rw [xo i (by omega), yo i (by omega)]; exact h.shape.le i hi
  rw [Function.update_self] at low
  have le (p) (hp : p ∈ insert (y n) F) : p ≤ y n := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    exacts [le_rfl, cov.le_of_lt (low p hp)]
  obtain ⟨f, r⟩ := h.respond (insert (y n) F) fun p hp =>
    (le p hp).trans_lt (h.shape.right n (n + 1) (by omega) le_rfl)
  have sub (p) (hp : p ∈ F) : p ∈ insert (y n) F := Finset.mem_insert_of_mem hp
  refine ⟨f, fun p hp q hq => r.mono p (sub p hp) q (sub q hq), fun p hp l => ?_, fun i hi hy => ?_,
    fun p hp => ?_, fun m a b old inF =>
      r.keep m a b old fun i hi => ⟨sub _ (inF i hi).1, sub _ (inF i hi).2⟩⟩
  · rw [xo 0 (by omega)] at l; exact r.fix p (sub p hp) l
  · by_cases c : i = n + 1
    · subst c; rw [Function.update_self] at hy; exact absurd (low _ hy) (lt_irrefl _)
    · rw [yo i (by omega)] at hy ⊢; rw [xo i (by omega)]; exact r.pin i hi (sub _ hy)
  · rw [Function.update_self]
    have top : f (y n) = x n := r.pin n (by omega) (by simp)
    refine lt_of_le_of_lt ?_ xu
    rcases (le p (sub p hp)).eq_or_lt with rfl | l
    · exact top.le
    · exact ((r.mono p (sub p hp) _ (by simp) l).trans_eq top).le

end LogicUnity.CrossRepo.JointPins

#print axioms LogicUnity.CrossRepo.JointPins.no_completion
#print axioms LogicUnity.CrossRepo.JointPins.first_answer
