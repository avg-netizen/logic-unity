import LogicUnity.CrossRepo.RealizePairPlan

/-!
# Sharp recognition of orbit spacings for the two application squares

Take the least continuation of each known displacement until the next
prescribed point. These three functions are jointly feasible and least.
-/

namespace LogicUnity.CrossRepo.RealizePair

variable {p j k r : ℕ → ℕ}

def offset (p : ℕ → ℕ) (i : ℕ) :=
  ((Finset.range (i+1)).filter fun n => p n ≤ i).sup (delta p)

def first (p : ℕ → ℕ) (i : ℕ) := i + offset p i
def second (p : ℕ → ℕ) (i : ℕ) := if i < p 1 then i else first p i
def third (p : ℕ → ℕ) (i : ℕ) :=
  if i < p 0 then i else i + max (p 2 - p 0) (offset p i)

theorem offset_mono (p : ℕ → ℕ) : Monotone (offset p) := by
  intro i j l
  refine Finset.sup_mono ?_
  intro n hn
  simp only [Finset.mem_filter,Finset.mem_range] at hn ⊢
  omega

theorem first_mono (p : ℕ → ℕ) : StrictMono (first p) :=
  fun _ _ l => Nat.add_lt_add_of_lt_of_le l (offset_mono p l.le)

theorem second_mono (p : ℕ → ℕ) : StrictMono (second p) := by
  intro x y l
  by_cases a : x < p 1
  · have g := (first_mono p).le_apply (x:=y)
    unfold second
    split_ifs <;> omega
  rw [second,second,if_neg a,if_neg (by omega : ¬y < p 1)]
  exact first_mono p l

theorem third_mono (p : ℕ → ℕ) : StrictMono (third p) := by
  intro x y l
  by_cases a : x < p 0
  · unfold third
    split_ifs <;> omega
  rw [third,third,if_neg a,if_neg (by omega : ¬y < p 0)]
  exact Nat.add_lt_add_of_lt_of_le l (max_le_max_left _ (offset_mono p l.le))

namespace Spacing
variable (h : Spacing p)
include h

theorem base {i n : ℕ} (l : p n ≤ i) : delta p n ≤ offset p i := by
  have a : n ≤ p n := h.mono.le_apply
  exact Finset.le_sup (f:=delta p) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),l⟩)

theorem interval {n i : ℕ} (a : p n ≤ i) (b : i < p (n+1)) :
    offset p i = delta p n := by
  refine le_antisymm (Finset.sup_le fun m hm => ?_) (h.base a)
  have l := h.mono.lt_iff_lt.mp ((Finset.mem_filter.mp hm).2.trans_lt b)
  exact h.growth (Nat.le_of_lt_succ l)

theorem next (n : ℕ) : first p (p n) = p (n+1) := by
  have l : p n < p (n+1) := h.mono (Nat.lt_succ_self n)
  rw [first,h.interval le_rfl l,delta]
  omega

theorem fix {i : ℕ} (l : i < p 0) : first p i = i := by
  have b : offset p i ≤ 0 := Finset.sup_le fun n hn => by
    have e := (h.mono.monotone (Nat.zero_le n)).trans (Finset.mem_filter.mp hn).2
    exact (l.not_ge e).elim
  unfold first
  omega

theorem high {i : ℕ} (l : p 2 ≤ i) : third p i = first p i := by
  rw [third,if_neg ((h.mono.monotone (show 0 ≤ 2 by decide)).trans l).not_gt,
    max_eq_right (h.room.trans (h.base l))]
  rfl

theorem canonical : Plan p (first p) (second p) (third p) := by
  refine ⟨h.mono,first_mono _,second_mono _,third_mono _,h.next,fun _ => h.fix,
    fun _ l => if_pos l,?_,?_⟩
  · intro i
    rcases lt_or_ge i (p 0) with l|l
    · rw [h.fix l,h.fix l,second,if_pos (l.trans (h.mono (show 0 < 1 by decide)))]
    have b := (first_mono p).monotone l
    rw [h.next] at b
    exact if_neg b.not_gt
  · intro i
    rcases lt_or_ge i (p 0) with l|l
    · rw [h.fix l,second,if_pos (l.trans (h.mono (show 0 < 1 by decide))),
        third,if_pos l]
    have b := (first_mono p).monotone l
    rw [h.next] at b
    have d : second p (first p i) = first p (first p i) := if_neg b.not_gt
    rw [d,second]
    rcases lt_or_ge i (p 1) with m|m
    · have e := first_mono p m
      rw [h.next] at e
      rw [if_pos m,third,if_neg l.not_gt,first,h.interval b e,
        first,h.interval l m,delta,delta]
      change i + max (p 2 - p 0) (p 1 - p 0) = i + (p 1 - p 0) + (p 2 - p 1)
      have z := h.mono (show 1 < 2 by decide)
      have w := h.mono (show 0 < 1 by decide)
      rw [max_eq_left (by omega : p 1 - p 0 ≤ p 2 - p 0)]
      omega
    · have e := (first_mono p).monotone m
      rw [h.next] at e
      rw [if_neg m.not_gt,h.high e]

end Spacing

theorem spacing_iff (p : ℕ → ℕ) : (∃ j k r, Plan p j k r) ↔ Spacing p :=
  ⟨by rintro ⟨_,_,_,h⟩;exact h.spacing, fun h => ⟨_,_,_,h.canonical⟩⟩

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.Spacing.interval
#print axioms LogicUnity.CrossRepo.RealizePair.Spacing.canonical
#print axioms LogicUnity.CrossRepo.RealizePair.spacing_iff
