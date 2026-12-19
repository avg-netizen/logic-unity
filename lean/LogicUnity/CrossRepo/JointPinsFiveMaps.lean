import LogicUnity.CrossRepo.JointPinsFivePlan

/-!
# The sixth identity and the least possible orbit

On blocks one and two the translated map has the displacement
forced by the first translated equation. Outside these blocks use the
least continuation allowed by the two required displacements.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open RealizePair
namespace Five
variable {p a b c t u : ℕ → ℕ}

def fourth (p : ℕ → ℕ) (i : ℕ) := if i < p 2 then i else first p i

def fifth (p : ℕ → ℕ) (i : ℕ) :=
  if i < p 1 then i else i + max (p 3-p 1) (offset p i)

theorem fourth_mono (p : ℕ → ℕ) : StrictMono (fourth p) := by
  intro x y l
  have t := (first_mono p).le_apply (x:=y)
  have w := first_mono p l
  unfold fourth
  split_ifs <;> omega

theorem fifth_mono (p : ℕ → ℕ) : StrictMono (fifth p) := by
  intro x y l
  by_cases a : x < p 1
  · unfold fifth
    split_ifs <;> omega
  rw [fifth,fifth,if_neg a,if_neg (by omega : ¬y < p 1)]
  exact Nat.add_lt_add_of_lt_of_le l (max_le_max_left _ (offset_mono p l.le))

namespace Wide
variable (w : Wide p)
include w

theorem mid {i : ℕ} (a : p 1 ≤ i) (b : i < p 3) : fifth p i = i+(p 3-p 1) := by
  have d := w.mono (show 1 < 2 by decide)
  have g := w.mono (show 2 < 3 by decide)
  rw [fifth,if_neg a.not_gt]
  congr 1
  apply max_eq_left
  rcases lt_or_ge i (p 2) with e|e
  · rw [w.interval a e]
    simp only [delta,Nat.reduceAdd]
    omega
  rw [w.interval e b]
  simp only [delta,Nat.reduceAdd]
  omega

theorem high5 {i : ℕ} (a : p 3 ≤ i) : fifth p i = first p i := by
  rw [fifth,if_neg ((w.mono.monotone (by decide : 1 ≤ 3)).trans a).not_gt,
    max_eq_right (w.more.trans (w.base a))]
  rfl

theorem band {i n : ℕ} (a : p n ≤ i) (b : i < p (n+1)) :
    p (n+1) ≤ first p i ∧ first p i < p (n+2) := by
  have c := (first_mono p).monotone a
  have d := first_mono p b
  rw [w.next] at c d
  exact ⟨c,d⟩

theorem tj (i : ℕ) : fourth p (first p i) = first p (second p i) := by
  rcases lt_or_ge i (p 1) with a|a
  · have b := first_mono p a
    rw [w.next] at b
    rw [second,if_pos a,fourth,if_pos b]
  have b := (first_mono p).monotone a
  rw [w.next] at b
  rw [second,if_neg a.not_gt,fourth,if_neg b.not_gt]

theorem tk (i : ℕ) : fourth p (second p i) = second p (second p i) := by
  rcases lt_or_ge i (p 1) with a|a
  · have b := a.trans (w.mono (show 1 < 2 by decide))
    simp only [second,if_pos a,fourth,if_pos b]
  have b := (first_mono p).monotone a
  rw [w.next] at b
  have c := (w.mono.monotone (by decide : 1 ≤ 2)).trans b
  simp only [second,if_neg a.not_gt,if_neg c.not_gt,fourth,if_neg b.not_gt]

theorem uj (i : ℕ) : fifth p (first p i) = first p (third p i) := by
  rcases lt_or_ge i (p 0) with l|l
  · rw [w.fix l,w.canonical.fixR i l,w.fix l,fifth,if_pos (l.trans (w.mono (by decide : 0 < 1)))]
  rcases lt_or_ge i (p 2) with a|a
  · have g := (first_mono p).monotone l
    have h := first_mono p a
    have e := (third_mono p).monotone l
    have f := third_mono p a
    rw [w.next] at g h
    rw [w.canonical.r_zero] at e
    rw [w.canonical.r_succ 0] at f
    rw [w.mid g h,first,first,w.interval e f,lower_third w.toSpacing l a]
    have z := w.mono (show 0 < 1 by decide)
    have d := w.mono (show 1 < 2 by decide)
    have m := w.mono (show 2 < 3 by decide)
    have t := w.start
    rcases lt_or_ge i (p 1) with b|b
    · rw [w.interval l b]
      simp only [delta,Nat.reduceAdd] at t ⊢
      omega
    rw [w.interval b a]
    simp only [delta,Nat.reduceAdd] at t ⊢
    omega
  have b := (first_mono p).monotone a
  rw [w.next] at b
  rw [w.high5 b,w.high a]

theorem ut (i : ℕ) : fifth p (fourth p i) = fourth p (second p i) := by
  have d := w.mono (show 1 < 2 by decide)
  have g := w.mono (show 2 < 3 by decide)
  rcases lt_or_ge i (p 1) with l|l
  · simp only [fourth,second,fifth,if_pos l,if_pos (l.trans d)]
  rw [second,if_neg l.not_gt,w.tj]
  rcases lt_or_ge i (p 2) with b|b
  · obtain ⟨a,c⟩ := w.band l b
    rw [fourth,if_pos b,w.mid l (b.trans g),second,if_neg l.not_gt,first,w.interval a c,
      first,w.interval l b]
    simp only [delta,Nat.reduceAdd]
    omega
  have e := (first_mono p).monotone b
  rw [w.next] at e
  rw [fourth,if_neg b.not_gt,w.high5 e,second,if_neg l.not_gt]

theorem system : System p (first p) (second p) (third p) (fourth p) (fifth p) :=
  ⟨w.canonical,fourth_mono _,fifth_mono _,fun _ h => if_pos h,fun _ h => if_pos h,
    w.tj,w.tk,w.uj,w.ut⟩

end Wide

theorem exact (p : ℕ → ℕ) :
    (∃ t u, System p (first p) (second p) (third p) t u) ↔ Wide p :=
  ⟨by rintro ⟨_,_,h⟩; exact necessary h,fun w => ⟨_,_,w.system⟩⟩

theorem minimal : IsLeast {p | ∃ a b c t u, System p a b c t u} least := by
  refine ⟨⟨_,_,_,_,_,wide.system⟩,?_⟩
  rintro _ ⟨_,_,_,_,_,h⟩
  exact h.least_le

end Five

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Five.Wide.system
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Five.exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Five.minimal
