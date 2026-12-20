import LogicUnity.CrossRepo.JointPinsCardinalWidths

/-!
# Moving a common variable through a fixed tuple

All positions before the final two are fixed here. Three consecutive
values come from a measure-one set. The last value supplies room
for an actual row between the first two tuples.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

namespace Traces.Width
variable {H : Set Ω} {n : ℕ} {L K : List ℕ} {x y : ℕ → Ω} {a b c d : Ω}

theorem fixed {i : ℕ} (m : i ∉ L) : plug L a x i = plug L b x i := by
  simp only [plug,m,if_false]

theorem moving {i : ℕ} (m : i ∈ L) : plug L a x i = a := if_pos m

theorem weak (l : a < b) (i : ℕ) : plug L a x i ≤ plug L b x i := by
  by_cases t : i ∈ L
  · exact (moving t).trans_le (l.le.trans_eq (moving t).symm)
  exact (fixed t).le

theorem between_shape (l : a < b) (r : b < c)
    (u : Shape n (plug L a x) (plug K a y))
    (v : Shape n (plug L c x) (plug K c y)) :
    Shape n (plug L b x) (plug K b y) := by
  have inc (J : List ℕ) (z : ℕ → Ω) (i j : ℕ)
      (p : plug J a z i < plug J a z j) (q : plug J c z i < plug J c z j) :
      plug J b z i < plug J b z j := by
    by_cases w : i ∈ J
    · exact lt_of_le_of_lt (weak r i) (q.trans_eq (fixed (fun g =>
        p.ne ((moving w).trans (moving g).symm))))
    exact lt_of_eq_of_lt (fixed w) (p.trans_le (weak l j))
  refine ⟨fun i j h t => inc _ _ _ _ (u.left _ _ h t) (v.left _ _ h t),
    fun i j h t => inc _ _ _ _ (u.right _ _ h t) (v.right _ _ h t),?_⟩
  intro i t
  by_cases m : i ∈ L
  · by_cases k : i ∈ K
    · exact ((moving m).trans (moving k).symm).le
    exact (weak r i).trans ((v.le i t).trans_eq (fixed k))
  exact (fixed m).trans_le ((u.le i t).trans (weak l i))

theorem transition (h : Mobile H) (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (l : a < b) (r : b < c) (low : ∀ i < n, i ∉ L)
    (inc : ∀ i j, i < j → j ≤ n+1 → plug L a x i < plug L a x j)
    (endpt : plug L c x n < plug L c x (n+1)) :
    E (n+1) (plug L a x) (plug L b x) := by
  by_cases p : n ∈ L
  · have q : n+1 ∉ L := fun m => endpt.ne ((moving p).trans (moving m).symm)
    refine penultimate h _ _ inc (fun i t => fixed (low i t)) (fixed q) ?_ ?_ ?_ hc ?_ ?_
    · rwa [moving p]
    · rwa [moving p]
    · rw [moving p,moving p]
      exact l
    · rw [moving p]
      exact r
    exact ((moving p).symm.trans_lt endpt).le.trans_eq (fixed q)
  have eq (i : ℕ) (t : i < n+1) : plug L a x i = plug L b x i := by
    rcases (Nat.le_of_lt_succ t).eq_or_lt with rfl|t
    · exact fixed p
    exact fixed (low _ t)
  by_cases m : n+1 ∈ L
  · have w : Reach (plug L a x (n+1)) (plug L b x (n+1)) := by
      rw [moving m,moving m]
      exact h.1 _ ha _ hb l
    apply ((E.refl inc).lift w).congr (fun _ _ => rfl)
    intro i t
    rcases t.eq_or_lt with rfl|t
    · exact Function.update_self _ _ _
    exact (Function.update_of_ne t.ne _ _).trans (eq i t)
  apply (E.refl inc).congr (fun _ _ => rfl)
  intro i t
  rcases t.eq_or_lt with rfl|t
  · exact fixed m
  exact eq i t

theorem raise_last (r : E (n+1) x y) {z : ℕ → Ω}
    (l : x (n+1) ≤ z (n+1)) (q : z (n+1) ≤ y (n+1))
    (e : ∀ i ≤ n, x i = z i) : E (n+1) z y := by
  have w := r.weaken l q le_rfl (fun i t => r.shape.right _ _ t le_rfl) (.inl (by omega))
  refine w.congr ?_ (fun i _ => congrFun (Function.update_eq_self _ _) i)
  intro i t
  rcases t.eq_or_lt with rfl|t
  · exact Function.update_self _ _ _
  exact (Function.update_of_ne t.ne _ _).trans (e i (Nat.le_of_lt_succ t))

end Traces.Width

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.between_shape
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.transition
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.raise_last
