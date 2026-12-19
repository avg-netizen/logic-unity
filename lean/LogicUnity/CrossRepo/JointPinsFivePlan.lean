import LogicUnity.CrossRepo.JointPinsBlockEquation

/-!
# Necessary spacing for six composition identities

The translated third map sends p(1) to p(3) and p(3) to p(4).
For the canonical least first three maps there is a second constraint.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open RealizePair
namespace Five
variable {p a b c t u : ℕ → ℕ}

structure System (p a b c t u : ℕ → ℕ) : Prop extends Plan p a b c where
  mt : StrictMono t
  mu : StrictMono u
  beforeT : ∀ i < p 2, t i = i
  beforeU : ∀ i < p 1, u i = i
  tj : ∀ i, t (a i) = a (b i)
  tk : ∀ i, t (b i) = b (b i)
  uj : ∀ i, u (a i) = a (c i)
  ut : ∀ i, u (t i) = t (b i)

structure Wide (p : ℕ → ℕ) : Prop extends Spacing p where
  start : delta p 0 = delta p 1
  more : p 3 - p 1 ≤ delta p 3

namespace System
variable (h : System p a b c t u)
include h

theorem u_one : u (p 1) = p 3 := by rw [←h.next 0,h.uj,h.r_zero,h.next]

theorem u_three : u (p 3) = p 4 := by rw [←h.next 2,h.uj,h.r_succ 0,h.next]

theorem more : p 3 - p 1 ≤ delta p 3 := by
  have l := stretch h.mu (h.mono (show 1 < 3 by decide)).le
  rw [h.u_one,h.u_three] at l
  exact l

theorem u_two : p 2 - p 1 ≤ a (c (p 1)) - p 3 := by
  have l := stretch h.mu (h.mono (show 1 < 2 by decide)).le
  rw [h.u_one,←h.next 1,h.uj,h.next] at l
  exact l

end System

theorem lower_third (h : Spacing p) {i : ℕ} (l : p 0 ≤ i) (u : i < p 2) :
    third p i = i + (p 2-p 0) := by
  have z := h.mono (show 0 < 1 by decide)
  have d := h.mono (show 1 < 2 by decide)
  rw [third,if_neg l.not_gt]
  congr 1
  apply max_eq_left
  rcases lt_or_ge i (p 1) with e|e
  · rw [h.interval l e]
    simp only [delta,Nat.reduceAdd]
    omega
  rw [h.interval e u]
  simp only [delta,Nat.reduceAdd]
  omega

theorem necessary (h : System p (first p) (second p) (third p) t u) : Wide p := by
  have z := h.mono (show 0 < 1 by decide)
  have d := h.mono (show 1 < 2 by decide)
  have g := h.mono (show 2 < 3 by decide)
  have v := h.u_two
  rw [first,h.spacing.interval h.gap.1.le h.gap.2,lower_third h.spacing z.le d] at v
  refine ⟨h.spacing,le_antisymm (h.spacing.growth (by decide)) ?_,h.more⟩
  simp only [delta,Nat.reduceAdd] at v ⊢
  omega

def least : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n+3 => 3*n+4

theorem wide : Wide least := by
  refine ⟨⟨strictMono_nat_of_lt_succ ?_,monotone_nat_of_le_succ ?_,by decide⟩,by decide,by decide⟩
  · rintro (_|_|_|n) <;> simp [least]
  · rintro (_|_|_|n) <;> simp [delta,least]
    omega

theorem System.least_le (h : System p a b c t u) : least ≤ p := by
  rintro (_|_|_|n)
  · exact Nat.zero_le _
  · exact h.mono.le_apply
  · exact h.mono.le_apply
  have e := h.mono (show 1 < 2 by decide)
  have u := h.spacing.room
  have b := h.mono (show 0 < 1 by decide)
  have v := h.more
  simp only [delta,Nat.reduceAdd] at u v
  change 3*n+4 ≤ p (n+3)
  induction n with
  | zero => change 4 ≤ p 3; omega
  | succ n ih =>
    have l : 3 ≤ p (n+3+1) - p (n+3) :=
      le_trans (show 3 ≤ delta p 3 by simp only [delta,Nat.reduceAdd];omega) (h.spacing.growth (by omega : 3 ≤ n+3))
    rw [show n.succ + 3 = n+3+1 by omega]
    exact le_trans (show 3*n.succ+4 ≤ 3*n+4+3 by omega)
      ((Nat.add_le_add_right ih 3).trans ((Nat.le_sub_iff_add_le' (h.mono.monotone (by omega : n+3 ≤ n+3+1))).mp l))

end Five

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Five.System.more
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Five.necessary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Five.wide
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Five.System.least_le
