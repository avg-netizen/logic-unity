import LogicUnity.CrossRepo.JointPinsCardinalMotion

/-!
# An excluded bit pattern for outer positions

The last two positions cannot shatter a measure-one set, except
possibly when both penultimate positions are moved together above
an earlier pin. In particular the argument excludes every section
of the rows at widths zero and one.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

namespace Traces.Width
variable {H : Set Ω} {n : ℕ} {L K : List ℕ} {x y : ℕ → Ω} {a b c d : Ω}

def Outer : ℕ → List ℕ → List ℕ → Prop
  | 0, _, _ => True
  | n+1, L, K => (∀ i < n, i ∉ L ∧ i ∉ K) ∧ (n ∈ L → n ∈ K → n = 0)

theorem zero_row (h : Mobile H) (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (l : a < b) (r : b < c)
    (u : E 0 (plug L a x) (plug K a y)) (v : E 0 (plug L c x) (plug K c y)) :
    E 0 (plug L b x) (plug K b y) := by
  by_cases m : 0 ∈ L
  · have d : E 0 (plug L b x) (plug L c x) := by
      apply (show E 0 _ _ from h.1 _ hb _ hc r).congr
      · intro i t
        obtain rfl : i = 0 := by omega
        exact (moving m).symm
      intro i t
      obtain rfl : i = 0 := by omega
      exact (moving m).symm
    by_cases k : 0 ∈ K
    · refine (E.refl (x:=plug L b x) (n:=0) (by intros;omega)).congr (fun _ _ => rfl) ?_
      intro i t
      obtain rfl : i = 0 := by omega
      exact (moving m).trans (moving k).symm
    exact (d.comp v).congr (fun _ _ => rfl) (fun _ t => fixed (by rw [Nat.eq_zero_of_le_zero t]; exact k))
  have w : E 0 (plug L b x) (plug K a y) :=
    u.congr (fun _ t => fixed (by rw [Nat.eq_zero_of_le_zero t]; exact m)) (fun _ _ => rfl)
  by_cases k : 0 ∈ K
  · apply w.comp
    apply (show E 0 _ _ from h.1 _ ha _ hb l).congr
    · intro i t
      obtain rfl : i = 0 := by omega
      exact (moving k).symm
    intro i t
    obtain rfl : i = 0 := by omega
    exact (moving k).symm
  exact w.congr (fun _ _ => rfl) (fun _ t => fixed (by rw [Nat.eq_zero_of_le_zero t]; exact k))

theorem four (h : Mobile H) (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (hd : d ∈ H)
    (l : a < b) (r : b < c) (s : c < d) (o : Outer n L K)
    (u : E n (plug L a x) (plug K a y)) (v : E n (plug L c x) (plug K c y))
    (w : E n (plug L d x) (plug K d y)) :
    E n (plug L b x) (plug K b y) := by
  cases n with
  | zero => exact zero_row h ha hb hc l r u v
  | succ n =>
    have t := between_shape l r u.shape v.shape
    obtain ⟨p,q⟩ := o
    by_cases m : n ∈ L
    · have g : n+1 ∉ L := fun z =>
        (v.shape.left n (n+1) (by omega) le_rfl).ne ((moving m).trans (moving z).symm)
      have f : n+1 ∉ K := by
        intro z
        have j := v.shape.le n (by omega)
        have e := v.shape.right n (n+1) (by omega) le_rfl
        exact (j.trans_lt e).ne ((moving m).trans (moving z).symm)
      by_cases k : n ∈ K
      · obtain rfl := q m k
        refine common_first v ((moving m).trans (moving k).symm) ?_
          ((moving m).trans (moving k).symm) ?_ ?_
        · rw [moving m,moving m]
          exact r
        · intro i z
          obtain rfl : i = 0 := by omega
          exact fixed g
        intro i z
        obtain rfl : i = 0 := by omega
        exact fixed f
      have e := transition h hb hc hd r s (fun i u => (p i u).1) t.left
        (w.shape.left n (n+1) (by omega) le_rfl)
      apply (e.comp v).congr (fun _ _ => rfl)
      intro i z
      rcases z.eq_or_lt with rfl|z
      · exact fixed f
      rcases (Nat.le_of_lt_succ z).eq_or_lt with rfl|z
      · exact fixed k
      exact fixed (p _ z).2
    have e := transition h ha hb hc l r (fun i u => (p i u).2) u.shape.right
      (v.shape.right n (n+1) (by omega) le_rfl)
    refine raise_last (u.comp e) (weak l _) (t.le _ le_rfl) ?_
    intro i z
    rcases z.eq_or_lt with rfl|z
    · exact fixed m
    exact fixed (p _ z).1

end Traces.Width

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.zero_row
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.four
