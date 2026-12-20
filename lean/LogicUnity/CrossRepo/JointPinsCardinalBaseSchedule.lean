import LogicUnity.CrossRepo.JointPinsCardinalBaseColumns

/-!
# Critical points and composition at arbitrary sequences

The extension fixes both the segment below the first chosen point
and every upper bound for the sequence. The first moved point is
the first moved member of the sequence itself.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

open ImageMover
variable {D : Set Ω} {p q : ℕ → ℕ} {t : ℕ → Ω} {x y : Ω} {i j : ℕ}

namespace Columns
variable (B : Tails Ω)
variable (w : Good {z | Closed B z} t)
include w

theorem same (a : In t x i) (u : p i = i) : move B t p x = x := by
  rw [at_in B w.1 p a,u,offset B a]

theorem increases (m : StrictMono p) (x : Ω) : x ≤ move B t p x := by
  by_cases v : ∃ i, In t x i
  · obtain ⟨i,a⟩ := v
    rcases (m.le_apply (x:=i)).eq_or_lt with e|e
    · exact (same B w a e.symm).ge
    exact (above w.1 a (inside B w m a) e).le
  exact (out B p v).ge

theorem mono (m : StrictMono p) : StrictMono (move B t p) := by
  intro x y l
  by_cases v : ∃ i, In t x i
  · obtain ⟨i,a⟩ := v
    by_cases r : ∃ j, In t y j
    · obtain ⟨j,h⟩ := r
      have g := w.1.lt_iff_lt.mp (a.1.trans_lt (l.trans h.2))
      rcases (Nat.le_of_lt_succ g).eq_or_lt with rfl|d
      · rw [at_in B w.1 p a,at_in B w.1 p h]
        exact strict B _ ((B _).symm.strictMono
          (show (⟨x,a.1⟩ : Set.Ici (t i)) < ⟨y,h.1⟩ from l))
      exact above w.1 (inside B w m a) (inside B w m h) (m d)
    have e (k : ℕ) : t k ≤ y := by
      induction k with
      | zero => exact (w.1.monotone (Nat.zero_le _)).trans (a.1.trans l.le)
      | succ k ih => exact le_of_not_gt fun h => r ⟨k,ih,h⟩
    exact (inside B w m a).2.trans_le ((e _).trans (increases B w m _))
  exact (out B p v).trans_lt (l.trans_le (increases B w m _))

theorem fixed (u : ∀ j < i, p j = j) (x) (l : x < t i) : move B t p x = x := by
  by_cases v : ∃ j, In t x j
  · obtain ⟨k,a⟩ := v
    exact same B w a (u _ (w.1.lt_iff_lt.mp (a.1.trans_lt l)))
  exact out B _ v

theorem one : move B t id = id := by
  funext x
  by_cases v : ∃ i, In t x i
  · obtain ⟨i,a⟩ := v
    exact same B w a rfl
  exact out B id v

omit w in
theorem pad (h : D ∈ M.U) :
    ∃ S ∈ M.U, ∀ t, Good S t → ∀ p, Blocks p → ∃ u, Good D u ∧ u ∘ p = t := by
  choose g m l using M.above h
  have v : {z | Blocks.ClosedAt g z} ∈ M.U := M.diag _ (fun _ => M.tail _)
  refine ⟨_,M.U.inter_mem h v,fun t w p b => ⟨Blocks.fill p g t,⟨?_,?_⟩,b.project _ _⟩⟩
  · intro i j k
    exact b.good_fill l (n:=j+1) (fun i _ => (w.2 i).2) (fun _ _ d _ => w.1 d)
      _ _ k (Nat.lt_succ_self _)
  intro i
  unfold Blocks.fill
  cases Blocks.col p i with
  | zero => exact (w.2 _).1
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact m _

end Columns
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.increases
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Columns.pad
