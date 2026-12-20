import LogicUnity.CrossRepo.JointPinsCardinalSharp
import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-!
# Simultaneous club conditions up to the full order threshold

An index can specify a different club at each input. At every step
choose a common bound modulo the measure for the next points in all
these clubs. Countable completeness lets the next-point comparisons
hold throughout the sequence for each given index. Its pointwise
supremum then belongs to the prescribed club almost everywhere.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
local notation "D" => Set.Iio (s 1)
variable {α : Type u}

include M in
theorem omega_sup (x : ℕ → Ω) : ∃ y, IsLUB (Set.range x) y := by
  obtain ⟨b,t⟩ := M.U.nonempty_of_mem (M.countable (fun n => Set.Ioi (x n)) (fun _ => M.tail _))
  have h : BddAbove (Set.range x) := ⟨b,by
    rintro _ ⟨n,rfl⟩
    exact (show x n < b from Set.mem_iInter.mp t n).le⟩
  exact ⟨_,wellFounded_lt.min_mem _ h,fun _ m => le_of_not_gt (wellFounded_lt.not_lt_min _ m)⟩

theorem intermediate {x y : ℕ → Ω} {a : Ω} (h : IsLUB (Set.range x) a)
    (l : ∀ n, x n ≤ y n) (r : ∀ n, y n ≤ x (n+1)) : IsLUB (Set.range y) a := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact (r n).trans (h.1 (Set.mem_range_self (n+1)))
  intro b hb
  apply h.2
  rintro _ ⟨n,rfl⟩
  exact (l n).trans (hb (Set.mem_range_self n))

theorem moving_clubs (b : #α < Order.cof D) (C : α → Ω → Set Ω)
    (h : ∀ i x, IsClub (C i x)) (f : Ω → Ω) :
    ∃ g : Ω → Ω, (∀ x, f x < g x) ∧ ∀ i, {x | g x ∈ C i x} ∈ M.U := by
  have u (i x a) : ∃ y ∈ C i x, a < y := by
    obtain ⟨z,_,w⟩ := M.above Filter.univ_mem a
    obtain ⟨y,m,t⟩ := (h i x).isCofinal z
    exact ⟨y,m,w.trans_le t⟩
  choose next mem gt using u
  have v (p : Ω → Ω) : ∃ q : Ω → Ω,
      ∀ i, {x | next i x (p x) < q x} ∈ M.U := by
    obtain ⟨q,w⟩ := unary_bound b (fun i x => next i x (p x))
    exact ⟨q,fun i => unary_lt.mp (w i)⟩
  choose step good using v
  choose start _ t using fun x => M.above Filter.univ_mem (f x)
  let P (n : ℕ) := step^[n] start
  choose g w using fun x => omega_sup (M:=M) (fun n => P n x)
  refine ⟨g,fun x => (t x).trans_le ((w x).1 (Set.mem_range_self 0)),fun i => ?_⟩
  have r (n) : {x | next i x (P n x) < P (n+1) x} ∈ M.U := by
    simpa only [P,Function.iterate_succ_apply'] using good (P n) i
  refine Filter.mem_of_superset (M.countable _ r) fun x d => ?_
  let y (n) := next i x (P n x)
  have q : IsLUB (Set.range y) (g x) := intermediate (w x) (fun _ => (gt _ _ _).le)
    (fun n => (show y n < P (n+1) x from Set.mem_iInter.mp d n).le)
  exact (h i x).isLUB_mem (Set.range_subset_iff.mpr fun _ => mem _ _ _)
    (Set.range_nonempty _) q

theorem club_selection (b : #α < Order.cof D) (Q : α → Ω → Ω → Prop)
    (h : ∀ i, {x | ∃ C, IsClub C ∧ ∀ y ∈ C, Q i x y} ∈ M.U) :
    ∃ g : Ω → Ω, (∀ x, x < g x) ∧ ∀ i, {x | Q i x (g x)} ∈ M.U := by
  classical
  let P (i x) := ∃ C, IsClub C ∧ ∀ y ∈ C, Q i x y
  have w (i x) : ∃ C, IsClub C ∧ (P i x → ∀ y ∈ C, Q i x y) := by
    by_cases p : P i x
    · obtain ⟨C,v,l⟩ := p
      exact ⟨C,v,fun _ => l⟩
    exact ⟨Set.univ,IsClub.univ,fun t => (p t).elim⟩
  choose C u l using w
  obtain ⟨g,t,v⟩ := moving_clubs b C u id
  exact ⟨g,t,fun i => Filter.mem_of_superset (M.U.inter_mem (h i) (v i))
    fun x m => l _ _ m.1 _ m.2⟩

theorem club_closure (M : NormalMeasure Ω) (g : Ω → Ω) :
    IsClub {x | ∀ a < x, g a < x} := by
  constructor
  · intro S t _ _ x h a l
    have m : ∃ y ∈ S, a < y := by
      by_contra! k
      exact l.not_ge (h.2 (show a ∈ upperBounds S from fun y v => k y v))
    obtain ⟨y,v,r⟩ := m
    exact (t v a r).trans_le (h.1 v)
  intro a
  obtain ⟨y,m,l⟩ := M.above (M.diag (fun x => Set.Ioi (g x)) (fun _ => M.tail _)) a
  exact ⟨y,m,l.le⟩

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.omega_sup
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.moving_clubs
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.club_selection
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.club_closure
