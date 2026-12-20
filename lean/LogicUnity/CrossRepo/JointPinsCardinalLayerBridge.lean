import LogicUnity.CrossRepo.JointPinsCardinalLayerBoard

/-!
# Equivalence with varying unary tests

Each board has a canonical family of tests. Conversely, any family
of native tests can be imposed by a board of the same infinite size
or smaller. The solvability questions at all levels are related by
the same transformations.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Traces.Layer

variable {X F : Set (IterUlt M)} {n : ℕ} {A : Set (Test Ω)} {c : Cardinal.{u}}

abbrev Codes (X : Set I) := ULift.{u} Probe × List X × List X

noncomputable def request (P : Probe) (x y : ℕ → I) :=
  profile P (truth P (s 1) (kShift M ∘ x) (kShift M ∘ y)) x y

def tests (X : Set I) := Set.range (fun q : Codes X =>
  request q.1.down (listed q.2.1) (listed q.2.2))

theorem tests_native (X : Set I) : ∀ T ∈ tests X, Native M T := by
  rintro _ ⟨i,rfl⟩
  exact profile_native _ _ _

theorem tests_small (l : ℵ₀ ≤ c) (v : #X ≤ c) : #(tests X) ≤ c := by
  have t : #(ULift.{u} Probe) ≤ c := mk_le_aleph0.trans l
  have a := (mk_list_le_max X).trans (max_le l v)
  refine mk_range_le.trans ?_
  simp only [Codes,mk_prod,lift_id]
  exact mul_le_of_le l t (mul_le_of_le l a a)

theorem board_iff (a : s 0 ∈ X) (b : s 1 ∈ X) : On n (board X) ↔ Solves M n (tests X) := by
  rw [solves]
  constructor
  · rintro ⟨f,d,h⟩
    obtain ⟨l,w⟩ := between d h a b
    refine ⟨_,l,w,?_⟩
    rintro _ ⟨⟨P,V,W⟩,rfl⟩
    exact (target P.down _ _ _ w).mp (carries d h P.down _ _
      (listed_mem a Set.Subset.rfl V) (listed_mem a Set.Subset.rfl W))
  rintro ⟨z,_,w,t⟩
  classical
  haveI : Nonempty I := ⟨s 0⟩
  let f (p : I) := if p = s 1 then z else Direct.advance M n (Function.invFun (kShift M) p)
  have e : f (s 1) = z := if_pos rfl
  have h (p) : f (kShift M p) = Direct.advance M n p := by
    have r : kShift M p ≠ s 1 := fun j => first_missing M ⟨p,j⟩
    exact (if_neg r).trans (congrArg (Direct.advance M n)
      (Function.leftInverse_invFun (skip_mover M).mono.injective p))
  refine ⟨f,diagram a h ?_,h⟩
  intro P V W
  rw [e]
  exact (target P _ _ _ w).mpr (t _ (Set.mem_range_self (f:=fun q : Codes X =>
    request q.1.down (listed q.2.1) (listed q.2.2)) (⟨P⟩,V,W)))

theorem board_small (l : ℵ₀ ≤ c) (v : #X ≤ c) : #(board X) ≤ c :=
  mk_insert_le.trans (add_le_of_le l (mk_image_le.trans v) (one_le_aleph0.trans l))

theorem board_sub (X : Set I) : board X ⊆ insert (s 1) (Set.range (kShift M)) :=
  Set.insert_subset_insert (Set.image_subset_range _ _)

theorem expand (l : ℵ₀ ≤ c) (v : #F ≤ c)
    (t : F ⊆ insert (s 1) (Set.range (kShift M))) :
    ∃ X : Set I, #X ≤ c ∧ s 0 ∈ X ∧ s 1 ∈ X ∧ F ⊆ board X := by
  classical
  haveI : Nonempty I := ⟨s 0⟩
  let X := insert (s 0) (insert (s 1) (Function.invFun (kShift M) '' F))
  have w := one_le_aleph0.trans l
  refine ⟨X,mk_insert_le.trans (add_le_of_le l
    (mk_insert_le.trans (add_le_of_le l (mk_image_le.trans v) w)) w),.inl rfl,.inr (.inl rfl),?_⟩
  intro p m
  rcases t m with rfl|⟨x,rfl⟩
  · exact .inl rfl
  exact .inr ⟨x,.inr (.inr ⟨_,m,Function.leftInverse_invFun (skip_mover M).mono.injective x⟩),rfl⟩

theorem build (l : ℵ₀ ≤ c) (v : #A ≤ c) (m : ∀ T ∈ A, Native M T) :
    ∃ X : Set I, #X ≤ c ∧ s 0 ∈ X ∧ s 1 ∈ X ∧
      ∀ n, On n (board X) → Solves M n A := by
  choose P p x y old eq using fun T : A => native (m _ T.property)
  let V := Set.range (fun i : A × ULift.{u} ℕ => x i.1 i.2.down)
  let W := Set.range (fun i : A × ULift.{u} ℕ => y i.1 i.2.down)
  let X := insert (s 0) (insert (s 1) (V ∪ W))
  have t : #(A × ULift.{u} ℕ) ≤ c := by
    have q : #(ULift.{u} ℕ) ≤ c := mk_le_aleph0.trans l
    simp only [mk_prod,lift_id]
    exact mul_le_of_le l v q
  have r : #(V ∪ W : Set I) ≤ c := (mk_union_le _ _).trans
      (add_le_of_le l (mk_range_le.trans t) (mk_range_le.trans t))
  have w := one_le_aleph0.trans l
  refine ⟨X,mk_insert_le.trans (add_le_of_le l
    (mk_insert_le.trans (add_le_of_le l r w)) w),.inl rfl,.inr (.inl rfl),?_⟩
  rintro n ⟨f,d,h⟩
  obtain ⟨a,b⟩ := between d h (.inl rfl) (.inr (.inl rfl))
  refine solves.mpr ⟨_,a,b,fun T u => ?_⟩
  let i : A := ⟨T,u⟩
  apply (same (eq i) n _).mp
  exact (target (P i) _ _ _ b).mp ((old i).trans (carries d h _ _ _
    (fun j => .inr (.inr (.inl ⟨(i,⟨j⟩),rfl⟩)))
    (fun j => .inr (.inr (.inr ⟨(i,⟨j⟩),rfl⟩)))))

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.tests_native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.tests_small
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.board_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.expand
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.build
