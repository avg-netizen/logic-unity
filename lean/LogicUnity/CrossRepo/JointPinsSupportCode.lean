import LogicUnity.CrossRepo.JointPinsRowAgreement

/-!
# Coding the tests on one prescribed support

The first summand is available for one extra condition per point.
The other two summands cover first-order truth and joint-pin rows.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

open Cardinal
deriving instance Countable for FactLogic.Fm

abbrev Indices (Ω : Type u) := Ω ⊕ (List Ω × Fm) ⊕ (List Ω × List Ω × ℕ)

theorem infinite_base (M : NormalMeasure Ω) : Infinite Ω := by
  haveI : Nonempty Ω := nonempty_of_normalMeasure M
  haveI : NoMaxOrder Ω := ⟨fun a => by
    obtain ⟨b,_,h⟩ := M.above (Filter.univ_mem) a
    exact ⟨b,h⟩⟩
  infer_instance

theorem code_tests (M : NormalMeasure Ω) : Nonempty (Indices Ω ↪ Ω) := by
  haveI := infinite_base M
  have m : ℵ₀ ≤ #Ω := Cardinal.infinite_iff.mp inferInstance
  have l : Cardinal.lift.{u} (#Fm) ≤ #Ω :=
    (Cardinal.lift_le.mpr (Cardinal.mk_le_aleph0 (α:=Fm))).trans (by simp)
  change #(Ω ⊕ (List Ω × Fm) ⊕ (List Ω × List Ω × ℕ)) ≤ #Ω
  simp only [Cardinal.mk_sum,Cardinal.mk_prod,Cardinal.mk_list_eq_mk,
    Cardinal.mk_nat,Cardinal.lift_id,Cardinal.lift_uzero,Cardinal.lift_aleph0]
  exact add_le_of_le m le_rfl (add_le_of_le m (mul_le_of_le m le_rfl l)
    (mul_le_of_le m le_rfl (mul_le_of_le m le_rfl m)))

theorem enumerate {F : Set (IterUlt M)} (b : #F ≤ #Ω) :
    ∃ a : Ω → IterUlt M, F ⊆ Set.range a := by
  classical
  obtain ⟨e⟩ := b
  let a : Ω → IterUlt M := Function.extend e Subtype.val (fun _ => seed (M:=M) 0)
  exact ⟨a,fun p hp => ⟨e ⟨p,hp⟩, e.injective.extend_apply _ _ _⟩⟩

omit [WellFoundedLT Ω] in
theorem coded_segment {F : Set (IterUlt M)} {a : Ω → IterUlt M} (sub : F ⊆ Set.range a)
    (d : Ω) {n : ℕ} {x : ℕ → IterUlt M} (h : ∀ i < n, x i ∈ F) :
    ∃ l : List Ω, ∀ i < n, a (l.getD i d) = x i := by
  classical
  let f (i : ℕ) := if w : i < n then (sub (h i w)).choose else d
  refine ⟨(List.range n).map f,fun i j => ?_⟩
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range j]
  change a (f i) = x i
  rw [show f i = (sub (h i j)).choose from dif_pos j]
  exact (sub (h i j)).choose_spec

theorem all_tests_with {β : Type v} (g : β → (ℕ → Ω) → ℕ → Ω)
    (pull : ∀ W : Indices Ω → Set (ℕ → Ω), (∀ i, AE M (W i)) →
      ∃ f, ∀ i, AE M {s | g f s ∈ W i}) {F : Set (IterUlt M)} (b : #F ≤ #Ω)
    (T : IterUlt M → Set (ℕ → Ω)) (h : ∀ p, AE M (T p)) :
    ∃ f : β, (∀ p ∈ F, AE M {s | g f s ∈ T p}) ∧
      (∀ φ x, (∀ i < bd φ, x i ∈ F) → AE M {s | g f s ∈ fmTest φ x}) ∧
      (∀ n x y, (∀ i ≤ n, x i ∈ F ∧ y i ∈ F) →
        AE M {s | g f s ∈ rowTest n x y}) := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  obtain ⟨a,j⟩ := enumerate b
  let read (l : List Ω) (i : ℕ) := a (l.getD i d)
  let tests : Indices Ω → Set (ℕ → Ω)
    | .inl i => T (a i)
    | .inr (.inl (l,φ)) => fmTest φ (read l)
    | .inr (.inr (l,k,n)) => rowTest n (read l) (read k)
  have H : ∀ i, AE M (tests i) := by
    rintro (i|⟨l,φ⟩|⟨l,k,n⟩)
    · exact h _
    · exact ae_fm _ _
    · exact ae_row _ _ _
  obtain ⟨f,W⟩ := pull tests H
  refine ⟨f,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := j hp
    exact W (.inl i)
  · intro φ x hx
    obtain ⟨l,L⟩ := coded_segment j d hx
    apply (W (.inr (.inl (l,φ)))).mono
    intro s k
    have t : Sat φ (read l) ↔ Sat φ (vals (read l) (g f s)) := k
    exact (sat_congr φ L).symm.trans (t.trans (sat_congr φ fun i hi =>
      congrArg (fun z => val z (g f s)) (L i hi)))
  · intro n x y xy
    obtain ⟨l,L⟩ := coded_segment (n:=n+1) (x:=x) j d
      (fun i u => (xy i (Nat.le_of_lt_succ u)).1)
    obtain ⟨k,K⟩ := coded_segment (n:=n+1) (x:=y) j d
      (fun i u => (xy i (Nat.le_of_lt_succ u)).2)
    apply (W (.inr (.inr (l,k,n)))).mono
    intro s w
    have t : E n (read l) (read k) ↔
        E n (vals (read l) (g f s)) (vals (read k) (g f s)) := w
    have X (i) (u : i ≤ n) : read l i = x i := L i (Nat.lt_succ_of_le u)
    have Y (i) (u : i ≤ n) : read k i = y i := K i (Nat.lt_succ_of_le u)
    have X' (i) (u : i ≤ n) := congrArg (fun p => val p (g f s)) (X i u)
    have Y' (i) (u : i ≤ n) := congrArg (fun p => val p (g f s)) (Y i u)
    exact ⟨fun p => (t.mp (E.congr p (fun i u => (X i u).symm)
      (fun i u => (Y i u).symm))).congr X' Y',
      fun p => (t.mpr (E.congr p (fun i u => (X' i u).symm)
        (fun i u => (Y' i u).symm))).congr X Y⟩


theorem all_tests {F : Set (IterUlt M)} (b : #F ≤ #Ω)
    (T : IterUlt M → Set (ℕ → Ω)) (h : ∀ p, AE M (T p)) :
    ∃ f : Ω → Ω, (∀ p ∈ F, AE M {s | insSecond f s ∈ T p}) ∧
      (∀ φ x, (∀ i < bd φ, x i ∈ F) → AE M {s | insSecond f s ∈ fmTest φ x}) ∧
      (∀ n x y, (∀ i ≤ n, x i ∈ F ∧ y i ∈ F) →
        AE M {s | insSecond f s ∈ rowTest n x y}) := by
  obtain ⟨e⟩ := code_tests M
  exact all_tests_with insSecond (insert_family e) b T h

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.infinite_base
#print axioms LogicUnity.CrossRepo.JointPinsRoom.code_tests
#print axioms LogicUnity.CrossRepo.JointPinsRoom.enumerate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.coded_segment
#print axioms LogicUnity.CrossRepo.JointPinsRoom.all_tests
#print axioms LogicUnity.CrossRepo.JointPinsRoom.all_tests_with
