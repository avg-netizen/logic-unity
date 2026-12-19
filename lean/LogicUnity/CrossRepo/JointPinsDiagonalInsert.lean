import LogicUnity.CrossRepo.JointPinsApplicationRows
import LogicUnity.CrossRepo.JointPinsShift
import LogicUnity.CrossRepo.DotBetweenSeedApplicationFinite
import LogicUnity.CrossRepo.FactLogic

/-!
# Simultaneous insertion in the first seed gap

One function inserts a second coordinate for every member of a family
indexed by the base order. Each pulled back set separately has measure one.
The original tests can use unboundedly many different finite arities.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

theorem diagonal_choice (Q : Ω → Ω → Ω → Prop)
    (h : ∀ i, {x | {a | Q i x a} ∈ M.U} ∈ M.U) :
    ∃ f : Ω → Ω, ∀ i, {x | Q i x (f x)} ∈ M.U := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  have D := M.diag _ h
  have ex (x : Ω) (hx : ∀ i < x, {a | Q i x a} ∈ M.U) : ∃ a, ∀ i < x, Q i x a := by
    let H (i : Ω) := {a | i < x → Q i x a}
    have U (i : Ω) : H i ∈ M.U := by
      by_cases hi : i < x
      · exact Filter.mem_of_superset (hx i hi) fun _ t _ => t
      · exact Filter.mem_of_superset (Filter.univ_mem) fun _ _ k => (hi k).elim
    obtain ⟨a,ha,xa⟩ := M.above (M.diag H U) x
    exact ⟨a,fun i e => ha i (e.trans xa) e⟩
  let f (x : Ω) := if hx : ∀ i < x, {a | Q i x a} ∈ M.U then (ex x hx).choose else d
  refine ⟨f, fun i => Filter.mem_of_superset (M.U.inter_mem D (M.tail i)) ?_⟩
  rintro x ⟨hx,ix⟩
  change Q i x (f x)
  rw [show f x = (ex x hx).choose from dif_pos hx]
  exact (ex x hx).choose_spec i ix

theorem insert_many (T : Ω → Set (ℕ → Ω)) (h : ∀ i, AE M (T i)) :
    ∃ f : Ω → Ω, ∀ i, AE M {s | insSecond f s ∈ T i} := by
  classical
  choose N hN using h
  let A (i : Ω) : Set (Fin (N i+2) → Ω) :=
    {xs | ∀ s : ℕ → Ω, (∀ j : Fin (N i+2), s j = xs j) → s ∈ T i}
  have H (i : Ω) : prodMem M (N i+2) (A i) := raise (by omega) (hN i)
  let Q (i x a : Ω) := prodMem M (N i) {xs | Fin.cons x (Fin.cons a xs) ∈ A i}
  obtain ⟨f,U⟩ := diagonal_choice (M:=M) Q H
  refine ⟨f,fun i => ⟨N i+1,?_⟩⟩
  change {x | prodMem M (N i) {xs | ∀ s : ℕ → Ω,
    (∀ j : Fin (N i+1), s j = (Fin.cons (α:=fun _ => Ω) x xs) j) →
      insSecond f s ∈ T i}} ∈ M.U
  refine Filter.mem_of_superset (U i) (fun x hx => prodMem_mono M ?_ hx)
  intro xs good s e
  apply good (insSecond f s)
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact e 0
  · refine Fin.cases ?_ (fun k => ?_) k
    · change f (s 0) = f x
      exact congrArg f (e 0)
    · change s (k.val+1) = xs k
      simpa only [Fin.cons_succ,Fin.val_succ] using e k.succ

theorem insert_family {ι : Type v} (e : ι ↪ Ω)
    (T : ι → Set (ℕ → Ω)) (h : ∀ i, AE M (T i)) :
    ∃ f : Ω → Ω, ∀ i, AE M {s | insSecond f s ∈ T i} := by
  classical
  rcases isEmpty_or_nonempty ι with E|ne
  · exact ⟨id,fun i => (E.false i).elim⟩
  obtain ⟨f,H⟩ := insert_many (T ∘ Function.invFun e) fun _ => h _
  refine ⟨f,fun i => ?_⟩
  simpa only [Function.comp_apply,Function.leftInverse_invFun e.injective i] using H (e i)


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.diagonal_choice
#print axioms LogicUnity.CrossRepo.JointPinsRoom.insert_many
#print axioms LogicUnity.CrossRepo.JointPinsRoom.insert_family
