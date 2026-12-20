import LogicUnity.CrossRepo.JointPinsCardinalLayerBranches

/-!
# One class of subsets of the base

The allowed entries are the measure-one sets whose bounded
restrictions are all realized by a single signed probe, with
parameters depending on the bound. A matrix column is an arbitrary
map into this class. Even its probe may vary along the column.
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

def Allowed (M : NormalMeasure Ω) : Set (Set Ω) :=
  {S | S ∈ M.U ∧ ∃ (P : Probe) (p : Prop), Branch P p S}

def Matrix (M : NormalMeasure Ω) (T : Test Ω) := ∀ a, T a ∈ Allowed M

theorem constant_type {α : Type v} [Countable α] (M : NormalMeasure Ω) (f : Ω → α) :
    ∃ i, {a | f a = i} ∈ M.U := by
  by_contra! h
  obtain ⟨a,p⟩ := M.U.nonempty_of_mem (all_countable
    (fun i => {a | f a = i}ᶜ) (fun i => Ultrafilter.compl_mem_iff_notMem.mpr (h i)))
  exact p (f a) rfl

variable {T : Test Ω} {n : ℕ}

theorem choose_native (h : Matrix M T) :
    ∃ U, Native M U ∧ {a | T a = U a} ∈ M.U := by
  classical
  choose P p w using fun a => (h a).2
  obtain ⟨i,r⟩ := constant_type M (fun a => (P a,decide (p a)))
  obtain ⟨d,l⟩ := M.U.nonempty_of_mem r
  let U (a : Ω) := if (P a,decide (p a)) = i then T a else T d
  have b (a) (e : (P a,decide (p a)) = i) : Branch i.1 (i.2 = true) (T a) := by
    rw [←e]
    simpa using w a
  refine ⟨U,bounded_iff.mp ⟨⟨i.1,i.2 = true,?_⟩,?_⟩,?_⟩
  · intro a
    by_cases e : (P a,decide (p a)) = i
    · rw [show U a = T a from if_pos e]
      exact b a e
    rw [show U a = T d from if_neg e]
    exact b d l
  · refine Filter.mem_of_superset r fun a g => ?_
    change U a ∈ M.U
    rw [show U a = T a from if_pos g]
    exact (h a).1
  exact Filter.mem_of_superset r fun _ e => (if_pos e).symm

theorem choose_matrix (h : Native M T) :
    ∃ U, Matrix M U ∧ {a | T a = U a} ∈ M.U := by
  classical
  obtain ⟨⟨P,p,w⟩,v⟩ := bounded_iff.mpr h
  obtain ⟨d,r⟩ := M.U.nonempty_of_mem v
  let U (a : Ω) := if T a ∈ M.U then T a else T d
  refine ⟨U,fun a => ?_,Filter.mem_of_superset v fun _ e => (if_pos e).symm⟩
  by_cases h : T a ∈ M.U
  · rw [show U a = T a from if_pos h]
    exact ⟨h,P,p,w a⟩
  rw [show U a = T d from if_neg h]
  exact ⟨r,P,p,w d⟩

theorem translate {A : Set (Test Ω)} {P : Test Ω → Prop}
    (t : ¬ Solves M n A)
    (w : ∀ T ∈ A, ∃ U, P U ∧ {a | T a = U a} ∈ M.U) :
    ∃ B : Set (Test Ω), #B ≤ #A ∧ (∀ T ∈ B, P T) ∧ ¬ Solves M n B := by
  choose U h v using fun i : A => w _ i.property
  refine ⟨Set.range U,mk_range_le,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact h i
  intro r
  obtain ⟨z,l,b,q⟩ := solves.mp r
  exact t (solves.mpr ⟨z,l,b,fun T m => (same (v ⟨T,m⟩) n _).mpr
    (q _ (Set.mem_range_self (f:=U) (⟨T,m⟩ : A)))⟩)

theorem matrix_first (M : NormalMeasure Ω) (n : ℕ) :
    IsLeast {c | ∃ A : Set (Test Ω), #A = c ∧ (∀ T ∈ A, Matrix M T) ∧
      ¬ Solves M n A} (number M n) := by
  have low (A : Set (Test Ω)) (h : ∀ T ∈ A, Matrix M T) (v : ¬ Solves M n A) :
      number M n ≤ #A := by
    obtain ⟨B,e,l,r⟩ := translate v (fun T m => choose_native (h T m))
    exact ((least M n).2 ⟨B,rfl,l,r⟩).trans e
  obtain ⟨A,e,h,v⟩ := (least M n).1
  obtain ⟨B,d,l,r⟩ := translate v (fun T m => choose_matrix (h T m))
  refine ⟨⟨B,le_antisymm (d.trans_eq e) (low _ l r),l,r⟩,?_⟩
  rintro _ ⟨C,rfl,q,t⟩
  exact low _ q t

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.choose_native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.choose_matrix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.translate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.matrix_first
