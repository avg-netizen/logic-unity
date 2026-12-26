-- Origin: logic-lineages, module Proofs.N61.CoreExtraction; 90 of 137 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Order.WellQuasiOrder
import OriginalProblems.Patterns

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Source-shaped isominimal cores

The pure extraction is the one in Wilken's *Pure patterns of order 2*:
finite signed isomorphism types, ordered by coordinatewise comparison of
increasing enumerations. The arithmetic variant includes the partial
addition graph, the zero predicate, and Carlson's finite closedness
condition. These are not reductions to positive coverings or least maxima.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

abbrev SignedDiagram (n m : ℕ) :=
  (Fin (n + 1) → Fin m → Fin m → Bool) × (Fin m → Bool) × (Fin m → Fin m → Fin m → Bool)

noncomputable def signedDiagram (R : Rows) (n : ℕ) (additive : Bool) {m : ℕ} (f : Fin m → Ord) :
    SignedDiagram n m :=
  (fun k i j => decide (R k (f i) (f j)),
    fun i => additive && decide (f i = 0),
    fun i j l => additive && decide (f i + f j = f l))

def AddClosed (S : Set Ord) : Prop :=
  ∀ x ∈ S, (∃ a b, a < x ∧ b < x ∧ a+b = x) →
    ∃ a ∈ S, ∃ b ∈ S, a < x ∧ b < x ∧ a+b = x

def RealizesSigned (R : Rows) (n : ℕ) (additive : Bool) {m : ℕ}
    (d : SignedDiagram n m) (f : Fin m → Ord) : Prop :=
  StrictMono f ∧ (additive = true → AddClosed (Set.range f)) ∧ signedDiagram R n additive f = d

def SignedMinimal (R : Rows) (n : ℕ) (additive : Bool) {m : ℕ}
    (d : SignedDiagram n m) (f : Fin m → Ord) : Prop :=
  RealizesSigned R n additive d f ∧
    ∀ g, RealizesSigned R n additive d g → g ≤ f → g = f

def sourceCore (n : ℕ) (additive : Bool) (R : Rows) : Set Ord :=
  {x | ∃ m : ℕ, ∃ d : SignedDiagram n m, ∃ f : Fin m → Ord, SignedMinimal R n additive d f ∧ x ∈ Set.range f}

private theorem iff_of_decide_eq {P Q : Prop} [Decidable P] [Decidable Q]
    (h : decide P = decide Q) : P ↔ Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all

theorem signedDiagram_exact {R : Rows} {n m : ℕ} {f g : Fin m → Ord} {additive : Bool} :
    signedDiagram R n additive f = signedDiagram R n additive g ↔
      (∀ (k : Fin (n+1)) i j, R k (f i) (f j) ↔ R k (g i) (g j)) ∧
      (additive = true → (∀ i, f i = 0 ↔ g i = 0) ∧
        ∀ i j l, f i + f j = f l ↔ g i + g j = g l) := by
  constructor
  · intro h
    refine ⟨fun k i j => ?_,fun hA => ⟨fun i => ?_,fun i j l => ?_⟩⟩
    · have e := congrFun (congrFun (congrFun (congrArg Prod.fst h) k) i) j
      change decide (R k (f i) (f j)) = decide (R k (g i) (g j)) at e
      exact iff_of_decide_eq e
    · have e := congrFun (congrArg (fun a : SignedDiagram n m => a.2.1) h) i
      change (additive && decide (f i = 0)) = (additive && decide (g i = 0)) at e
      rw [hA, Bool.true_and, Bool.true_and] at e
      exact iff_of_decide_eq e
    · have e := congrFun (congrFun (congrFun (congrArg (fun a : SignedDiagram n m => a.2.2) h) i) j) l
      change (additive && decide (f i + f j = f l)) = (additive && decide (g i + g j = g l)) at e
      rw [hA, Bool.true_and, Bool.true_and] at e
      exact iff_of_decide_eq e
  · rintro ⟨h,hA⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext k i j
      change decide (R k (f i) (f j)) = decide (R k (g i) (g j))
      simp [h]
    · funext i
      change (additive && decide (f i = 0)) = (additive && decide (g i = 0))
      cases e : additive <;> simp [e, (fun h => (hA h).1 i)]
    · funext i j l
      change (additive && decide (f i + f j = f l)) = (additive && decide (g i + g j = g l))
      cases e : additive <;> simp [e, (fun h => (hA h).2 i j l)]

/-- A realization always has a pointwise-minimal realization below it.
The lemma does not assert that two minimal realizations must coincide. -/
theorem exists_signed_minimal_below {R : Rows} {n m : ℕ} {additive : Bool}
    {d : SignedDiagram n m} {f : Fin m → Ord} (hf : RealizesSigned R n additive d f) :
    ∃ g : Fin m → Ord, SignedMinimal R n additive d g ∧ g ≤ f := by
  let A : Set (Fin m → Ord) := {g | RealizesSigned R n additive d g ∧ g ≤ f}
  haveI : WellFoundedLT (Fin m → Ord) := WellQuasiOrderedLE.to_wellFoundedLT
  obtain ⟨g,hg,hMin⟩ := wellFounded_lt.has_min A ⟨f,hf,le_rfl⟩
  refine ⟨g,⟨hg.1,fun h hH hl => ?_⟩,hg.2⟩
  by_contra hh
  exact hMin h ⟨hH,hl.trans hg.2⟩ (lt_of_le_of_ne hl hh)

theorem finitely_many_signed_minima (R : Rows) (n : ℕ) (additive : Bool) {m : ℕ}
    (d : SignedDiagram n m) :
    {f : Fin m → Ord | SignedMinimal R n additive d f}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro f hf g hg hne h
  exact hne (hg.2 f hf.1 h)

theorem sourceCore_countable (R : Rows) (n : ℕ) (additive : Bool) :
    (sourceCore n additive R).Countable := by
  have e : sourceCore n additive R =
      ⋃ m : ℕ, ⋃ d : SignedDiagram n m, ⋃ f : {f : Fin m → Ord | SignedMinimal R n additive d f}, Set.range f.val := by
    ext x
    simp only [sourceCore, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨m,d,f,hf,h⟩
      exact ⟨m,d,⟨f,hf⟩,h⟩
    · rintro ⟨m,d,f,h⟩
      exact ⟨m,d,f,f.2,h⟩
  rw [e]
  apply Set.countable_iUnion
  intro m
  apply Set.countable_iUnion
  intro d
  letI : Finite {f : Fin m → Ord | SignedMinimal R n additive d f} :=
    (finitely_many_signed_minima R n additive d).to_subtype
  apply Set.countable_iUnion
  intro f
  exact (Set.finite_range f.val).countable

end Proofs.N61
