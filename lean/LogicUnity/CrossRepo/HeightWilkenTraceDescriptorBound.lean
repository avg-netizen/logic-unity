import LogicUnity.CrossRepo.HeightWilkenTraceSplitWord

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal
open HeightWilkenPattern (O)
open scoped Ordinal

variable {a b c d x y : O}

variable {α β γ : Type 1} {E : α → α → Prop} {F : β → β → Prop}
variable {S T : Set α} {U : Set β}

/-!
# Explicit ordinal bounds for ranked words and marked descriptors

Every rank adds one ordinary word constructor and two products.
A descriptor combines one path to the mark with terminal paths to
its right. Its scalar alphabet consists of finite ordinal tuples.
-/

noncomputable def rankSize (a : O) : ℕ → O
  | 0 => 1
  | n+1 => productSize (rankSize a n) (wordSize (productSize a (rankSize a n)))

noncomputable def tailSize (N : ℕ) (a : O) := productSize a (rankSize a N)
noncomputable def sideSize (N : ℕ) (a : O) := productSize a (tailSize N a)
noncomputable def descriptorSize (N : ℕ) (a : O) := tailSize N (sideSize N a)

noncomputable def tupleSize (a : O) : ℕ → O
  | 0 => 1
  | n+1 => productSize a (tupleSize a n)

variable {k N n : ℕ}

theorem Budget.layer (h : Budget E S a) (l : N ≤ k+n) :
    Budget (Gap E) (Layer k N S) (rankSize a n) := by
  induction n generalizing k with
  | zero =>
    apply Budget.one
    intro xs hx ys _
    cases xs with
    | nil => exact .nil
    | cons p xs =>
      have z := (Words.parts hx).1
      exact ((show k < N from z.1.trans_lt z.2.1).not_ge l).elim
  | succ n ih =>
    have b := ih (k := k+1) (by omega)
    exact (b.product (h.product b).words).onto (assemble k)
      (fun _ p => split_layer p) (fun _ _ _ m t => assemble_mono m t)

theorem Budget.alphabet (h : Budget E S a) (N : ℕ) :
    Budget (Gap E) (Alphabet N S) (rankSize a N) := by
  have p := h.layer (N := N) (k := 0) (n := N) (by omega)
  exact p.subset (fun _ hx q hq => ⟨Nat.zero_le _,hx q hq⟩)

theorem Budget.tailCode (h : Budget E S a) (N : ℕ) :
    Budget (TailLE E) (TailSet N S) (tailSize N a) := h.product (h.alphabet N)

theorem Budget.side (h : Budget E S a) (N : ℕ) :
    Budget (SideLE E) (SideSet N S) (sideSize N a) := h.product (h.tailCode N)

theorem Budget.descriptor (h : Budget E S a) (N : ℕ) :
    Budget (DescriptorLE E) (DescriptorSet N S) (descriptorSize N a) := (h.side N).tailCode N

theorem ordinals (a : O) : Budget (· ≤ ·) (Set.Iio a) a := by
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    apply Budget.of_rest
    intro x hx
    exact ⟨x,hx,(ih _ hx).subset (fun _ h => lt_of_not_ge h.2)⟩

def tuples (n : ℕ) (a : O) := {p : Fin n → O | ∀ i, p i < a}

def insertFirst (p : O × (Fin n → O)) : Fin (n+1) → O := Fin.cases p.1 p.2

theorem tuple_bound (a : O) (n : ℕ) :
    Budget (· ≤ ·) (tuples n a) (tupleSize a n) := by
  induction n with
  | zero =>
    exact Budget.one fun _ _ _ _ i => Fin.elim0 i
  | succ n ih =>
    refine ((ordinals a).product ih).onto insertFirst ?_ ?_
    · intro p h
      refine ⟨(p 0,fun i => p i.succ),⟨h 0,fun i => h _⟩,?_⟩
      funext i
      cases i using Fin.cases <;> simp [insertFirst]
    · intro p _ q _ z i
      cases i using Fin.cases with
      | zero => simpa [insertFirst] using z.1
      | succ j => simpa [insertFirst] using z.2 j

noncomputable def diagramSize (N : ℕ) (a : O) := descriptorSize N (tupleSize a (N+1))

theorem diagram_bound (N : ℕ) (a : O) (f : O → Descriptor (Fin (N+1) → O))
    (m : ∀ y < x, f y ∈ DescriptorSet N {p | ∀ i, p i < a})
    (bad : ∀ y z, y < z → z < x → ¬ DescriptorLE (· ≤ ·) (f z) (f y)) :
    x ≤ diagramSize N a :=
  ((tuple_bound a (N+1)).descriptor N).bound f m bad

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Budget.layer
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Budget.descriptor
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.tuple_bound
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.diagram_bound

