import LogicUnity.CrossRepo.DotRecoverFullScalarProgram
namespace LogicUnity.CrossRepo.DotRecoverFullCappedAction
open DotRecoverFullScalarProgram DotRecoverFullConstraintElimination
variable {α : Type*} [CompleteLinearOrder α] [WellFoundedLT α]

/-- A capped increasing ordinal action. All values at or above
the chosen cap collapse to top, but graphs against points below
the cap retain their exact comparisons. -/
structure Capped (K : Type*) (α : Type*) [CompleteLinearOrder α] where
  act : K→α→α
  mono : ∀ k,Monotone (act k)
  top : ∀ k,act k ⊤=⊤

/-- Least weak preimage threshold. The cap makes this total. -/
noncomputable def weak (f : α→α) (T : f ⊤=⊤) (y : α) : α :=
  WellFounded.min wellFounded_lt {x | y≤f x} ⟨⊤,by change y≤f ⊤;rw [T];exact le_top⟩

theorem weak_mem (f : α→α) (T : f ⊤=⊤) (y : α) : y≤f (weak f T y) :=
  WellFounded.min_mem wellFounded_lt {x | y≤f x} _

theorem weak_iff (f : α→α) (T : f ⊤=⊤) (F : Monotone f) (x y : α) :
    weak f T y≤x↔y≤f x := by
  constructor
  · intro H
    exact (weak_mem f T y).trans (F H)
  · intro H
    exact le_of_not_gt (fun L=>WellFounded.not_lt_min wellFounded_lt {p | y≤f p} H L)

theorem weak_mono (f : α→α) (T : f ⊤=⊤) (F : Monotone f) :
    Monotone (weak f T) :=
  fun x y H=>(weak_iff f T F _ _).mpr (H.trans (weak_mem f T y))

/-- Strict threshold, with top indicating that no strict
preimage exists. The iff is deliberately restricted to inputs
below the cap. -/
noncomputable def strict (f : α→α) (T : f ⊤=⊤) (y : α) : α :=
  if H : y<⊤ then WellFounded.min wellFounded_lt {x | y<f x} ⟨⊤,by change y<f ⊤;rw [T];exact H⟩ else ⊤

theorem strict_iff (f : α→α) (T : f ⊤=⊤) (F : Monotone f) {x : α} (X : x<⊤) (y : α) :
    strict f T y≤x↔y<f x := by
  by_cases H : y<⊤
  · rw [strict,dif_pos H]
    constructor
    · intro L
      exact (WellFounded.min_mem wellFounded_lt {p | y<f p} _).trans_le (F L)
    · intro L
      exact le_of_not_gt (fun G=>WellFounded.not_lt_min wellFounded_lt {p | y<f p} L G)
  · have E : y=⊤ := top_unique (le_of_not_gt H)
    rw [strict,dif_neg H,E]
    exact iff_of_false X.not_ge not_top_lt

theorem strict_mono' (f : α→α) (T : f ⊤=⊤) (F : Monotone f) :
    Monotone (strict f T) := by
  intro y z L
  by_cases X : strict f T z<⊤
  · exact (strict_iff f T F X y).mpr (L.trans_lt ((strict_iff f T F X z).mp le_rfl))
  · rw [top_unique (le_of_not_gt X)]
    exact le_top

inductive Prim (K : Type*) where
  | act (k : K)
  | pre (k : K)
  | strictPre (k : K)
  | next

namespace Capped
variable {K : Type*} (A : Capped K α)

noncomputable def primitive : Prim K→α→α
  | .act k => A.act k
  | .pre k => weak (A.act k) (A.top k)
  | .strictPre k => strict (A.act k) (A.top k)
  | .next => strict id rfl

theorem primitive_mono (k : Prim K) : Monotone (A.primitive k) := by
  cases k with
  | act k => exact A.mono k
  | pre k => exact weak_mono _ (A.top k) (A.mono k)
  | strictPre k => exact strict_mono' _ (A.top k) (A.mono k)
  | next => exact strict_mono' id rfl monotone_id

end Capped

/-- Oriented finite observations: order, a positive graph edge,
or either orientation of a negative graph edge. A choice of
orientation for each negative fact strengthens but preserves it. -/
inductive Constraint (K I : Type*) where
  | le (i j : I)
  | lt (i j : I)
  | eq (w : K) (i j : I)
  | before (w : K) (i j : I)
  | after (w : K) (i j : I)

def Holds {K I : Type*} (A : Capped K α) (x : I→α) : Constraint K I→Prop
  | .le i j => x i≤x j
  | .lt i j => x i<x j
  | .eq w i j => A.act w (x i)=x j
  | .before w i j => A.act w (x i)<x j
  | .after w i j => x j<A.act w (x i)

structure Edge (K I : Type*) where
  src : I
  dst : I
  code : Expr (Prim K)

def lower {K I : Type*} : Constraint K I→List (Edge K I)
  | .le i j => [⟨i,j,.id⟩]
  | .lt i j => [⟨i,j,.prim .next⟩]
  | .eq w i j => [⟨i,j,.prim (.act w)⟩,⟨j,i,.prim (.pre w)⟩]
  | .before w i j => [⟨i,j,.comp (.prim .next) (.prim (.act w))⟩]
  | .after w i j => [⟨j,i,.prim (.strictPre w)⟩]

theorem constraint_iff {K I : Type*} (A : Capped K α) (x : I→α)
    (X : ∀ i,x i<⊤) (c : Constraint K I) :
    Holds A x c ↔ ∀ e∈lower c,eval A.primitive e.code (x e.src)≤x e.dst := by
  cases c with
  | le i j => simp [Holds,lower,eval]
  | lt i j => simpa [Holds,lower,eval,Capped.primitive] using (strict_iff id rfl monotone_id (X j) (x i)).symm
  | eq w i j =>
    simp only [Holds,lower,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      eval,Capped.primitive]
    rw [weak_iff _ _ (A.mono w)]
    exact le_antisymm_iff
  | before w i j =>
    simpa [Holds,lower,eval,Capped.primitive] using (strict_iff id rfl monotone_id (X j) (A.act w (x i))).symm
  | after w i j =>
    simpa [Holds,lower,eval,Capped.primitive] using (strict_iff _ (A.top w) (A.mono w) (X i) (x j)).symm

#print axioms weak_iff
#print axioms strict_iff
#print axioms constraint_iff
end LogicUnity.CrossRepo.DotRecoverFullCappedAction
