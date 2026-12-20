import LogicUnity.CrossRepo.JointPinsWellorderSingle
import Mathlib.Data.Finset.Sort

/-!
# Iterating the shift on a sequence of embeddings

For a sequence f of endomorphisms let the shift delete its first entry.
The diamond equations make f₀ a morphism from f to its shift. An
iteration is presented inside one final linear order. At step x the
current order is dom x and old x identifies the underlying order of
its shift with a suborder at the next step. The connecting maps are
inclusions there, so old x ∘ f₀ is the identity on dom x.

Only the displayed one-step laws are used. In particular no comparison
or compatibility law for arbitrary finite supports is assumed.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

/-- A common target for a linear iteration of the shift. Values of
old x off dom x have no significance. -/
structure ShiftIteration (z : D.A) (X : Type) [LinearOrder X]
    (α : Type v) [LinearOrder α] where
  seed : ℕ ↪o α
  f : ℕ → α ↪o α
  dom : X → Set α
  old : X → α → α
  start : ∀ i n, f i (seed n) = seed (step z i n)
  ready : ∀ x n, seed n ∈ dom x
  enter : ∀ {x y}, x < y → ∀ {a}, a ∈ dom x → old x a ∈ dom y
  strict : ∀ x, StrictMonoOn (old x) (dom x)
  absorb : ∀ x, ∀ {a}, a ∈ dom x → old x (f 0 a) = a
  shift : ∀ x i, ∀ {a}, a ∈ dom x → f i (old x a) = old x (f (i+1) a)

namespace ShiftIteration
variable (T : ShiftIteration z X α)

/-- The least possible domains at all stages, including the final one. -/
def Continuous : Prop :=
  (∀ x a, a ∈ T.dom x ↔ a ∈ Set.range T.seed ∨
    ∃ y, y < x ∧ ∃ b ∈ T.dom y, T.old y b = a) ∧
  (∀ a, a ∈ Set.range T.seed ∨ ∃ y, ∃ b ∈ T.dom y, T.old y b = a)

noncomputable def read (F : Finset X) (n : ℕ) : α :=
  (F.sort (· ≥ ·)).foldr T.old (T.seed n)

theorem nil (n : ℕ) : T.read ∅ n = T.seed n := by simp [read]

theorem append (w : ∀ a ∈ F, a < x) (n : ℕ) :
    T.read (insert x F) n = T.old x (T.read F n) := by
  rw [read,Finset.sort_insert (· ≥ ·) (fun a h => (w a h).le) (max_fresh w)]
  rfl

theorem avail (w : ∀ a ∈ F, a < x) (n : ℕ) : T.read F n ∈ T.dom x := by
  induction F using Finset.induction_on_max generalizing x with
  | empty => exact (T.nil n).symm ▸ T.ready x n
  | insert y G b ih =>
    rw [T.append b]
    exact T.enter (w _ (Finset.mem_insert_self ..)) (ih b)

theorem increasing (F : Finset X) : StrictMono (T.read F) := by
  induction F using Finset.induction_on_max with
  | empty => intro a b h; rw [T.nil,T.nil]; exact T.seed.strictMono h
  | insert x F w ih =>
    intro a b h
    rw [T.append w,T.append w]
    exact T.strict x (T.avail w _) (T.avail w _) (ih h)

theorem lift (F : Finset X) (i n : ℕ) :
    T.f i (T.read F n) = T.read F (step z (F.card+i) n) := by
  induction F using Finset.induction_on_max generalizing i with
  | empty => rw [T.nil,T.nil,Finset.card_empty,Nat.zero_add,T.start]
  | insert x F w ih =>
    rw [T.append w,T.shift _ _ (T.avail w _),ih,T.append w,
      Finset.card_insert_of_notMem (max_fresh w),Nat.add_right_comm F.card 1 i,Nat.add_assoc]

theorem latest (w : ∀ a ∈ F, a < x) (n : ℕ) :
    T.read (insert x F) (step z (pos F x) n) = T.read F n := by
  rw [T.append w,max_pos w,← Nat.add_zero F.card,← T.lift,T.absorb _ (T.avail w _)]

theorem splice (u : x ∉ F) (n : ℕ) :
    T.read (insert x F) (step z (pos F x) n) = T.read F n := by
  induction F using Finset.induction_on_max with
  | empty => exact T.latest (by simp) n
  | insert y F w ih =>
    rcases lt_or_ge y x with l|l
    · exact T.latest (fun a h => by
        rcases Finset.mem_insert.mp h with rfl|h
        · exact l
        exact (w _ h).trans l) n
    have lt : x < y := lt_of_le_of_ne l (by rintro rfl; exact u (Finset.mem_insert_self ..))
    have t : ∀ a ∈ insert x F, a < y := by
      intro a h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact lt
      exact w _ h
    rw [pos_left l,Finset.insert_comm,T.append t,T.append w,ih (fun h => u (Finset.mem_insert_of_mem h))]

end ShiftIteration

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.increasing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.lift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.ShiftIteration.splice
