import LogicUnity.CrossRepo.JointPinsWellorderHeight

/-!
# Loss of rank at an insertion is harmless

The auxiliary functions need not preserve order or satisfy the
omission equations. The comparisons are all one-sided. Domain closure
ensures that an upper bound can be passed to the next stage.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}


namespace Bounds
variable {f : ℕ → α → α}


structure Iteration (z : D.A) (X : Type) [LinearOrder X] (f : ℕ → α → α) where
  seed : ℕ ↪o α
  dom : X → Set α
  old : X → α → α
  start : ∀ i n, seed (step z i n) ≤ f i (seed n)
  ready : ∀ x n, seed n ∈ dom x
  enter : ∀ {x y}, x < y → ∀ {a}, a ∈ dom x → old x a ∈ dom y
  closed : ∀ x i, ∀ {a}, a ∈ dom x → f i a ∈ dom x
  strict : ∀ x, StrictMonoOn (old x) (dom x)
  absorb : ∀ x, ∀ {a}, a ∈ dom x → old x (f 0 a) ≤ a
  shift : ∀ x i, ∀ {a}, a ∈ dom x → old x (f (i+1) a) ≤ f i (old x a)

namespace Iteration
variable (T : Iteration z X f)

noncomputable def read (F : Finset X) (n : ℕ) : α := (F.sort (· ≥ ·)).foldr T.old (T.seed n)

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
    T.read F (step z (F.card+i) n) ≤ f i (T.read F n) := by
  induction F using Finset.induction_on_max generalizing i with
  | empty => rw [T.nil,T.nil,Finset.card_empty,Nat.zero_add]; exact T.start i n
  | insert x F w ih =>
    rw [T.append w,T.append w,Finset.card_insert_of_notMem (max_fresh w),
      Nat.add_right_comm F.card 1 i,Nat.add_assoc]
    exact ((T.strict x).monotoneOn (T.avail w _) (T.closed x _ (T.avail w _)) (ih (i+1))).trans
      (T.shift x i (T.avail w _))

theorem latest (w : ∀ a ∈ F, a < x) (n : ℕ) :
    T.read (insert x F) (step z (pos F x) n) ≤ T.read F n := by
  rw [T.append w,max_pos w,← Nat.add_zero F.card]
  exact ((T.strict x).monotoneOn (T.avail w _) (T.closed x _ (T.avail w _)) (T.lift F 0 n)).trans
    (T.absorb x (T.avail w _))

theorem splice (u : x ∉ F) (n : ℕ) :
    T.read (insert x F) (step z (pos F x) n) ≤ T.read F n := by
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
    rw [pos_left l,Finset.insert_comm,T.append t,T.append w]
    exact (T.strict y).monotoneOn (T.avail t _) (T.avail w _)
      (ih (fun h => u (Finset.mem_insert_of_mem h)))

end Iteration

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Iteration.increasing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Iteration.splice
