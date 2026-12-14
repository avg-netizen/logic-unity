import Mathlib.Data.Set.Basic

/-! The bounded logical step used by the weak-amenability shift.
The external oracle is removed from bounded truth over a transitive
cone by replacing it with membership in one designated set. This is
syntax and semantic locality, not a formalization of ultrapowers. -/

namespace LogicUnity.CrossRepo.ReflectionCertificates.BoundedOracle

universe u

/-- The oracle vocabulary adds a unary predicate to bounded membership. -/
inductive Formula where
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | oracle (i : ℕ)
  | not (p : Formula)
  | and (p q : Formula)
  | exIn (i j : ℕ) (p : Formula)

/-- The pure counterpart has one distinguished set parameter: the
right operand `none` denotes it, and `some j` denotes variable j. -/
inductive Pure where
  | eq (i j : ℕ)
  | mem (i : ℕ) (j : Option ℕ)
  | not (p : Pure)
  | and (p q : Pure)
  | exIn (i j : ℕ) (p : Pure)

variable {α : Type u}

def bind (v : ℕ → α) (i : ℕ) (x : α) : ℕ → α :=
  fun j => if j = i then x else v j

def Formula.erase : Formula → Pure
  | .eq i j => .eq i j
  | .mem i j => .mem i (some j)
  | .oracle i => .mem i none
  | .not p => .not p.erase
  | .and p q => .and p.erase q.erase
  | .exIn i j p => .exIn i j p.erase

def Formula.holds (mem : α → α → Prop) (oracle : α → Prop) :
    Formula → (ℕ → α) → Prop
  | .eq i j, v => v i = v j
  | .mem i j, v => mem (v i) (v j)
  | .oracle i, v => oracle (v i)
  | .not p, v => ¬ p.holds mem oracle v
  | .and p q, v => p.holds mem oracle v ∧ q.holds mem oracle v
  | .exIn i j p, v => ∃ x, mem x (v j) ∧ p.holds mem oracle (bind v i x)

def Pure.holds (mem : α → α → Prop) (trace : α) :
    Pure → (ℕ → α) → Prop
  | .eq i j, v => v i = v j
  | .mem i j, v => mem (v i) (j.elim trace v)
  | .not p, v => ¬ p.holds mem trace v
  | .and p q, v => p.holds mem trace v ∧ q.holds mem trace v
  | .exIn i j p, v => ∃ x, mem x (v j) ∧ p.holds mem trace (bind v i x)

theorem bind_mem {D : Set α} {v : ℕ → α} (hv : ∀ n, v n ∈ D)
    {x : α} (hx : x ∈ D) (i : ℕ) : ∀ j, bind v i x j ∈ D := by
  intro j
  unfold bind
  split
  · exact hx
  · exact hv j

/-- Arbitrary negations and bounded quantifiers are safe: all oracle
queries remain in the same cone, including inside nested binders. -/
theorem erase_holds (mem : α → α → Prop) (oracle : α → Prop)
    (D : Set α) (trace : α)
    (down : ∀ {x y}, y ∈ D → mem x y → x ∈ D)
    (agrees : ∀ x ∈ D, oracle x ↔ mem x trace)
    (p : Formula) (v : ℕ → α) (hv : ∀ n, v n ∈ D) :
    p.holds mem oracle v ↔ p.erase.holds mem trace v := by
  induction p generalizing v with
  | eq i j => rfl
  | mem i j => rfl
  | oracle i => exact agrees (v i) (hv i)
  | not p ih => exact not_congr (ih v hv)
  | and p q ihp ihq => exact and_congr (ihp v hv) (ihq v hv)
  | exIn i j p ih =>
      constructor
      · rintro ⟨x,memx,body⟩
        exact ⟨x,memx,(ih _ (bind_mem hv (down (hv j) memx) i)).mp body⟩
      · rintro ⟨x,memx,body⟩
        exact ⟨x,memx,(ih _ (bind_mem hv (down (hv j) memx) i)).mpr body⟩

/-- Across two structures only the pure translated formula is transported.
No full elementarity in the expanded oracle language is assumed. -/
theorem transfer {β : Type*}
    (mem : α → α → Prop) (mem' : β → β → Prop)
    (oracle : α → Prop) (oracle' : β → Prop) (h : α → β)
    (D : Set α) (D' : Set β) (trace : α) (trace' : β)
    (down : ∀ {x y}, y ∈ D → mem x y → x ∈ D)
    (down' : ∀ {x y}, y ∈ D' → mem' x y → x ∈ D')
    (agrees : ∀ x ∈ D, oracle x ↔ mem x trace)
    (agrees' : ∀ x ∈ D', oracle' x ↔ mem' x trace')
    (pure : ∀ (p : Pure) (v : ℕ → α),
      p.holds mem trace v ↔ p.holds mem' trace' (fun n => h (v n)))
    (p : Formula) (v : ℕ → α)
    (hv : ∀ n, v n ∈ D) (hv' : ∀ n, h (v n) ∈ D') :
    p.holds mem oracle v ↔ p.holds mem' oracle' (fun n => h (v n)) :=
  (erase_holds mem oracle D trace down agrees p v hv).trans
    ((pure p.erase v).trans (erase_holds mem' oracle' D' trace' down' agrees' _ _ hv').symm)

/-- A sample of representatives can share a single local trace. The
truth set on the left is the same set as that of the pure formula. -/
theorem truthSet_eq {I : Type*}
    (mem : α → α → Prop) (oracle : α → Prop) (D : Set α) (trace : α)
    (down : ∀ {x y}, y ∈ D → mem x y → x ∈ D)
    (agrees : ∀ x ∈ D, oracle x ↔ mem x trace)
    (p : Formula) (f : I → ℕ → α) (hf : ∀ i n, f i n ∈ D) :
    {i | p.holds mem oracle (f i)} = {i | p.erase.holds mem trace (f i)} :=
  Set.ext fun i => erase_holds mem oracle D trace down agrees p (f i) (hf i)

end LogicUnity.CrossRepo.ReflectionCertificates.BoundedOracle

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BoundedOracle.erase_holds
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BoundedOracle.transfer
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BoundedOracle.truthSet_eq
