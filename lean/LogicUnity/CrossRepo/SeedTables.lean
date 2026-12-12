import LogicUnity.CrossRepo.SeedAlgebra
import LogicUnity.CrossRepo.SeedColor

/-! Finite Boolean tables with one-level relational composition.
The level increase is necessary even for arbitrary finite encodings. -/
namespace LogicUnity.CrossRepo.Seed

abbrev Cell (n : ℕ) := Color (2^n)
abbrev Table (n : ℕ) := Cell n → Bool
def observe (n a b : ℕ) := color (2^n) (Nat.two_pow_pos _) a b

variable {n a b c d : ℕ}

theorem observe_eq_iff : observe n a b = observe n c d ↔ Agree n a b c d :=
  (color_eq_iff (Nat.two_pow_pos _)).trans agree_iff_same.symm

theorem table_minimal {α : Type} [Fintype α] (f : ℕ→ℕ→α)
    (h : ∀ a b c d, f a b=f c d → Agree n a b c d) :
    2^n*(2*2^n+1) ≤ Fintype.card α :=
  color_minimal (Nat.two_pow_pos _) f (fun a b c d e=>agree_iff_same.mp (h a b c d e))

/-- No finite quotient can interpret order, equality, Boolean operations,
converse and relational composition at every depth. -/
theorem no_fixed_table {α : Type} [Fintype α] (f : ℕ→ℕ→α) :
    ∃ (a b c d : ℕ) (e : Expr), f a b=f c d ∧ ¬(e.holds a b ↔ e.holds c d) := by
  by_contra! bad
  let n := Fintype.card α
  have le := table_minimal (n:=n) f (fun a b c d h e _=>bad a b c d e h)
  have less := Nat.lt_two_pow_self (n:=n)
  exact less.not_ge ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans le)

private theorem clamp (k a z u : ℕ) (pos : 0<k) (au : a≤u) (uz : u+k≤z) :
    Same k a z a (u+k) := by
  unfold Same
  refine ⟨by omega,by omega,by omega,by omega⟩

/-- For witnesses outside the interval, a single last representative
suffices regardless of the cardinality of the represented tail. -/
theorem cut_witness (n a b z : ℕ) :
    ∃ t≤max a b+2^n, observe n a z=observe n a t ∧ observe n z b=observe n t b := by
  by_cases h : z≤max a b+2^n
  · exact ⟨z,h,rfl,rfl⟩
  have pos := Nat.two_pow_pos n
  refine ⟨_,le_rfl,(color_eq_iff pos).mpr ?_,(color_eq_iff pos).mpr ?_⟩
  · exact clamp _ _ _ _ pos (le_max_left _ _) (le_of_not_ge h)
  · exact (clamp _ _ _ _ pos (le_max_right _ _) (le_of_not_ge h)).flip

/-- Bounded evaluation is executable without a quantifier oracle. -/
def Expr.check : Expr → ℕ → ℕ → Bool
  | .le,a,b => decide (a≤b)
  | .eq,a,b => decide (a=b)
  | .neg e,a,b => !(e.check a b)
  | .meet e f,a,b => e.check a b && f.check a b
  | .swap e,a,b => e.check b a
  | .comp e f,a,b => (List.range (max a b+2^(max e.depth f.depth)+1)).any
      fun t => e.check a t && f.check t b

theorem Expr.check_iff (e : Expr) (a b : ℕ) : e.check a b=true ↔ e.holds a b := by
  induction e generalizing a b with
  | le | eq => simp [check,holds]
  | neg e ih => simp [check,holds,← ih]
  | swap e ih => exact ih _ _
  | meet e f ih jh => simp only [check,Bool.and_eq_true,ih,jh,holds]
  | comp e f ih jh =>
    simp only [check, List.any_eq_true,List.mem_range,Bool.and_eq_true,ih,jh,holds]
    constructor
    · rintro ⟨t,_,h⟩
      exact ⟨t,h⟩
    · rintro ⟨z,l,r⟩
      obtain ⟨t,ht,lt,rt⟩ := cut_witness (max e.depth f.depth) a b z
      exact ⟨t,Nat.lt_succ_of_le ht,(observe_eq_iff.mp lt e (le_max_left ..)).mp l,
        (observe_eq_iff.mp rt f (le_max_right ..)).mp r⟩

def table (n : ℕ) (e : Expr) : Table n := fun C =>
  e.check (reprPair (2^n) C).1 (reprPair (2^n) C).2

theorem lookup {e : Expr} (h : e.depth≤n) (a b : ℕ) :
    table n e (observe n a b)=true ↔ e.holds a b :=
  (e.check_iff _ _).trans (observe_eq_iff.mp
    (color_repr (Nat.two_pow_pos _) (observe n a b)) e h)

/-- Composition is an operation on tables alone. -/
def compose (n : ℕ) (P Q : Table n) : Table (n+1) := fun C =>
  let (a,b) := reprPair (2^(n+1)) C
  (List.range (max a b+2^n+1)).any fun t => P (observe n a t) && Q (observe n t b)

theorem table_comp {e f : Expr} (he : e.depth≤n) (hf : f.depth≤n) :
    table (n+1) (.comp e f) = compose n (table n e) (table n f) := by
  funext C
  obtain ⟨a,b,E⟩ : ∃ a b, reprPair (2^(n+1)) C=(a,b) :=
    ⟨_,_,Prod.eta _ |>.symm⟩
  apply Bool.eq_iff_iff.mpr
  conv_lhs => unfold table; rw [E,Expr.check_iff,Expr.holds]
  simp only [compose,E,List.any_eq_true,List.mem_range,
    Bool.and_eq_true]
  change (∃ t, e.holds a t ∧ f.holds t b) ↔ ∃ t < max a b+2^n+1,
    table n e (observe n a t)=true ∧ table n f (observe n t b)=true
  simp only [lookup he,lookup hf]
  constructor
  · rintro ⟨z,l,r⟩
    obtain ⟨t,h,L,R⟩ := cut_witness n a b z
    exact ⟨t,Nat.lt_succ_of_le h,(observe_eq_iff.mp L e he).mp l,(observe_eq_iff.mp R f hf).mp r⟩
  · rintro ⟨t,_,h⟩
    exact ⟨t,h⟩

end LogicUnity.CrossRepo.Seed
