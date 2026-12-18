import LogicUnity.CrossRepo.RnPatternWQODichotomy
import R1Calculator

/-!
# Carlson's Buchholz notation and covering reflection

Checked successor to the archived inbox source `2026-12-16-RnDoubleKruskalBuchholz.lean`.
This file repairs the proof of Theorem 3.9, giving Corollary 3.12 of Carlson's
*Analysis of a Double Kruskal Theorem* (arXiv:1603.01900v1). It also includes
the cut lemma (4.2.3). The order-two WQO bridge lives in the separate
`DotBuchholzReferenceCodes` and `DotBuchholzReferenceCut` modules.
This file does not claim a formalized incompleteness theorem or the comparison with Qi's patterns.
-/

namespace LogicUnity.CrossRepo.DotBuchholzReferenceSource

open OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnKruskalCover
open LogicUnity.CrossRepo.RnRespectingForestWQO
open LogicUnity.CrossRepo.RnPatternWQODichotomy

/-! ### 1. Buchholz's Ordinal Notation System (`T`, `P`, `≺`, `G_u`, `OT`, `OT(u)`) -/

section BuchholzNotations

/-- Subscript index `u ≤ ω` for Buchholz's `D_u` symbols. -/
inductive OrdIdx where
  | fin (n : ℕ)
  | omega
  deriving DecidableEq, Repr

/-- Boolean strict order on `OrdIdx`: `fin 0 < fin 1 < … < omega`. -/
def OrdIdx.ltb : OrdIdx → OrdIdx → Bool
  | .fin m, .fin n => Nat.blt m n
  | .fin _, .omega => true
  | .omega, _ => false

instance : LT OrdIdx where
  lt a b := OrdIdx.ltb a b = true

instance : LE OrdIdx where
  le a b := a < b ∨ a = b

instance (a b : OrdIdx) : Decidable (a < b) :=
  inferInstanceAs (Decidable (OrdIdx.ltb a b = true))

instance (a b : OrdIdx) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a < b ∨ a = b))

@[simp] theorem OrdIdx.fin_lt_fin (m n : ℕ) : (OrdIdx.fin m < OrdIdx.fin n) ↔ m < n := by
  change Nat.blt m n = true ↔ m < n
  rw [Nat.blt_eq]

@[simp] theorem OrdIdx.fin_lt_omega (m : ℕ) : OrdIdx.fin m < OrdIdx.omega := rfl

@[simp] theorem OrdIdx.not_omega_lt (a : OrdIdx) : ¬ (OrdIdx.omega < a) := by
  cases a <;> simp [LT.lt, OrdIdx.ltb]

theorem OrdIdx.lt_irrefl (a : OrdIdx) : ¬ (a < a) := by
  cases a <;> simp

theorem OrdIdx.lt_trans {a b c : OrdIdx} (h1 : a < b) (h2 : b < c) : a < c := by
  cases a <;> cases b <;> cases c <;> simp at h1 h2 ⊢
  omega

theorem OrdIdx.lt_trichotomy (a b : OrdIdx) : a < b ∨ a = b ∨ b < a := by
  cases a with
  | fin m =>
    cases b with
    | fin n =>
      rcases Nat.lt_trichotomy m n with h | rfl | h
      · exact Or.inl ((OrdIdx.fin_lt_fin m n).2 h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((OrdIdx.fin_lt_fin n m).2 h))
    | omega => exact Or.inl (OrdIdx.fin_lt_omega m)
  | omega =>
    cases b with
    | fin n => exact Or.inr (Or.inr (OrdIdx.fin_lt_omega n))
    | omega => exact Or.inr (Or.inl rfl)

theorem OrdIdx.lt_asymm {a b : OrdIdx} (h : a < b) : ¬ (b < a) :=
  fun h' => OrdIdx.lt_irrefl a (OrdIdx.lt_trans h h')

theorem OrdIdx.le_refl (a : OrdIdx) : a ≤ a := Or.inr rfl

theorem OrdIdx.le_trans {a b c : OrdIdx} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (OrdIdx.lt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem OrdIdx.le_antisymm {a b : OrdIdx} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact False.elim (OrdIdx.lt_asymm h1 h2)
    · rfl
  · rfl

theorem OrdIdx.not_lt_iff_le {a b : OrdIdx} : ¬ (a < b) ↔ b ≤ a := by
  constructor
  · intro h
    rcases OrdIdx.lt_trichotomy a b with h1 | rfl | h2
    · exact False.elim (h h1)
    · exact Or.inr rfl
    · exact Or.inl h2
  · intro h hlt
    rcases h with h1 | rfl
    · exact OrdIdx.lt_asymm hlt h1
    · exact OrdIdx.lt_irrefl _ hlt

/-- Principal Buchholz terms `P`: `D u a` where `u ≤ ω` and `a : List PTerm` represents
the formal sum `0 = []` or `(a_0, …, a_n)`. -/
inductive PTerm where
  | D (u : OrdIdx) (a : List PTerm)
  deriving Repr

/-- General Buchholz terms `T`, identified with sequences of principal terms (Carlson 2017 §1). -/
abbrev Term := List PTerm

mutual
/-- Structural weight strictly decreasing on both `D u a ↦ a` and `x :: xs ↦ x, xs`. -/
def PTerm.wt : PTerm → ℕ
  | .D _ a => 1 + Term.wt a

def Term.wt : Term → ℕ
  | [] => 0
  | x :: xs => 1 + x.wt + Term.wt xs
end

mutual
/-- Boolean equality for `PTerm`. -/
def PTerm.beq : PTerm → PTerm → Bool
  | .D u a, .D v b => decide (u = v) && Term.beq a b

def Term.beq : Term → Term → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && Term.beq as bs
  | _, _ => false
end

theorem beq_iff_aux : ∀ n,
    (∀ a b : PTerm, a.wt ≤ n → (a.beq b = true ↔ a = b)) ∧
    (∀ a b : Term, Term.wt a ≤ n → (Term.beq a b = true ↔ a = b)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun a _ h => by cases a; simp [PTerm.wt] at h, fun a b h => ?_⟩
    cases a with
    | nil => cases b <;> simp [Term.beq]
    | cons x xs => simp [Term.wt] at h
  | succ n ih =>
    constructor
    · intro a b h
      cases a with | D u as =>
      cases b with | D v bs =>
      simp only [PTerm.wt] at h
      simp only [PTerm.beq, Bool.and_eq_true, decide_eq_true_eq, PTerm.D.injEq]
      rw [ih.2 as bs (by omega)]
    · intro a b h
      cases a with
      | nil => cases b <;> simp [Term.beq]
      | cons x xs =>
        cases b with
        | nil => simp [Term.beq]
        | cons y ys =>
          simp only [Term.wt] at h
          simp only [Term.beq, Bool.and_eq_true, List.cons.injEq]
          rw [ih.1 x y (by omega), ih.2 xs ys (by omega)]

instance : DecidableEq PTerm := fun a b =>
  if h : a.beq b = true then isTrue ((beq_iff_aux a.wt).1 a b le_rfl |>.mp h)
  else isFalse (fun heq => h (((beq_iff_aux a.wt).1 a b le_rfl).mpr heq))

/-- Order `ord(a)` of a principal term. -/
def PTerm.ord : PTerm → OrdIdx
  | .D u _ => u

/-- Order `ord(a)` of a general term (`ord(0) = 0`, `ord((a_0, …, a_n)) = ord(a_0)`). -/
def Term.ord : Term → OrdIdx
  | [] => .fin 0
  | a :: _ => a.ord

mutual
/-- Length `‖a‖` of a principal term (number of `D` symbols, Carlson 2017 §4). -/
def PTerm.len : PTerm → ℕ
  | .D _ a => 1 + Term.len a

/-- Length `‖a‖` of a general term. -/
def Term.len : Term → ℕ
  | [] => 0
  | a :: as => a.len + Term.len as
end

theorem PTerm.len_pos (a : PTerm) : 0 < a.len := by
  cases a; simp [PTerm.len]

theorem Term.len_append (a b : Term) : Term.len (a ++ b) = Term.len a + Term.len b := by
  induction a with
  | nil => simp [Term.len]
  | cons x xs ih => simp [Term.len, ih, Nat.add_assoc]

mutual
/-- Strict ordering `≺` on principal terms (Carlson 2017 Def. 1.2). -/
def PTerm.lt : PTerm → PTerm → Bool
  | .D u a, .D v b => if u < v then true else if u = v then Term.lt a b else false

/-- Strict lexicographic ordering `≺` on general terms (Carlson 2017 Def. 1.2). -/
def Term.lt : Term → Term → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if PTerm.lt a b then true else if a = b then Term.lt as bs else false
end

/-- `a ≺ b` on principal terms. -/
def PLT (a b : PTerm) : Prop := PTerm.lt a b = true
/-- `a ≼ b` on principal terms. -/
def PLE (a b : PTerm) : Prop := PLT a b ∨ a = b
/-- `a ≺ b` on general terms. -/
def TLT (a b : Term) : Prop := Term.lt a b = true
/-- `a ≼ b` on general terms. -/
def TLE (a b : Term) : Prop := TLT a b ∨ a = b

instance (a b : PTerm) : Decidable (PLT a b) := inferInstanceAs (Decidable (PTerm.lt a b = true))
instance (a b : PTerm) : Decidable (PLE a b) := inferInstanceAs (Decidable (PLT a b ∨ a = b))
instance (a b : Term) : Decidable (TLT a b) := inferInstanceAs (Decidable (Term.lt a b = true))
instance (a b : Term) : Decidable (TLE a b) := inferInstanceAs (Decidable (TLT a b ∨ a = b))

theorem PLT_iff (u v : OrdIdx) (a b : Term) :
    PLT (.D u a) (.D v b) ↔ u < v ∨ (u = v ∧ TLT a b) := by
  unfold PLT TLT PTerm.lt
  by_cases huv : u < v
  · simp [huv]
  · by_cases heq : u = v
    · simp [heq]
    · simp [huv, heq]

theorem TLT_cons_cons (a b : PTerm) (as bs : Term) :
    TLT (a :: as) (b :: bs) ↔ PLT a b ∨ (a = b ∧ TLT as bs) := by
  change (if PTerm.lt a b then true else if a = b then Term.lt as bs else false) = true ↔
    PLT a b ∨ (a = b ∧ TLT as bs)
  unfold PLT TLT
  by_cases hab : PTerm.lt a b = true
  · simp [hab]
  · by_cases heq : a = b
    · simp [heq]
    · simp [hab, heq]

theorem TLT_nil_cons (b : PTerm) (bs : Term) : TLT [] (b :: bs) := by
  simp [TLT, Term.lt]

theorem not_TLT_nil (a : Term) : ¬ TLT a [] := by
  cases a <;> simp [TLT, Term.lt]

/-- Strict linear order axioms for `PLT` and `TLT`, proved by strong induction on weight. -/
theorem plt_tlt_irrefl_aux : ∀ n,
    (∀ a : PTerm, a.wt ≤ n → ¬ PLT a a) ∧
    (∀ a : Term, Term.wt a ≤ n → ¬ TLT a a) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun a ha => by cases a; simp [PTerm.wt] at ha, fun a ha => ?_⟩
    cases a with
    | nil => exact not_TLT_nil []
    | cons x xs => simp [Term.wt] at ha
  | succ n ih =>
    constructor
    · intro a ha hlt
      cases a with
      | D u as =>
        simp only [PTerm.wt] at ha
        rw [PLT_iff] at hlt
        rcases hlt with h | ⟨_, h⟩
        · exact OrdIdx.lt_irrefl u h
        · exact ih.2 as (by omega) h
    · intro a ha hlt
      cases a with
      | nil => exact not_TLT_nil [] hlt
      | cons x xs =>
        simp only [Term.wt] at ha
        rw [TLT_cons_cons] at hlt
        rcases hlt with h | ⟨_, h⟩
        · exact ih.1 x (by omega) h
        · exact ih.2 xs (by omega) h

theorem PLT_irrefl (a : PTerm) : ¬ PLT a a := (plt_tlt_irrefl_aux a.wt).1 a le_rfl
theorem TLT_irrefl (a : Term) : ¬ TLT a a := (plt_tlt_irrefl_aux (Term.wt a)).2 a le_rfl

theorem plt_tlt_trans_aux : ∀ n,
    (∀ a b c : PTerm, a.wt + b.wt + c.wt ≤ n → PLT a b → PLT b c → PLT a c) ∧
    (∀ a b c : Term, Term.wt a + Term.wt b + Term.wt c ≤ n → TLT a b → TLT b c → TLT a c) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun a _ _ h => by cases a; simp [PTerm.wt] at h, fun a b _ h h1 _ => ?_⟩
    cases b with
    | nil => exact False.elim (not_TLT_nil a h1)
    | cons x xs => simp [Term.wt] at h
  | succ n ih =>
    constructor
    · intro a b c h h1 h2
      cases a with | D u as =>
      cases b with | D v bs =>
      cases c with | D w cs =>
      simp only [PTerm.wt] at h
      rw [PLT_iff] at h1 h2 ⊢
      rcases h1 with h1 | ⟨rfl, h1⟩
      · rcases h2 with h2 | ⟨rfl, _⟩
        · exact Or.inl (OrdIdx.lt_trans h1 h2)
        · exact Or.inl h1
      · rcases h2 with h2 | ⟨rfl, h2⟩
        · exact Or.inl h2
        · exact Or.inr ⟨rfl, ih.2 as bs cs (by omega) h1 h2⟩
    · intro a b c h h1 h2
      cases a with
      | nil =>
        cases c with
        | nil => exact False.elim (not_TLT_nil b h2)
        | cons z zs => exact TLT_nil_cons z zs
      | cons x xs =>
        cases b with
        | nil => exact False.elim (not_TLT_nil (x :: xs) h1)
        | cons y ys =>
          cases c with
          | nil => exact False.elim (not_TLT_nil (y :: ys) h2)
          | cons z zs =>
            simp only [Term.wt] at h
            rw [TLT_cons_cons] at h1 h2 ⊢
            rcases h1 with h1 | ⟨rfl, h1⟩
            · rcases h2 with h2 | ⟨rfl, _⟩
              · exact Or.inl (ih.1 x y z (by omega) h1 h2)
              · exact Or.inl h1
            · rcases h2 with h2 | ⟨rfl, h2⟩
              · exact Or.inl h2
              · exact Or.inr ⟨rfl, ih.2 xs ys zs (by omega) h1 h2⟩

theorem PLT_trans {a b c : PTerm} (h1 : PLT a b) (h2 : PLT b c) : PLT a c :=
  (plt_tlt_trans_aux _).1 a b c le_rfl h1 h2

theorem TLT_trans {a b c : Term} (h1 : TLT a b) (h2 : TLT b c) : TLT a c :=
  (plt_tlt_trans_aux _).2 a b c le_rfl h1 h2

theorem plt_tlt_trichotomy_aux : ∀ n,
    (∀ a b : PTerm, a.wt + b.wt ≤ n → PLT a b ∨ a = b ∨ PLT b a) ∧
    (∀ a b : Term, Term.wt a + Term.wt b ≤ n → TLT a b ∨ a = b ∨ TLT b a) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun a _ h => by cases a; simp [PTerm.wt] at h, fun a b h => ?_⟩
    cases a with
    | nil =>
      cases b with
      | nil => exact Or.inr (Or.inl rfl)
      | cons y ys => exact Or.inl (TLT_nil_cons y ys)
    | cons x xs => simp [Term.wt] at h
  | succ n ih =>
    constructor
    · intro a b h
      cases a with | D u as =>
      cases b with | D v bs =>
      simp only [PTerm.wt] at h
      rcases OrdIdx.lt_trichotomy u v with huv | rfl | hvu
      · exact Or.inl ((PLT_iff _ _ _ _).2 (Or.inl huv))
      · rcases ih.2 as bs (by omega) with h1 | rfl | h2
        · exact Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, h1⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, h2⟩)))
      · exact Or.inr (Or.inr ((PLT_iff _ _ _ _).2 (Or.inl hvu)))
    · intro a b h
      cases a with
      | nil =>
        cases b with
        | nil => exact Or.inr (Or.inl rfl)
        | cons y ys => exact Or.inl (TLT_nil_cons y ys)
      | cons x xs =>
        cases b with
        | nil => exact Or.inr (Or.inr (TLT_nil_cons x xs))
        | cons y ys =>
          simp only [Term.wt] at h
          rcases ih.1 x y (by omega) with h1 | rfl | h2
          · exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inl h1))
          · rcases ih.2 xs ys (by omega) with h3 | rfl | h4
            · exact Or.inl ((TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, h3⟩))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ((TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, h4⟩)))
          · exact Or.inr (Or.inr ((TLT_cons_cons _ _ _ _).2 (Or.inl h2)))

theorem PLT_trichotomy (a b : PTerm) : PLT a b ∨ a = b ∨ PLT b a :=
  (plt_tlt_trichotomy_aux _).1 a b le_rfl

theorem TLT_trichotomy (a b : Term) : TLT a b ∨ a = b ∨ TLT b a :=
  (plt_tlt_trichotomy_aux _).2 a b le_rfl

theorem PLT_asymm {a b : PTerm} (h : PLT a b) : ¬ PLT b a :=
  fun h' => PLT_irrefl a (PLT_trans h h')

theorem TLT_asymm {a b : Term} (h : TLT a b) : ¬ TLT b a :=
  fun h' => TLT_irrefl a (TLT_trans h h')

theorem PLE_refl (a : PTerm) : PLE a a := Or.inr rfl
theorem TLE_refl (a : Term) : TLE a a := Or.inr rfl

theorem PLE_trans {a b c : PTerm} (h1 : PLE a b) (h2 : PLE b c) : PLE a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (PLT_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem TLE_trans {a b c : Term} (h1 : TLE a b) (h2 : TLE b c) : TLE a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (TLT_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem PLE_antisymm {a b : PTerm} (h1 : PLE a b) (h2 : PLE b a) : a = b := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact False.elim (PLT_asymm h1 h2)
    · rfl
  · rfl

theorem TLE_antisymm {a b : Term} (h1 : TLE a b) (h2 : TLE b a) : a = b := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact False.elim (TLT_asymm h1 h2)
    · rfl
  · rfl

theorem PLT_of_ord_lt {a b : PTerm} (h : a.ord < b.ord) : PLT a b := by
  cases a; cases b; exact (PLT_iff _ _ _ _).2 (Or.inl h)

theorem ord_le_of_PLE {a b : PTerm} (h : PLE a b) : a.ord ≤ b.ord := by
  rcases h with h | rfl
  · cases a; cases b
    rw [PLT_iff] at h
    rcases h with h | ⟨rfl, _⟩
    · exact Or.inl h
    · exact Or.inr rfl
  · exact OrdIdx.le_refl _

theorem TLT_of_ord_lt {a b : Term} (h : Term.ord a < Term.ord b) : TLT a b := by
  cases a with
  | nil =>
    cases b with
    | nil => exact False.elim (OrdIdx.lt_irrefl _ h)
    | cons y ys => exact TLT_nil_cons y ys
  | cons x xs =>
    cases b with
    | nil =>
      cases x with | D u _ =>
      cases u <;> simp [Term.ord, PTerm.ord] at h
    | cons y ys =>
      exact (TLT_cons_cons _ _ _ _).2 (Or.inl (PLT_of_ord_lt h))

theorem TLT_append_left {p q : Term} (hq : q ≠ []) : TLT p (p ++ q) := by
  induction p with
  | nil =>
    cases q with
    | nil => exact False.elim (hq rfl)
    | cons y ys => exact TLT_nil_cons y ys
  | cons x xs ih =>
    exact (TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, ih⟩)

theorem TLT_append_cancel {p q1 q2 : Term} (h : TLT q1 q2) : TLT (p ++ q1) (p ++ q2) := by
  induction p with
  | nil => exact h
  | cons x xs ih => exact (TLT_cons_cons _ _ _ _).2 (Or.inr ⟨rfl, ih⟩)

theorem TLE_append_cancel {p q1 q2 : Term} (h : TLE q1 q2) : TLE (p ++ q1) (p ++ q2) := by
  rcases h with h | rfl
  · exact Or.inl (TLT_append_cancel h)
  · exact Or.inr rfl

theorem prefix_of_TLE_of_TLT_append {p c q : Term} (h1 : TLE p c) (h2 : TLT c (p ++ q)) :
    ∃ r, c = p ++ r := by
  induction p generalizing c with
  | nil => exact ⟨c, rfl⟩
  | cons x xs ih =>
    cases c with
    | nil =>
      rcases h1 with h1 | h1
      · exact False.elim (not_TLT_nil _ h1)
      · exact False.elim (List.cons_ne_nil _ _ h1)
    | cons y ys =>
      have hxy : x = y := by
        rcases h1 with h1 | h1
        · rw [TLT_cons_cons] at h1
          rcases h1 with hlt | ⟨rfl, _⟩
          · rw [List.cons_append, TLT_cons_cons] at h2
            rcases h2 with h2 | ⟨rfl, _⟩
            · exact False.elim (PLT_asymm hlt h2)
            · exact False.elim (PLT_irrefl _ hlt)
          · rfl
        · injection h1
      subst hxy
      have h1' : TLE xs ys := by
        rcases h1 with h1 | h1
        · rw [TLT_cons_cons] at h1
          rcases h1 with hlt | ⟨_, h1'⟩
          · exact False.elim (PLT_irrefl _ hlt)
          · exact Or.inl h1'
        · injection h1 with _ hys; exact Or.inr hys
      have h2' : TLT ys (xs ++ q) := by
        rw [List.cons_append, TLT_cons_cons] at h2
        rcases h2 with hlt | ⟨_, h2'⟩
        · exact False.elim (PLT_irrefl _ hlt)
        · exact h2'
      obtain ⟨r, rfl⟩ := ih h1' h2'
      exact ⟨r, rfl⟩

/-! #### `G_u`, `OT`, `OT(u)`, and `u`-subterms (Carlson 2017 Defs. 1.3–1.4, 3.3, Lemmas 3.1–3.4, 4.2) -/

mutual
/-- `G_u(a)` for principal `a` (Carlson 2017 Def. 1.3). -/
def PTerm.G (u : OrdIdx) : PTerm → List Term
  | .D v a => if v < u then [] else a :: Term.G u a

/-- `G_u(a)` for general `a` (Carlson 2017 Def. 1.3). -/
def Term.G (u : OrdIdx) : Term → List Term
  | [] => []
  | a :: as => a.G u ++ Term.G u as
end

theorem Term.G_append (u : OrdIdx) (a b : Term) : Term.G u (a ++ b) = Term.G u a ++ Term.G u b := by
  induction a with
  | nil => simp [Term.G]
  | cons x xs ih => simp [Term.G, ih, List.append_assoc]

theorem G_mono_aux : ∀ n,
    (∀ a : PTerm, a.wt ≤ n → ∀ u v, u ≤ v → ∀ c ∈ a.G v, c ∈ a.G u) ∧
    (∀ a : Term, Term.wt a ≤ n → ∀ u v, u ≤ v → ∀ c ∈ Term.G v a, c ∈ Term.G u a) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun a ha => by cases a; simp [PTerm.wt] at ha, fun a ha u v huv c hc => ?_⟩
    cases a with
    | nil => simp [Term.G] at hc
    | cons x xs => simp [Term.wt] at ha
  | succ n ih =>
    constructor
    · intro a ha u v huv c hc
      cases a with | D w as =>
      simp only [PTerm.wt] at ha
      simp only [PTerm.G] at hc ⊢
      split_ifs at hc with hwv
      · simp at hc
      · have hwu : ¬ (w < u) := fun h => hwv (by
          rcases huv with h1 | rfl
          · exact OrdIdx.lt_trans h h1
          · exact h)
        rw [if_neg hwu]
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.2 as (by omega) u v huv c hc')
    · intro a ha u v huv c hc
      cases a with
      | nil => simp [Term.G] at hc
      | cons x xs =>
        simp only [Term.wt] at ha
        simp only [Term.G, List.mem_append] at hc ⊢
        rcases hc with hc | hc
        · exact Or.inl (ih.1 x (by omega) u v huv c hc)
        · exact Or.inr (ih.2 xs (by omega) u v huv c hc)

theorem Term.G_mono {u v : OrdIdx} (huv : u ≤ v) {a : Term} {c : Term}
    (hc : c ∈ Term.G v a) : c ∈ Term.G u a :=
  (G_mono_aux (Term.wt a)).2 a le_rfl u v huv c hc

theorem G_len_lt_aux : ∀ n,
    (∀ a : PTerm, a.wt ≤ n → ∀ u c, c ∈ a.G u → Term.len c < a.len) ∧
    (∀ a : Term, Term.wt a ≤ n → ∀ u c, c ∈ Term.G u a → Term.len c < Term.len a) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun a ha => by cases a; simp [PTerm.wt] at ha, fun a ha u c hc => ?_⟩
    cases a with
    | nil => simp [Term.G] at hc
    | cons x xs => simp [Term.wt] at ha
  | succ n ih =>
    constructor
    · intro a ha u c hc
      cases a with | D v as =>
      simp only [PTerm.wt] at ha
      simp only [PTerm.len]
      simp only [PTerm.G] at hc
      split_ifs at hc with hvu
      · simp at hc
      · rcases List.mem_cons.mp hc with rfl | hc'
        · omega
        · have := ih.2 as (by omega) u c hc'; omega
    · intro a ha u c hc
      cases a with
      | nil => simp [Term.G] at hc
      | cons x xs =>
        simp only [Term.wt] at ha
        simp only [Term.len]
        have hx := x.len_pos
        simp only [Term.G, List.mem_append] at hc
        rcases hc with hc | hc
        · have := ih.1 x (by omega) u c hc; omega
        · have := ih.2 xs (by omega) u c hc; omega

theorem Term.G_len_lt {u : OrdIdx} {a c : Term} (hc : c ∈ Term.G u a) :
    Term.len c < Term.len a :=
  (G_len_lt_aux (Term.wt a)).2 a le_rfl u c hc

/-- Descending list of principal terms: `a_0 ≽ a_1 ≽ … ≽ a_n`. -/
def IsDesc : Term → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => PLE b a ∧ IsDesc (b :: rest)

theorem isDesc_head_ge {a : PTerm} {as : Term} (hd : IsDesc (a :: as)) :
    ∀ b ∈ as, PLE b a := by
  induction as generalizing a with
  | nil => intro b hb; simp at hb
  | cons x xs ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hd.1
    · exact PLE_trans (ih hd.2 b hb') hd.1

theorem isDesc_append_left {p q : Term} (h : IsDesc (p ++ q)) : IsDesc p := by
  induction p with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys => exact ⟨h.1, ih h.2⟩

theorem isDesc_append_right {p q : Term} (h : IsDesc (p ++ q)) : IsDesc q := by
  induction p with
  | nil => exact h
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases q with
      | nil => trivial
      | cons z zs => exact h.2
    | cons y ys => exact ih h.2

mutual
/-- Principal ordinal terms `P ∩ OT` (Carlson 2017 Def. 1.4). -/
def IsOTP : PTerm → Prop
  | .D u a => IsOT a ∧ ∀ c ∈ Term.G u a, TLT c a

/-- General ordinal terms `OT` (Carlson 2017 Def. 1.4). -/
def IsOT : Term → Prop
  | [] => True
  | a :: as => IsOTP a ∧ IsOT as ∧ (∀ b ∈ as, PLE b a)
end

theorem isOT_isDesc {a : Term} (h : IsOT a) : IsDesc a := by
  induction a with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      exact ⟨h.2.2 y List.mem_cons_self, ih h.2.1⟩

theorem isOT_mem {a : Term} (h : IsOT a) {x : PTerm} (hx : x ∈ a) : IsOTP x := by
  induction a with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact ih h.2.1 hx'

theorem isOT_append_left {p q : Term} (h : IsOT (p ++ q)) : IsOT p := by
  induction p with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h.1, ih h.2.1, fun b hb => h.2.2 b (List.mem_append_left q hb)⟩

theorem isOT_append_right {p q : Term} (h : IsOT (p ++ q)) : IsOT q := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact ih h.2.1

/-- **Carlson (2017) Lemma 3.1**: if `D_u a ∈ OT` and `u ≤ v`, then `D_v a ∈ OT`. -/
theorem lemma_3_1 {u v : OrdIdx} {a : Term} (h : IsOTP (.D u a)) (huv : u ≤ v) :
    IsOTP (.D v a) :=
  ⟨h.1, fun c hc => h.2 c (Term.G_mono huv hc)⟩

/-- **Carlson (2017) Lemma 3.2**: if `D_u (p ++ q) ∈ OT`, then `D_u p ∈ OT`. -/
theorem lemma_3_2 {u : OrdIdx} {p q : Term} (h : IsOTP (.D u (p ++ q))) :
    IsOTP (.D u p) := by
  refine ⟨isOT_append_left h.1, fun c hc => ?_⟩
  rcases TLT_trichotomy c p with hlt | heq | hgt
  · exact hlt
  · subst heq
    exact False.elim (Nat.lt_irrefl _ (Term.G_len_lt hc))
  · have hc_pq : c ∈ Term.G u (p ++ q) := by
      rw [Term.G_append]; exact List.mem_append_left _ hc
    have hlt_pq : TLT c (p ++ q) := h.2 c hc_pq
    obtain ⟨r, rfl⟩ := prefix_of_TLE_of_TLT_append (Or.inl hgt) hlt_pq
    have hlen := Term.G_len_lt hc
    rw [Term.len_append] at hlen
    omega

mutual
/-- All `D_v` subscripts occurring in a principal term are `< w`. -/
def PTerm.SubscriptsLt (w : OrdIdx) : PTerm → Prop
  | .D v a => v < w ∧ Term.SubscriptsLt w a

/-- All `D_v` subscripts occurring in a general term are `< w`. -/
def Term.SubscriptsLt (w : OrdIdx) : Term → Prop
  | [] => True
  | a :: as => a.SubscriptsLt w ∧ Term.SubscriptsLt w as
end

/-- `OT(w)`: ordinal terms whose `D_v` subscripts are all `< w` (Carlson 2017 Def. 1.4). -/
abbrev IsOTPBelow (w : OrdIdx) (a : PTerm) : Prop := IsOTP a ∧ a.SubscriptsLt w
abbrev IsOTBelow (w : OrdIdx) (a : Term) : Prop := IsOT a ∧ Term.SubscriptsLt w a

theorem Term.subscriptsLt_append {w : OrdIdx} {p q : Term} :
    Term.SubscriptsLt w (p ++ q) ↔ Term.SubscriptsLt w p ∧ Term.SubscriptsLt w q := by
  induction p with
  | nil => simp [Term.SubscriptsLt]
  | cons x xs ih => simp [Term.SubscriptsLt, ih, and_assoc]

theorem Term.subscriptsLt_mem {w : OrdIdx} {a : Term} (h : Term.SubscriptsLt w a)
    {x : PTerm} (hx : x ∈ a) : x.SubscriptsLt w := by
  induction a with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact ih h.2 hx'

mutual
/-- `c` is a principal `u`-subterm of principal `a` (Carlson 2017 Def. 3.3). -/
def IsPUSubterm (u : OrdIdx) (c : PTerm) : PTerm → Prop
  | .D v a => c = .D v a ∨ (¬ (v < u) ∧ IsPUSubtermList u c a)

/-- `c` is a principal `u`-subterm of general `a`. -/
def IsPUSubtermList (u : OrdIdx) (c : PTerm) : Term → Prop
  | [] => False
  | a :: as => IsPUSubterm u c a ∨ IsPUSubtermList u c as
end

theorem isPUSubtermList_append {u : OrdIdx} {c : PTerm} {p q : Term} :
    IsPUSubtermList u c (p ++ q) ↔ IsPUSubtermList u c p ∨ IsPUSubtermList u c q := by
  induction p with
  | nil => simp [IsPUSubtermList]
  | cons x xs ih => simp [IsPUSubtermList, ih, or_assoc]

theorem isPUSubtermList_of_mem {u : OrdIdx} {c x : PTerm} {a : Term}
    (hx : x ∈ a) (hc : IsPUSubterm u c x) : IsPUSubtermList u c a := by
  induction a with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Or.inl hc
    · exact Or.inr (ih hx')

theorem isPUSubterm_mem_G_aux : ∀ n,
    (∀ a : PTerm, a.wt ≤ n → ∀ u v d, IsPUSubterm u (.D v d) a → ¬ (v < u) → d ∈ a.G u) ∧
    (∀ a : Term, Term.wt a ≤ n → ∀ u v d, IsPUSubtermList u (.D v d) a → ¬ (v < u) → d ∈ Term.G u a) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun a ha => by cases a; simp [PTerm.wt] at ha, fun a ha u v d h => ?_⟩
    cases a with
    | nil => cases h
    | cons x xs => simp [Term.wt] at ha
  | succ n ih =>
    constructor
    · intro a ha u v d h hvu
      cases a with | D w as =>
      simp only [PTerm.wt] at ha
      rcases h with heq | ⟨hwu, hsub⟩
      · injection heq with hw hd; subst hw hd
        simp [PTerm.G, hvu]
      · simp only [PTerm.G, if_neg hwu]
        exact List.mem_cons_of_mem _ (ih.2 as (by omega) u v d hsub hvu)
    · intro a ha u v d h hvu
      cases a with
      | nil => cases h
      | cons x xs =>
        simp only [Term.wt] at ha
        simp only [Term.G, List.mem_append]
        rcases h with h1 | h2
        · exact Or.inl (ih.1 x (by omega) u v d h1 hvu)
        · exact Or.inr (ih.2 xs (by omega) u v d h2 hvu)

/-- **Carlson (2017) Lemma 3.4**: if `D_u a ∈ OT` and `b` is a principal `u`-subterm of `D_u a`
of order `u`, then `b ≼ D_u a` (and if `b` is a `u`-subterm of `a`, then `b ≺ D_u a`). -/
theorem lemma_3_4_strict {u : OrdIdx} {a : Term} (h : IsOTP (.D u a))
    {b : PTerm} (hb : IsPUSubtermList u b a) (hord : b.ord = u) :
    PLT b (.D u a) := by
  cases b with | D v d =>
  simp only [PTerm.ord] at hord
  subst hord
  have hd : d ∈ Term.G v a :=
    (isPUSubterm_mem_G_aux (Term.wt a)).2 a le_rfl v v d hb (OrdIdx.lt_irrefl v)
  exact (PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, h.2 d hd⟩)

theorem lemma_3_4 {u : OrdIdx} {a : Term} (h : IsOTP (.D u a))
    {b : PTerm} (hb : IsPUSubterm u b (.D u a)) (hord : b.ord = u) :
    PLE b (.D u a) := by
  rcases hb with rfl | ⟨_, hb'⟩
  · exact PLE_refl _
  · exact Or.inl (lemma_3_4_strict h hb' hord)

/-- Helper for Lemma 4.2: if `a ∈ OT` has `ord(a) < w` and all `c ∈ G_0 a`
have `ord(c) < w`, then `SubscriptsLt w a`. -/
theorem subscriptsLt_of_G0_aux : ∀ k,
    (∀ a : PTerm, a.wt ≤ k → ∀ w : OrdIdx,
      IsOTP a → a.ord < w → (∀ c ∈ a.G (.fin 0), Term.ord c < w) → a.SubscriptsLt w) ∧
    (∀ a : Term, Term.wt a ≤ k → ∀ w : OrdIdx,
      IsOT a → Term.ord a < w → (∀ c ∈ Term.G (.fin 0) a, Term.ord c < w) → Term.SubscriptsLt w a) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun a ha => by cases a; simp [PTerm.wt] at ha, fun a ha w _ _ _ => ?_⟩
    cases a with
    | nil => trivial
    | cons x xs => simp [Term.wt] at ha
  | succ k ih =>
    constructor
    · intro a ha w hot hord hG
      cases a with | D v as =>
      simp only [PTerm.wt] at ha
      have hvw : v < w := hord
      have hv0 : ¬ (v < .fin 0) := by cases v <;> simp
      have hG' : ∀ c ∈ Term.G (.fin 0) as, Term.ord c < w := fun c hc =>
        hG c (by simp [PTerm.G, hv0, hc])
      have has_ord : Term.ord as < w := hG as (by simp [PTerm.G, hv0])
      exact ⟨hvw, ih.2 as (by omega) w hot.1 has_ord hG'⟩
    · intro a ha w hot hord hG
      cases a with
      | nil => trivial
      | cons x xs =>
        simp only [Term.wt] at ha
        have hx_ord : x.ord < w := hord
        have hx_G : ∀ c ∈ x.G (.fin 0), Term.ord c < w := fun c hc =>
          hG c (by simp [Term.G, hc])
        have hxs_G : ∀ c ∈ Term.G (.fin 0) xs, Term.ord c < w := fun c hc =>
          hG c (by simp [Term.G, hc])
        have hxs_ord : Term.ord xs < w := by
          cases xs with
          | nil =>
            cases w with
            | fin m =>
              cases x with | D v _ =>
              cases v with
              | fin r =>
                simp only [PTerm.ord, OrdIdx.fin_lt_fin] at hx_ord
                simp [Term.ord]; omega
              | omega => exact False.elim (OrdIdx.not_omega_lt _ hx_ord)
            | omega => exact OrdIdx.fin_lt_omega 0
          | cons y ys =>
            have hyx : y.ord ≤ x.ord := ord_le_of_PLE (hot.2.2 y List.mem_cons_self)
            rcases hyx with h1 | h2
            · exact OrdIdx.lt_trans h1 hx_ord
            · rw [Term.ord, h2]; exact hx_ord
        exact ⟨ih.1 x (by omega) w hot.1 hx_ord hx_G, ih.2 xs (by omega) w hot.2.1 hxs_ord hxs_G⟩

theorem ord_lt_of_TLT_D_zero {a : Term} {w : OrdIdx} (hw : .fin 0 < w)
    (h : TLT a [.D w []]) : Term.ord a < w := by
  cases a with
  | nil => exact hw
  | cons x xs =>
    rw [TLT_cons_cons] at h
    rcases h with hlt | ⟨rfl, hlt⟩
    · cases x with | D v as =>
      rw [PLT_iff] at hlt
      rcases hlt with hv | ⟨_, has⟩
      · exact hv
      · exact False.elim (not_TLT_nil as has)
    · exact False.elim (not_TLT_nil xs hlt)

theorem ord_le_of_TLT {a b : Term} (h : TLT a b) : Term.ord a ≤ Term.ord b := by
  cases a with
  | nil =>
    cases b with
    | nil => exact OrdIdx.le_refl _
    | cons y ys =>
      cases y with | D v _ =>
      cases v with
      | fin m =>
        cases m with
        | zero => exact OrdIdx.le_refl _
        | succ m => exact Or.inl ((OrdIdx.fin_lt_fin 0 (m + 1)).2 (Nat.zero_lt_succ m))
      | omega => exact Or.inl (OrdIdx.fin_lt_omega 0)
  | cons x xs =>
    cases b with
    | nil => exact False.elim (not_TLT_nil _ h)
    | cons y ys =>
      rw [TLT_cons_cons] at h
      rcases h with hlt | ⟨rfl, _⟩
      · exact ord_le_of_PLE (Or.inl hlt)
      · exact OrdIdx.le_refl _

/-- **Carlson (2017) Lemma 4.2(1)**: if `D_0 a ∈ OT` and `ord(a) < w` (with `0 < w`),
then `D_0 a ∈ OT(w)`. -/
theorem lemma_4_2_1 {a : Term} {w : OrdIdx} (hw : .fin 0 < w)
    (hot : IsOTP (.D (.fin 0) a)) (hord : Term.ord a < w) :
    IsOTPBelow w (.D (.fin 0) a) := by
  refine ⟨hot, hw, ?_⟩
  refine (subscriptsLt_of_G0_aux (Term.wt a)).2 a le_rfl w hot.1 hord (fun c hc => ?_)
  have hlt : TLT c a := hot.2 c hc
  have hle : Term.ord c ≤ Term.ord a := ord_le_of_TLT hlt
  rcases hle with h1 | h2
  · exact OrdIdx.lt_trans h1 hord
  · rw [h2]; exact hord

/-- **Carlson (2017) Lemma 4.2(2) & (3)**: if `a ∈ OT` and `a ≺ D_0 D_w 0` (`0 < w`),
then `ord(a) = 0` and `a ∈ OT(w)`. -/
theorem lemma_4_2_gen {a : Term} {w : OrdIdx} (hw : .fin 0 < w)
    (hot : IsOT a) (hlt : TLT a [.D (.fin 0) [.D w []]]) :
    Term.ord a = .fin 0 ∧ IsOTBelow w a := by
  have hord0 : ∀ x ∈ a, x.ord = .fin 0 ∧ IsOTPBelow w x := by
    cases a with
    | nil => intro x hx; simp at hx
    | cons x0 xs =>
      have hx0_lt : PLT x0 (.D (.fin 0) [.D w []]) := by
        rw [TLT_cons_cons] at hlt
        rcases hlt with h1 | ⟨rfl, h2⟩
        · exact h1
        · exact False.elim (not_TLT_nil xs h2)
      intro x hx
      have hx_lt : PLT x (.D (.fin 0) [.D w []]) := by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hx0_lt
        · rcases hot.2.2 x hx' with h1 | rfl
          · exact PLT_trans h1 hx0_lt
          · exact hx0_lt
      cases x with | D v b =>
      rw [PLT_iff] at hx_lt
      rcases hx_lt with hv | ⟨rfl, hb⟩
      · cases v <;> simp at hv
      · refine ⟨rfl, lemma_4_2_1 hw (isOT_mem hot hx) (ord_lt_of_TLT_D_zero hw hb)⟩
  refine ⟨?_, hot, ?_⟩
  · cases a with
    | nil => rfl
    | cons x xs => exact (hord0 x List.mem_cons_self).1
  · induction a with
    | nil => trivial
    | cons x xs ih =>
      exact ⟨(hord0 x List.mem_cons_self).2.2,
        ih hot.2.1 (by
          cases xs with
          | nil => exact TLT_nil_cons _ _
          | cons y ys =>
            exact (TLT_cons_cons _ _ _ _).2 (Or.inl (by
              have hy := hot.2.2 y List.mem_cons_self
              rw [TLT_cons_cons] at hlt
              rcases hlt with h1 | ⟨rfl, h2⟩
              · rcases hy with h3 | rfl
                · exact PLT_trans h3 h1
                · exact h1
              · exact False.elim (not_TLT_nil _ h2))))
        (fun z hz => hord0 z (List.mem_cons_of_mem _ hz))⟩

theorem lemma_4_2_2 {a : Term} {n : ℕ}
    (hot : IsOT a) (hlt : TLT a [.D (.fin 0) [.D (.fin (n + 1)) []]]) :
    Term.ord a = .fin 0 ∧ IsOTBelow (.fin (n + 1)) a :=
  lemma_4_2_gen ((OrdIdx.fin_lt_fin 0 (n + 1)).2 (Nat.zero_lt_succ n)) hot hlt

theorem lemma_4_2_3 {a : Term}
    (hot : IsOT a) (hlt : TLT a [.D (.fin 0) [.D .omega []]]) :
    Term.ord a = .fin 0 ∧ IsOTBelow .omega a :=
  lemma_4_2_gen (OrdIdx.fin_lt_omega 0) hot hlt

end BuchholzNotations

/-! ### 2. Monotone Double Forests & Trees (`M2F`, `M2T`) and Collapsing (Carlson 2017 §2) -/

section MonotoneDoubleForests

/-- A finite monotone double forest `((Fin n, ≤₁, ≤₂), δ)` (Carlson 2017 Def. 2.1). -/
structure M2F where
  n : ℕ
  le1 : Fin n → Fin n → Prop
  le2 : Fin n → Fin n → Prop
  delta : Fin n → ℕ
  le1_refl : ∀ x, le1 x x
  le1_antisymm : ∀ x y, le1 x y → le1 y x → x = y
  le1_trans : ∀ x y z, le1 x y → le1 y z → le1 x z
  le1_forest : ∀ x y z, le1 x z → le1 y z → le1 x y ∨ le1 y x
  le2_refl : ∀ x, le2 x x
  le2_sub : ∀ x y, le2 x y → le1 x y
  le2_trans : ∀ x y z, le2 x y → le2 y z → le2 x z
  le2_respects : ∀ x y z, le1 x y → le1 y z → le2 x z → le2 x y
  delta_anti : ∀ x y, le1 x y → delta y ≤ delta x
  delta_eq_of_le2 : ∀ x y, le2 x y → delta x = delta y

/-- A finite monotone double tree: `M2F` whose `≤₁` has a least element `root` (Carlson 2017 Def. 2.1). -/
structure M2T extends M2F where
  root : Fin n
  root_le1 : ∀ y, le1 root y

/-- Order of a monotone double tree: `ord(T) = δ(root)` (Carlson 2017 Def. 2.1). -/
def M2T.ord (T : M2T) : ℕ := T.delta T.root

theorem M2T.delta_le_ord (T : M2T) (y : Fin T.n) : T.delta y ≤ T.ord :=
  T.delta_anti T.root y (T.root_le1 y)

theorem M2T.n_pos (T : M2T) : 0 < T.n := Nat.lt_of_le_of_lt (Nat.zero_le _) T.root.isLt

/-- A covering `h : A → B` of monotone double forests (Carlson 2017 Def. 2.2). -/
structure M2FCov (A B : M2F) where
  fn : Fin A.n → Fin B.n
  inj : Function.Injective fn
  map_le1 : ∀ x y, A.le1 x y → B.le1 (fn x) (fn y)
  map_le2 : ∀ x y, A.le2 x y → B.le2 (fn x) (fn y)
  map_delta : ∀ x, A.delta x ≤ B.delta (fn x)

/-- `A ≼_c B`: existence of a covering of `A` into `B`. -/
def Covers (A B : M2F) : Prop := Nonempty (M2FCov A B)

/-- Isomorphism of monotone double forests. -/
structure M2FIso (A B : M2F) where
  equiv : Fin A.n ≃ Fin B.n
  map_le1 : ∀ x y, A.le1 x y ↔ B.le1 (equiv x) (equiv y)
  map_le2 : ∀ x y, A.le2 x y ↔ B.le2 (equiv x) (equiv y)
  map_delta : ∀ x, A.delta x = B.delta (equiv x)

def M2FIso.symm {A B : M2F} (e : M2FIso A B) : M2FIso B A where
  equiv := e.equiv.symm
  map_le1 x y := by
    have := e.map_le1 (e.equiv.symm x) (e.equiv.symm y)
    simpa using this.symm
  map_le2 x y := by
    have := e.map_le2 (e.equiv.symm x) (e.equiv.symm y)
    simpa using this.symm
  map_delta x := by
    have := e.map_delta (e.equiv.symm x)
    simpa using this.symm

def M2FIso.toCov {A B : M2F} (e : M2FIso A B) : M2FCov A B where
  fn := e.equiv
  inj := e.equiv.injective
  map_le1 x y h := (e.map_le1 x y).1 h
  map_le2 x y h := (e.map_le2 x y).1 h
  map_delta x := (e.map_delta x).le

theorem Covers.refl (A : M2F) : Covers A A :=
  ⟨⟨id, Function.injective_id, fun _ _ h => h, fun _ _ h => h, fun _ => le_rfl⟩⟩

theorem Covers.trans {A B C : M2F} (h1 : Covers A B) (h2 : Covers B C) : Covers A C := by
  rcases h1 with ⟨f⟩; rcases h2 with ⟨g⟩
  exact ⟨⟨g.fn ∘ f.fn, g.inj.comp f.inj,
    fun x y h => g.map_le1 _ _ (f.map_le1 x y h),
    fun x y h => g.map_le2 _ _ (f.map_le2 x y h),
    fun x => le_trans (f.map_delta x) (g.map_delta (f.fn x))⟩⟩

theorem Covers.card_le {A B : M2F} (h : Covers A B) : A.n ≤ B.n := by
  rcases h with ⟨f⟩
  have := Fintype.card_le_of_injective f.fn f.inj
  simpa using this

theorem Covers.ord_le {A B : M2T} (h : Covers A.toM2F B.toM2F) : A.ord ≤ B.ord := by
  rcases h with ⟨f⟩
  exact le_trans (f.map_delta A.root) (B.delta_le_ord (f.fn A.root))

/-- Singleton monotone double tree of order `u`. -/
def M2T.singleton (u : ℕ) : M2T where
  n := 1
  le1 _ _ := True
  le2 _ _ := True
  delta _ := u
  le1_refl _ := trivial
  le1_antisymm x y _ _ := Subsingleton.elim x y
  le1_trans _ _ _ _ _ := trivial
  le1_forest _ _ _ _ _ := Or.inl trivial
  le2_refl _ := trivial
  le2_sub _ _ _ := trivial
  le2_trans _ _ _ _ _ := trivial
  le2_respects _ _ _ _ _ _ := trivial
  delta_anti _ _ _ := le_rfl
  delta_eq_of_le2 _ _ _ := rfl
  root := ⟨0, Nat.zero_lt_one⟩
  root_le1 _ := trivial

/-- Empty monotone double forest. -/
def M2F.empty : M2F where
  n := 0
  le1 x := Fin.elim0 x
  le2 x := Fin.elim0 x
  delta x := Fin.elim0 x
  le1_refl x := Fin.elim0 x
  le1_antisymm x := Fin.elim0 x
  le1_trans x := Fin.elim0 x
  le1_forest x := Fin.elim0 x
  le2_refl x := Fin.elim0 x
  le2_sub x := Fin.elim0 x
  le2_trans x := Fin.elim0 x
  le2_respects x := Fin.elim0 x
  delta_anti x := Fin.elim0 x
  delta_eq_of_le2 x := Fin.elim0 x

/-- Binary disjoint union `A ⊕ B` of two monotone double forests. -/
def M2F.dsum2 (A B : M2F) : M2F where
  n := A.n + B.n
  le1 x y :=
    match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
    | .inl a1, .inl a2 => A.le1 a1 a2
    | .inr b1, .inr b2 => B.le1 b1 b2
    | _, _ => False
  le2 x y :=
    match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
    | .inl a1, .inl a2 => A.le2 a1 a2
    | .inr b1, .inr b2 => B.le2 b1 b2
    | _, _ => False
  delta x :=
    match finSumFinEquiv.symm x with
    | .inl a => A.delta a
    | .inr b => B.delta b
  le1_refl x := by
    cases finSumFinEquiv.symm x with
    | inl a => exact A.le1_refl a
    | inr b => exact B.le1_refl b
  le1_antisymm x y h1 h2 := by
    apply finSumFinEquiv.symm.injective
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
      simp [hx, hy] at h1 h2
    · exact congrArg Sum.inl (A.le1_antisymm _ _ h1 h2)
    · exact congrArg Sum.inr (B.le1_antisymm _ _ h1 h2)
  le1_trans x y z h1 h2 := by
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
      cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 ⊢
    · exact A.le1_trans _ _ _ h1 h2
    · exact B.le1_trans _ _ _ h1 h2
  le1_forest x y z h1 h2 := by
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
      cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 ⊢
    · exact A.le1_forest _ _ _ h1 h2
    · exact B.le1_forest _ _ _ h1 h2
  le2_refl x := by
    cases finSumFinEquiv.symm x with
    | inl a => exact A.le2_refl a
    | inr b => exact B.le2_refl b
  le2_sub x y h := by
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
      simp [hx, hy] at h ⊢
    · exact A.le2_sub _ _ h
    · exact B.le2_sub _ _ h
  le2_trans x y z h1 h2 := by
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
      cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 ⊢
    · exact A.le2_trans _ _ _ h1 h2
    · exact B.le2_trans _ _ _ h1 h2
  le2_respects x y z h1 h2 h3 := by
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
      cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 h3 ⊢
    · exact A.le2_respects _ _ _ h1 h2 h3
    · exact B.le2_respects _ _ _ h1 h2 h3
  delta_anti x y h := by
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
      simp [hx, hy] at h ⊢
    · exact A.delta_anti _ _ h
    · exact B.delta_anti _ _ h
  delta_eq_of_le2 x y h := by
    cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
      simp [hx, hy] at h ⊢
    · exact A.delta_eq_of_le2 _ _ h
    · exact B.delta_eq_of_le2 _ _ h

/-- Disjoint union `⊕(T_1, …, T_m)` of a list of monotone double forests (Carlson 2017 Def. 2.6, Lemma 2.7). -/
def M2F.dsum : List M2F → M2F
  | [] => M2F.empty
  | A :: L => M2F.dsum2 A (M2F.dsum L)

theorem M2F.dsum_n (L : List M2F) : (M2F.dsum L).n = (L.map M2F.n).sum := by
  induction L with
  | nil => rfl
  | cons A L ih => simp [M2F.dsum, M2F.dsum2, ih]

/-- Left and right canonical embeddings into `dsum2 A B`. -/
def M2F.dsum2Inl (A B : M2F) : M2FCov A (M2F.dsum2 A B) where
  fn a := finSumFinEquiv (.inl a)
  inj _ _ h := by simpa using finSumFinEquiv.injective h
  map_le1 x y h := by simp [M2F.dsum2, h]
  map_le2 x y h := by simp [M2F.dsum2, h]
  map_delta x := by simp [M2F.dsum2]

def M2F.dsum2Inr (A B : M2F) : M2FCov B (M2F.dsum2 A B) where
  fn b := finSumFinEquiv (.inr b)
  inj _ _ h := by simpa using finSumFinEquiv.injective h
  map_le1 x y h := by simp [M2F.dsum2, h]
  map_le2 x y h := by simp [M2F.dsum2, h]
  map_delta x := by simp [M2F.dsum2]

/-- Canonical embedding of the `i`-th summand into `dsum L`. -/
def M2F.dsumIn (L : List M2F) (i : Fin L.length) : M2FCov (L[i]) (M2F.dsum L) :=
  match L, i with
  | A :: _, ⟨0, _⟩ => M2F.dsum2Inl A _
  | A :: rest, ⟨k + 1, hk⟩ =>
    let inner := M2F.dsumIn rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    let r := M2F.dsum2Inr A (M2F.dsum rest)
    ⟨r.fn ∘ inner.fn, r.inj.comp inner.inj,
      fun x y h => r.map_le1 _ _ (inner.map_le1 x y h),
      fun x y h => r.map_le2 _ _ (inner.map_le2 x y h),
      fun x => le_trans (inner.map_delta x) (r.map_delta _)⟩

/-- Every point `x` of `dsum L` belongs to a unique summand `i : Fin L.length` with coordinate `a : Fin L[i].n`. -/
def M2F.dsumDecomp : (L : List M2F) → Fin (M2F.dsum L).n → Σ i : Fin L.length, Fin (L[i]).n
  | [], x => Fin.elim0 x
  | _ :: rest, x =>
    match finSumFinEquiv.symm x with
    | .inl a => ⟨⟨0, Nat.zero_lt_succ _⟩, a⟩
    | .inr y =>
      let ⟨⟨k, hk⟩, b⟩ := M2F.dsumDecomp rest y
      ⟨⟨k + 1, Nat.succ_lt_succ hk⟩, b⟩

theorem M2F.dsumIn_dsumDecomp (L : List M2F) (x : Fin (M2F.dsum L).n) :
    (M2F.dsumIn L (M2F.dsumDecomp L x).1).fn (M2F.dsumDecomp L x).2 = x := by
  induction L with
  | nil => exact Fin.elim0 x
  | cons A rest ih =>
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl a =>
      have hd : M2F.dsumDecomp (A :: rest) (finSumFinEquiv (.inl a)) = ⟨⟨0, Nat.zero_lt_succ _⟩, a⟩ := by
        simp [M2F.dsumDecomp]
      rw [hd]; rfl
    | inr y =>
      have hd : M2F.dsumDecomp (A :: rest) (finSumFinEquiv (.inr y)) =
          ⟨⟨(M2F.dsumDecomp rest y).1.val + 1, Nat.succ_lt_succ (M2F.dsumDecomp rest y).1.isLt⟩,
           (M2F.dsumDecomp rest y).2⟩ := by
        simp [M2F.dsumDecomp]
      rw [hd]
      simp only [M2F.dsumIn, M2F.dsum2Inr, Function.comp_apply]
      rw [ih y]

theorem M2F.dsumDecomp_dsumIn (L : List M2F) (i : Fin L.length) (a : Fin (L[i]).n) :
    M2F.dsumDecomp L ((M2F.dsumIn L i).fn a) = ⟨i, a⟩ := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons A rest ih =>
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => simp [M2F.dsumIn, M2F.dsum2Inl, M2F.dsumDecomp]
    | succ k =>
      simp only [M2F.dsumIn, M2F.dsum2Inr, Function.comp_apply, M2F.dsumDecomp,
        Equiv.symm_apply_apply]
      rw [ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ a]

theorem M2F.dsum_le1_in_idx {L : List M2F} {i j : Fin L.length} {a : Fin L[i].n} {b : Fin L[j].n}
    (h : (M2F.dsum L).le1 ((M2F.dsumIn L i).fn a) ((M2F.dsumIn L j).fn b)) : i = j := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons A rest ih =>
    rcases i with ⟨ki, hki⟩; rcases j with ⟨kj, hkj⟩
    cases ki <;> cases kj
    · rfl
    · simp [M2F.dsum, M2F.dsum2, M2F.dsumIn, M2F.dsum2Inl, M2F.dsum2Inr] at h
    · simp [M2F.dsum, M2F.dsum2, M2F.dsumIn, M2F.dsum2Inl, M2F.dsum2Inr] at h
    · simp only [M2F.dsum, M2F.dsum2, M2F.dsumIn, M2F.dsum2Inr, Function.comp_apply,
        Equiv.symm_apply_apply] at h
      have := ih h
      exact Fin.ext (congrArg (fun t : Fin rest.length => t.val + 1) this)

theorem M2F.dsum_le1_in_same {L : List M2F} (i : Fin L.length) (a b : Fin L[i].n) :
    (M2F.dsum L).le1 ((M2F.dsumIn L i).fn a) ((M2F.dsumIn L i).fn b) ↔ L[i].le1 a b := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons A rest ih =>
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => simp [M2F.dsum, M2F.dsum2, M2F.dsumIn, M2F.dsum2Inl]
    | succ k =>
      simp only [M2F.dsum, M2F.dsum2, M2F.dsumIn, M2F.dsum2Inr, Function.comp_apply,
        Equiv.symm_apply_apply]
      exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ a b

theorem M2F.dsum_le2_in_same {L : List M2F} (i : Fin L.length) (a b : Fin L[i].n) :
    (M2F.dsum L).le2 ((M2F.dsumIn L i).fn a) ((M2F.dsumIn L i).fn b) ↔ L[i].le2 a b := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons A rest ih =>
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => simp [M2F.dsum, M2F.dsum2, M2F.dsumIn, M2F.dsum2Inl]
    | succ k =>
      simp only [M2F.dsum, M2F.dsum2, M2F.dsumIn, M2F.dsum2Inr, Function.comp_apply,
        Equiv.symm_apply_apply]
      exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ a b

theorem M2F.dsum_delta_in {L : List M2F} (i : Fin L.length) (a : Fin L[i].n) :
    (M2F.dsum L).delta ((M2F.dsumIn L i).fn a) = L[i].delta a := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons A rest ih =>
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => simp [M2F.dsum, M2F.dsum2, M2F.dsumIn, M2F.dsum2Inl]
    | succ k =>
      simp only [M2F.dsum, M2F.dsum2, M2F.dsumIn, M2F.dsum2Inr, Function.comp_apply,
        Equiv.symm_apply_apply]
      exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ a

/-- A covering of a connected tree `T` into `dsum L` factors through a unique summand `L[j]`. -/
theorem cov_tree_dsum {T : M2T} {L : List M2F} (f : M2FCov T.toM2F (M2F.dsum L)) :
    ∃ j : Fin L.length, ∃ g : M2FCov T.toM2F (L[j]),
      ∀ x, f.fn x = (M2F.dsumIn L j).fn (g.fn x) := by
  let j := (M2F.dsumDecomp L (f.fn T.root)).1
  have hr : (M2F.dsumIn L j).fn (M2F.dsumDecomp L (f.fn T.root)).2 = f.fn T.root :=
    M2F.dsumIn_dsumDecomp L (f.fn T.root)
  have hex : ∀ x : Fin T.n, ∃ a : Fin (L[j]).n, (M2F.dsumIn L j).fn a = f.fn x := by
    intro x
    let d := M2F.dsumDecomp L (f.fn x)
    have hd : (M2F.dsumIn L d.1).fn d.2 = f.fn x := M2F.dsumIn_dsumDecomp L (f.fn x)
    have hle : (M2F.dsum L).le1 ((M2F.dsumIn L j).fn (M2F.dsumDecomp L (f.fn T.root)).2)
        ((M2F.dsumIn L d.1).fn d.2) := by
      rw [hr, hd]; exact f.map_le1 T.root x (T.root_le1 x)
    have hij : j = d.1 := M2F.dsum_le1_in_idx hle
    rcases d with ⟨i, a⟩
    dsimp only at hij hd
    subst hij
    exact ⟨a, hd⟩
  let gfn : Fin T.n → Fin (L[j]).n := fun x => Classical.choose (hex x)
  have hgfn : ∀ x, (M2F.dsumIn L j).fn (gfn x) = f.fn x :=
    fun x => Classical.choose_spec (hex x)
  refine ⟨j, ⟨gfn, ?_, ?_, ?_, ?_⟩, fun x => (hgfn x).symm⟩
  · intro x y hxy
    exact f.inj (by rw [← hgfn x, ← hgfn y, hxy])
  · intro x y hxy
    have h := f.map_le1 x y hxy
    rw [← hgfn x, ← hgfn y, M2F.dsum_le1_in_same] at h
    exact h
  · intro x y hxy
    have h := f.map_le2 x y hxy
    rw [← hgfn x, ← hgfn y, M2F.dsum_le2_in_same] at h
    exact h
  · intro x
    have h := f.map_delta x
    rw [← hgfn x, M2F.dsum_delta_in] at h
    exact h

/-- Helper: inclusion of `L[j].toM2F` into `M2F.dsum (L.map M2T.toM2F)` without dependent-type friction. -/
def M2T.dsumTreeIn : (L : List M2T) → (j : Fin L.length) →
    M2FCov (L[j]).toM2F (M2F.dsum (L.map M2T.toM2F))
  | [], j => Fin.elim0 j
  | T :: rest, ⟨0, _⟩ => M2F.dsum2Inl T.toM2F (M2F.dsum (rest.map M2T.toM2F))
  | T :: rest, ⟨k + 1, hk⟩ =>
    let inner := M2T.dsumTreeIn rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    let r := M2F.dsum2Inr T.toM2F (M2F.dsum (rest.map M2T.toM2F))
    ⟨r.fn ∘ inner.fn, r.inj.comp inner.inj,
      fun x y h => r.map_le1 _ _ (inner.map_le1 x y h),
      fun x y h => r.map_le2 _ _ (inner.map_le2 x y h),
      fun x => le_trans (inner.map_delta x) (r.map_delta _)⟩

/-- Helper: decomposition of `M2F.dsum (L.map M2T.toM2F)` directly into `Σ j : Fin L.length, Fin L[j].n`. -/
def M2T.dsumTreeDecomp : (L : List M2T) → Fin (M2F.dsum (L.map M2T.toM2F)).n →
    Σ j : Fin L.length, Fin (L[j]).n
  | [], x => Fin.elim0 x
  | _ :: rest, x =>
    match finSumFinEquiv.symm x with
    | .inl a => ⟨⟨0, Nat.zero_lt_succ _⟩, a⟩
    | .inr y =>
      let ⟨⟨k, hk⟩, b⟩ := M2T.dsumTreeDecomp rest y
      ⟨⟨k + 1, Nat.succ_lt_succ hk⟩, b⟩

theorem M2T.dsumTreeIn_decomp (L : List M2T) (x : Fin (M2F.dsum (L.map M2T.toM2F)).n) :
    (M2T.dsumTreeIn L (M2T.dsumTreeDecomp L x).1).fn (M2T.dsumTreeDecomp L x).2 = x := by
  induction L with
  | nil => exact Fin.elim0 x
  | cons T rest ih =>
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl a =>
      have hd : M2T.dsumTreeDecomp (T :: rest) (finSumFinEquiv (.inl a)) = ⟨⟨0, Nat.zero_lt_succ _⟩, a⟩ := by
        simp [M2T.dsumTreeDecomp]
      rw [hd]; rfl
    | inr y =>
      have hd : M2T.dsumTreeDecomp (T :: rest) (finSumFinEquiv (.inr y)) =
          ⟨⟨(M2T.dsumTreeDecomp rest y).1.val + 1, Nat.succ_lt_succ (M2T.dsumTreeDecomp rest y).1.isLt⟩,
           (M2T.dsumTreeDecomp rest y).2⟩ := by
        simp [M2T.dsumTreeDecomp]
      rw [hd]
      simp only [M2T.dsumTreeIn, M2F.dsum2Inr, Function.comp_apply]
      rw [ih y]

theorem M2T.dsumTree_le1_in_idx {L : List M2T} {i j : Fin L.length} {a : Fin L[i].n} {b : Fin L[j].n}
    (h : (M2F.dsum (L.map M2T.toM2F)).le1 ((M2T.dsumTreeIn L i).fn a) ((M2T.dsumTreeIn L j).fn b)) :
    i = j := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons T rest ih =>
    rcases i with ⟨ki, hki⟩; rcases j with ⟨kj, hkj⟩
    cases ki <;> cases kj
    · rfl
    · simp [M2F.dsum, M2F.dsum2, M2T.dsumTreeIn, M2F.dsum2Inl, M2F.dsum2Inr] at h
    · simp [M2F.dsum, M2F.dsum2, M2T.dsumTreeIn, M2F.dsum2Inl, M2F.dsum2Inr] at h
    · simp only [List.map_cons, M2F.dsum, M2F.dsum2, M2T.dsumTreeIn, M2F.dsum2Inr,
        Function.comp_apply, Equiv.symm_apply_apply] at h
      have := ih h
      exact Fin.ext (congrArg (fun t : Fin rest.length => t.val + 1) this)

theorem M2T.dsumTree_le1_in_same {L : List M2T} (i : Fin L.length) (a b : Fin L[i].n) :
    (M2F.dsum (L.map M2T.toM2F)).le1 ((M2T.dsumTreeIn L i).fn a) ((M2T.dsumTreeIn L i).fn b) ↔
      L[i].le1 a b := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons T rest ih =>
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => simp [M2F.dsum, M2F.dsum2, M2T.dsumTreeIn, M2F.dsum2Inl]
    | succ k =>
      simp only [List.map_cons, M2F.dsum, M2F.dsum2, M2T.dsumTreeIn, M2F.dsum2Inr,
        Function.comp_apply, Equiv.symm_apply_apply]
      exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ a b

theorem M2T.dsumTree_le2_in_same {L : List M2T} (i : Fin L.length) (a b : Fin L[i].n) :
    (M2F.dsum (L.map M2T.toM2F)).le2 ((M2T.dsumTreeIn L i).fn a) ((M2T.dsumTreeIn L i).fn b) ↔
      L[i].le2 a b := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons T rest ih =>
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => simp [M2F.dsum, M2F.dsum2, M2T.dsumTreeIn, M2F.dsum2Inl]
    | succ k =>
      simp only [List.map_cons, M2F.dsum, M2F.dsum2, M2T.dsumTreeIn, M2F.dsum2Inr,
        Function.comp_apply, Equiv.symm_apply_apply]
      exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ a b

theorem M2T.dsumTree_delta_in {L : List M2T} (i : Fin L.length) (a : Fin L[i].n) :
    (M2F.dsum (L.map M2T.toM2F)).delta ((M2T.dsumTreeIn L i).fn a) = L[i].delta a := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons T rest ih =>
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => simp [M2F.dsum, M2F.dsum2, M2T.dsumTreeIn, M2F.dsum2Inl]
    | succ k =>
      simp only [List.map_cons, M2F.dsum, M2F.dsum2, M2T.dsumTreeIn, M2F.dsum2Inr,
        Function.comp_apply, Equiv.symm_apply_apply]
      exact ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ a

theorem M2T.dsumTree_delta (L : List M2T) (x : Fin (M2F.dsum (L.map M2T.toM2F)).n) :
    (M2F.dsum (L.map M2T.toM2F)).delta x =
      (L[(M2T.dsumTreeDecomp L x).1]).delta (M2T.dsumTreeDecomp L x).2 := by
  conv_lhs => rw [← M2T.dsumTreeIn_decomp L x]
  exact M2T.dsumTree_delta_in _ _

/-- Subtree `T_x = {y ∈ T | x ≤₁ y}` rooted at `x` (Carlson 2017 Def. 2.4). -/
noncomputable def M2F.subT (T : M2F) (x : Fin T.n) : M2T := by
  classical
  let S : Finset (Fin T.n) := Finset.univ.filter (fun y => T.le1 x y)
  let e : Fin S.card ↪o Fin T.n := S.orderEmbOfFin rfl
  have hxS : x ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, T.le1_refl x⟩
  have hrange : ∀ i : Fin S.card, T.le1 x (e i) := fun i =>
    (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem S rfl i)).2
  let rIdx : Fin S.card := Classical.choose (show ∃ i, e i = x by
    have hmem : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hxS
    exact hmem)
  have hrIdx : e rIdx = x := Classical.choose_spec (show ∃ i, e i = x by
    have hmem : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hxS
    exact hmem)
  exact {
    n := S.card
    le1 := fun i j => T.le1 (e i) (e j)
    le2 := fun i j => T.le2 (e i) (e j)
    delta := fun i => T.delta (e i)
    le1_refl := fun i => T.le1_refl (e i)
    le1_antisymm := fun i j h1 h2 => e.injective (T.le1_antisymm _ _ h1 h2)
    le1_trans := fun i j k h1 h2 => T.le1_trans _ _ _ h1 h2
    le1_forest := fun i j k h1 h2 => T.le1_forest _ _ _ h1 h2
    le2_refl := fun i => T.le2_refl (e i)
    le2_sub := fun i j h => T.le2_sub _ _ h
    le2_trans := fun i j k h1 h2 => T.le2_trans _ _ _ h1 h2
    le2_respects := fun i j k h1 h2 h3 => T.le2_respects _ _ _ h1 h2 h3
    delta_anti := fun i j h => T.delta_anti _ _ h
    delta_eq_of_le2 := fun i j h => T.delta_eq_of_le2 _ _ h
    root := rIdx
    root_le1 := fun i => by rw [hrIdx]; exact hrange i
  }

/-- If a covering `f : A → B` sends `A.root` to `x`, then `A ≼_c B_x`. -/
theorem cov_to_subT {A : M2T} {B : M2F} (f : M2FCov A.toM2F B) :
    Covers A.toM2F (B.subT (f.fn A.root)).toM2F := by
  classical
  let x := f.fn A.root
  let S : Finset (Fin B.n) := Finset.univ.filter (fun y => B.le1 x y)
  let e : Fin S.card ↪o Fin B.n := S.orderEmbOfFin rfl
  have himg : ∀ a : Fin A.n, ∃ i : Fin S.card, e i = f.fn a := fun a => by
    have hmem : f.fn a ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, f.map_le1 _ _ (A.root_le1 a)⟩
    have : f.fn a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hmem
    exact this
  let gfn : Fin A.n → Fin S.card := fun a => Classical.choose (himg a)
  have hgfn : ∀ a, e (gfn a) = f.fn a := fun a => Classical.choose_spec (himg a)
  exact ⟨⟨gfn,
    fun a b hab => f.inj (by rw [← hgfn a, ← hgfn b, hab]),
    fun a b hab => by
      change B.le1 (e (gfn a)) (e (gfn b))
      rw [hgfn a, hgfn b]; exact f.map_le1 a b hab,
    fun a b hab => by
      change B.le2 (e (gfn a)) (e (gfn b))
      rw [hgfn a, hgfn b]; exact f.map_le2 a b hab,
    fun a => by
      change A.delta a ≤ B.delta (e (gfn a))
      rw [hgfn a]; exact f.map_delta a⟩⟩

/-- Basic collapsing operation `coll(T_1, …, T_m)` of order `u` (Carlson 2017 Def. 2.3, Lemma 2.5).
Valid when every `T ∈ L` has `T.ord = u + 1`. -/
def M2T.coll (u : ℕ) (L : List M2T) (hord : ∀ T ∈ L, T.ord = u + 1) : M2T :=
  let F := M2F.dsum (L.map M2T.toM2F)
  have hF_le : ∀ k : Fin F.n, F.delta k ≤ u + 1 := fun k => by
    rw [M2T.dsumTree_delta]
    have hmem : L[(M2T.dsumTreeDecomp L k).1] ∈ L := List.getElem_mem _
    exact le_trans (L[(M2T.dsumTreeDecomp L k).1].delta_le_ord _) (hord _ hmem).le
  { n := 1 + F.n
    le1 := fun x y =>
      match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
      | .inl _, _ => True
      | .inr _, .inl _ => False
      | .inr a, .inr b => F.le1 a b
    le2 := fun x y =>
      match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
      | .inl _, .inl _ => True
      | .inl _, .inr b => F.delta b = u + 1
      | .inr _, .inl _ => False
      | .inr a, .inr b => F.le2 a b
    delta := fun x =>
      match finSumFinEquiv.symm x with
      | .inl _ => u
      | .inr a => min (F.delta a) u
    le1_refl := fun x => by
      cases finSumFinEquiv.symm x with
      | inl _ => trivial
      | inr a => exact F.le1_refl a
    le1_antisymm := fun x y h1 h2 => by
      apply finSumFinEquiv.symm.injective
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        simp [hx, hy] at h1 h2
      · exact congrArg Sum.inl (Subsingleton.elim _ _)
      · exact congrArg Sum.inr (F.le1_antisymm _ _ h1 h2)
    le1_trans := fun x y z h1 h2 => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 ⊢
      exact F.le1_trans _ _ _ h1 h2
    le1_forest := fun x y z h1 h2 => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 ⊢
      exact F.le1_forest _ _ _ h1 h2
    le2_refl := fun x => by
      cases finSumFinEquiv.symm x with
      | inl _ => trivial
      | inr a => exact F.le2_refl a
    le2_sub := fun x y h => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        simp [hx, hy] at h ⊢
      exact F.le2_sub _ _ h
    le2_trans := fun x y z h1 h2 => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 ⊢
      · exact h2
      · rw [← F.delta_eq_of_le2 _ _ h2]; exact h1
      · exact F.le2_trans _ _ _ h1 h2
    le2_respects := fun x y z h1 h2 h3 => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 h3 ⊢
      · rename_i _ b c
        have hle := F.delta_anti b c h2
        have htop := hF_le b
        omega
      · exact F.le2_respects _ _ _ h1 h2 h3
    delta_anti := fun x y h => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        simp [hx, hy] at h ⊢
      have := F.delta_anti _ _ h; omega
    delta_eq_of_le2 := fun x y h => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        simp [hx, hy] at h ⊢
      · rw [h]; omega
      · rw [F.delta_eq_of_le2 _ _ h]
    root := finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)
    root_le1 := fun y => by simp }

theorem M2T.coll_ord (u : ℕ) (L : List M2T) (hord : ∀ T ∈ L, T.ord = u + 1) :
    (M2T.coll u L hord).ord = u := by
  simp [M2T.ord, M2T.coll]

theorem M2T.coll_n (u : ℕ) (L : List M2T) (hord : ∀ T ∈ L, T.ord = u + 1) :
    (M2T.coll u L hord).n = 1 + (L.map (fun T => T.n)).sum := by
  simp [M2T.coll, M2F.dsum_n, List.map_map, Function.comp_def]

/-- **Carlson (2017) Lemma 2.5(3)**: if `y` is in `T_j` with `δ_{T_j}(y) ≤ u`,
then `coll(L)_y ≃ (T_j)_y`. -/
theorem coll_subT_iso {u : ℕ} {L : List M2T} (hord : ∀ T ∈ L, T.ord = u + 1)
    (j : Fin L.length) (y : Fin L[j].n) (hy : L[j].delta y ≤ u) :
    Nonempty (M2FIso
      ((M2T.coll u L hord).toM2F.subT (finSumFinEquiv (.inr ((M2T.dsumTreeIn L j).fn y)))).toM2F
      (L[j].toM2F.subT y).toM2F) := by
  classical
  let F := M2F.dsum (L.map M2T.toM2F)
  let yF : Fin F.n := (M2T.dsumTreeIn L j).fn y
  let yC : Fin (M2T.coll u L hord).n := finSumFinEquiv (.inr yF)
  let SC : Finset (Fin (M2T.coll u L hord).n) := Finset.univ.filter (fun z => (M2T.coll u L hord).le1 yC z)
  let ST : Finset (Fin L[j].n) := Finset.univ.filter (fun z => L[j].le1 y z)
  let eC : Fin SC.card ↪o Fin (M2T.coll u L hord).n := SC.orderEmbOfFin rfl
  let eT : Fin ST.card ↪o Fin L[j].n := ST.orderEmbOfFin rfl
  let emb : Fin L[j].n → Fin (M2T.coll u L hord).n :=
    fun z => finSumFinEquiv (.inr ((M2T.dsumTreeIn L j).fn z))
  have hemb_inj : Function.Injective emb :=
    finSumFinEquiv.injective.comp (Sum.inr_injective.comp (M2T.dsumTreeIn L j).inj)
  have hmem_iff : ∀ z : Fin (M2T.coll u L hord).n,
      z ∈ SC ↔ ∃ w ∈ ST, emb w = z := by
    intro z
    simp only [SC, ST, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hle
      cases hz : finSumFinEquiv.symm z with
      | inl _ => simp [M2T.coll, yC, hz] at hle
      | inr zF =>
        simp only [M2T.coll, yC, Equiv.symm_apply_apply, hz] at hle
        let d := M2T.dsumTreeDecomp L zF
        have hd : (M2T.dsumTreeIn L d.1).fn d.2 = zF := M2T.dsumTreeIn_decomp L zF
        rw [← hd] at hle
        have hij : j = d.1 := M2T.dsumTree_le1_in_idx hle
        rcases d with ⟨i, w⟩
        dsimp only at hij hd hle
        subst hij
        rw [M2T.dsumTree_le1_in_same] at hle
        refine ⟨w, hle, ?_⟩
        dsimp only [emb]
        rw [hd]
        exact (Equiv.symm_apply_eq finSumFinEquiv).1 hz |>.symm
    · rintro ⟨w, hw, rfl⟩
      simp only [M2T.coll, yC, emb, Equiv.symm_apply_apply]
      exact (M2T.dsumTreeIn L j).map_le1 y w hw
  have hcard : SC = ST.image emb := by
    ext z; rw [hmem_iff, Finset.mem_image]
  have hcard_eq : SC.card = ST.card := by
    rw [hcard, Finset.card_image_of_injective _ hemb_inj]
  have htoST : ∀ i : Fin SC.card, ∃ k : Fin ST.card, emb (eT k) = eC i := fun i => by
    have hi : eC i ∈ SC := Finset.orderEmbOfFin_mem SC rfl i
    obtain ⟨w, hw, hwEq⟩ := (hmem_iff (eC i)).1 hi
    have hwR : w ∈ Set.range eT := by rw [Finset.range_orderEmbOfFin]; exact hw
    obtain ⟨k, rfl⟩ := hwR
    exact ⟨k, hwEq⟩
  let phi : Fin SC.card → Fin ST.card := fun i => Classical.choose (htoST i)
  have hphi : ∀ i, emb (eT (phi i)) = eC i := fun i => Classical.choose_spec (htoST i)
  have hphi_inj : Function.Injective phi := fun i1 i2 h =>
    eC.injective (by rw [← hphi i1, ← hphi i2, h])
  have hphi_bij : Function.Bijective phi := by
    refine ⟨hphi_inj, ?_⟩
    exact (Fintype.bijective_iff_injective_and_card phi).2 ⟨hphi_inj, by simp [hcard_eq]⟩ |>.2
  let eqv : Fin SC.card ≃ Fin ST.card := Equiv.ofBijective phi hphi_bij
  refine ⟨⟨eqv, ?_, ?_, ?_⟩⟩
  · intro i1 i2
    change (M2T.coll u L hord).le1 (eC i1) (eC i2) ↔ L[j].le1 (eT (phi i1)) (eT (phi i2))
    rw [← hphi i1, ← hphi i2]
    simp only [M2T.coll, emb, Equiv.symm_apply_apply]
    exact M2T.dsumTree_le1_in_same j _ _
  · intro i1 i2
    change (M2T.coll u L hord).le2 (eC i1) (eC i2) ↔ L[j].le2 (eT (phi i1)) (eT (phi i2))
    rw [← hphi i1, ← hphi i2]
    simp only [M2T.coll, emb, Equiv.symm_apply_apply]
    exact M2T.dsumTree_le2_in_same j _ _
  · intro i
    change (M2T.coll u L hord).delta (eC i) = L[j].delta (eT (phi i))
    rw [← hphi i]
    simp only [M2T.coll, emb, Equiv.symm_apply_apply]
    rw [M2T.dsumTree_delta_in]
    have hle_y : L[j].le1 y (eT (phi i)) := (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem ST rfl (phi i))).2
    have hdu : L[j].delta (eT (phi i)) ≤ u := le_trans (L[j].delta_anti _ _ hle_y) hy
    exact Nat.min_eq_left hdu

/-- **Carlson (2017) Lemma 2.8**: if `coll(L1) ≼_c coll(L2)` (all trees of order `u + 1`),
then either `⊕(L1) ≼_c ⊕(L2)` or there exist `j` and `x ∈ L2[j]` of order `u` with
`coll(L1) ≼_c (L2[j])_x`. -/
theorem lemma_2_8 {u : ℕ} {L1 L2 : List M2T}
    (h1 : ∀ T ∈ L1, T.ord = u + 1) (h2 : ∀ T ∈ L2, T.ord = u + 1)
    (hcov : Covers (M2T.coll u L1 h1).toM2F (M2T.coll u L2 h2).toM2F) :
    Covers (M2F.dsum (L1.map M2T.toM2F)) (M2F.dsum (L2.map M2T.toM2F)) ∨
    ∃ (j : Fin L2.length) (x : Fin L2[j].n), L2[j].delta x = u ∧
      Covers (M2T.coll u L1 h1).toM2F (L2[j].toM2F.subT x).toM2F := by
  rcases hcov with ⟨f⟩
  let A1 := M2T.coll u L1 h1
  let A2 := M2T.coll u L2 h2
  let F1 := M2F.dsum (L1.map M2T.toM2F)
  let F2 := M2F.dsum (L2.map M2T.toM2F)
  by_cases hr2 : A2.le2 A2.root (f.fn A1.root)
  · -- Case 1: r2 ≤₂ h(r1) ⇒ restriction of h to F1 gives a covering F1 → F2
    left
    have hnot_root : ∀ a : Fin F1.n, ∃ b : Fin F2.n, f.fn (finSumFinEquiv (.inr a)) = finSumFinEquiv (.inr b) := by
      intro a
      cases hfa : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr a))) with
      | inl r =>
        exfalso
        have hle1 : A2.le1 (f.fn A1.root) (f.fn (finSumFinEquiv (.inr a))) :=
          f.map_le1 A1.root (finSumFinEquiv (.inr a)) (A1.root_le1 _)
        have hle2 : A2.le1 (f.fn (finSumFinEquiv (.inr a))) (f.fn A1.root) := by
          have : f.fn (finSumFinEquiv (.inr a)) = A2.root := by
            have h := (Equiv.symm_apply_eq finSumFinEquiv).1 hfa
            simpa [A2, M2T.coll, Subsingleton.elim r ⟨0, Nat.zero_lt_one⟩] using h
          rw [this]; exact A2.root_le1 _
        have heq := f.inj (A2.le1_antisymm _ _ hle1 hle2)
        have := congrArg finSumFinEquiv.symm heq
        simp [A1, M2T.coll] at this
      | inr b =>
        refine ⟨b, ?_⟩
        exact (Equiv.symm_apply_eq finSumFinEquiv).1 hfa
    let gfn : Fin F1.n → Fin F2.n := fun a => Classical.choose (hnot_root a)
    have hgfn : ∀ a, f.fn (finSumFinEquiv (.inr a)) = finSumFinEquiv (.inr (gfn a)) :=
      fun a => Classical.choose_spec (hnot_root a)
    refine ⟨⟨gfn, ?_, ?_, ?_, ?_⟩⟩
    · intro a1 a2 heq
      have h1' : f.fn (finSumFinEquiv (.inr a1)) = f.fn (finSumFinEquiv (.inr a2)) := by
        rw [hgfn a1, hgfn a2, heq]
      have h2' := f.inj h1'
      have h3' := finSumFinEquiv.injective h2'
      exact Sum.inr_injective h3'
    · intro a1 a2 hle
      have h := f.map_le1 (finSumFinEquiv (.inr a1)) (finSumFinEquiv (.inr a2))
        (by simp [M2T.coll, hle])
      rw [hgfn a1, hgfn a2] at h
      simpa [A2, M2T.coll] using h
    · intro a1 a2 hle
      have h := f.map_le2 (finSumFinEquiv (.inr a1)) (finSumFinEquiv (.inr a2))
        (by simp [M2T.coll, hle])
      rw [hgfn a1, hgfn a2] at h
      simpa [A2, M2T.coll] using h
    · intro a
      have hd := f.map_delta (finSumFinEquiv (.inr a))
      rw [hgfn a] at hd
      simp only [M2T.coll, Equiv.symm_apply_apply] at hd
      by_cases ha : F1.delta a ≤ u
      · rw [Nat.min_eq_left ha] at hd
        exact le_trans hd (Nat.min_le_left _ _)
      · have htop1 : F1.delta a = u + 1 := by
          have hle1 : F1.delta a ≤ u + 1 := by
            rw [M2T.dsumTree_delta]
            have hmem : L1[(M2T.dsumTreeDecomp L1 a).1] ∈ L1 := List.getElem_mem _
            exact le_trans (L1[(M2T.dsumTreeDecomp L1 a).1].delta_le_ord _) (h1 _ hmem).le
          omega
        have hr1a : A1.le2 A1.root (finSumFinEquiv (.inr a)) := by
          simpa [A1, M2T.coll] using htop1
        have hr2fa : A2.le2 A2.root (finSumFinEquiv (.inr (gfn a))) := by
          rw [← hgfn a]
          exact A2.le2_trans A2.root (f.fn A1.root) _ hr2 (f.map_le2 _ _ hr1a)
        simp only [A2, M2T.coll, Equiv.symm_apply_apply] at hr2fa
        rw [htop1, hr2fa]
  · -- Case 2: ¬ (r2 ≤₂ h(r1)) ⇒ h(r1) lies in some L2[j] with delta = u
    right
    cases hfr : finSumFinEquiv.symm (f.fn A1.root) with
    | inl r =>
      exfalso; apply hr2
      simp [A2, M2T.coll, hfr]
    | inr yF =>
      have hyF_eq : f.fn A1.root = finSumFinEquiv (.inr yF) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hfr
      have hyF_le : F2.delta yF ≤ u := by
        have htop2 : F2.delta yF ≤ u + 1 := by
          rw [M2T.dsumTree_delta]
          have hmem : L2[(M2T.dsumTreeDecomp L2 yF).1] ∈ L2 := List.getElem_mem _
          exact le_trans (L2[(M2T.dsumTreeDecomp L2 yF).1].delta_le_ord _) (h2 _ hmem).le
        have hne : F2.delta yF ≠ u + 1 := by
          intro heq; apply hr2
          simp only [A2, M2T.coll, Equiv.symm_apply_apply, hfr]
          exact heq
        omega
      have hyF_ge : u ≤ F2.delta yF := by
        have hd := f.map_delta A1.root
        rw [hyF_eq] at hd
        simp only [A1, M2T.coll, Equiv.symm_apply_apply] at hd
        exact le_trans hd (Nat.min_le_left _ _)
      have hyF_eq_u : F2.delta yF = u := le_antisymm hyF_le hyF_ge
      let dec := M2T.dsumTreeDecomp L2 yF
      let j : Fin L2.length := dec.1
      let x : Fin L2[j].n := dec.2
      have hx_delta : L2[j].delta x = u := by
        have := M2T.dsumTree_delta L2 yF
        rw [← this]; exact hyF_eq_u
      refine ⟨j, x, hx_delta, ?_⟩
      have hsub1 : Covers A1.toM2F (A2.toM2F.subT (f.fn A1.root)).toM2F := cov_to_subT f
      have hrec : (M2T.dsumTreeIn L2 j).fn x = yF :=
        M2T.dsumTreeIn_decomp L2 yF
      have hsub2 := coll_subT_iso h2 j x hx_delta.le
      rcases hsub2 with ⟨iso⟩
      have hEqY : finSumFinEquiv (.inr ((M2T.dsumTreeIn L2 j).fn x)) = f.fn A1.root := by
        rw [hyF_eq, hrec]
      rw [hEqY] at iso
      exact hsub1.trans ⟨iso.toCov⟩

/-- Exponential/root-adding operation `exp_u(T_1, …, T_m)` of order `u` (Carlson 2017 Def. 2.12, Lemma 2.13).
Valid when every `T ∈ L` has `T.ord ≤ u`. -/
def M2T.expu (u : ℕ) (L : List M2T) (hord : ∀ T ∈ L, T.ord ≤ u) : M2T :=
  let F := M2F.dsum (L.map M2T.toM2F)
  have hF_le : ∀ k : Fin F.n, F.delta k ≤ u := fun k => by
    rw [M2T.dsumTree_delta]
    have hmem : L[(M2T.dsumTreeDecomp L k).1] ∈ L := List.getElem_mem _
    exact le_trans (L[(M2T.dsumTreeDecomp L k).1].delta_le_ord _) (hord _ hmem)
  { n := 1 + F.n
    le1 := fun x y =>
      match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
      | .inl _, _ => True
      | .inr _, .inl _ => False
      | .inr a, .inr b => F.le1 a b
    le2 := fun x y =>
      match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
      | .inl _, .inl _ => True
      | .inl _, .inr _ => False
      | .inr _, .inl _ => False
      | .inr a, .inr b => F.le2 a b
    delta := fun x =>
      match finSumFinEquiv.symm x with
      | .inl _ => u
      | .inr a => F.delta a
    le1_refl := fun x => by
      cases finSumFinEquiv.symm x with
      | inl _ => trivial
      | inr a => exact F.le1_refl a
    le1_antisymm := fun x y h1 h2 => by
      apply finSumFinEquiv.symm.injective
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        simp [hx, hy] at h1 h2
      · exact congrArg Sum.inl (Subsingleton.elim _ _)
      · exact congrArg Sum.inr (F.le1_antisymm _ _ h1 h2)
    le1_trans := fun x y z h1 h2 => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 ⊢
      exact F.le1_trans _ _ _ h1 h2
    le1_forest := fun x y z h1 h2 => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 ⊢
      exact F.le1_forest _ _ _ h1 h2
    le2_refl := fun x => by
      cases finSumFinEquiv.symm x with
      | inl _ => trivial
      | inr a => exact F.le2_refl a
    le2_sub := fun x y h => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        simp [hx, hy] at h ⊢
      exact F.le2_sub _ _ h
    le2_trans := fun x y z h1 h2 => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 ⊢
      exact F.le2_trans _ _ _ h1 h2
    le2_respects := fun x y z h1 h2 h3 => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 h3 ⊢
      exact F.le2_respects _ _ _ h1 h2 h3
    delta_anti := fun x y h => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        simp [hx, hy] at h ⊢
      · exact hF_le _
      · exact F.delta_anti _ _ h
    delta_eq_of_le2 := fun x y h => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        simp [hx, hy] at h ⊢
      exact F.delta_eq_of_le2 _ _ h
    root := finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)
    root_le1 := fun y => by simp }

theorem M2T.expu_ord (u : ℕ) (L : List M2T) (hord : ∀ T ∈ L, T.ord ≤ u) :
    (M2T.expu u L hord).ord = u := by
  simp [M2T.ord, M2T.expu]

theorem M2T.expu_n (u : ℕ) (L : List M2T) (hord : ∀ T ∈ L, T.ord ≤ u) :
    (M2T.expu u L hord).n = 1 + (L.map (fun T => T.n)).sum := by
  simp [M2T.expu, M2F.dsum_n, List.map_map, Function.comp_def]

/-- Canonical embedding of the `j`-th child `L[j]` into `exp_u(L)` (Carlson 2017 Lemma 2.13(2)). -/
def M2T.expuChildCov (u : ℕ) (L : List M2T) (hord : ∀ T ∈ L, T.ord ≤ u) (j : Fin L.length) :
    M2FCov L[j].toM2F (M2T.expu u L hord).toM2F :=
  let inner := M2T.dsumTreeIn L j
  { fn := fun a => finSumFinEquiv (.inr (inner.fn a))
    inj := finSumFinEquiv.injective.comp (Sum.inr_injective.comp inner.inj)
    map_le1 := fun x y h => by simp [M2T.expu, inner.map_le1 x y h]
    map_le2 := fun x y h => by simp [M2T.expu, inner.map_le2 x y h]
    map_delta := fun x => by simp [M2T.expu]; exact inner.map_delta x }

/-- **Carlson (2017) Lemma 2.13(3)**: for `y ∈ L[j]`, `exp_u(L)_y ≃ (L[j])_y`. -/
theorem expu_subT_iso {u : ℕ} {L : List M2T} (hord : ∀ T ∈ L, T.ord ≤ u)
    (j : Fin L.length) (y : Fin L[j].n) :
    Nonempty (M2FIso
      ((M2T.expu u L hord).toM2F.subT (finSumFinEquiv (.inr ((M2T.dsumTreeIn L j).fn y)))).toM2F
      (L[j].toM2F.subT y).toM2F) := by
  classical
  let F := M2F.dsum (L.map M2T.toM2F)
  let yF : Fin F.n := (M2T.dsumTreeIn L j).fn y
  let yE : Fin (M2T.expu u L hord).n := finSumFinEquiv (.inr yF)
  let SE : Finset (Fin (M2T.expu u L hord).n) := Finset.univ.filter (fun z => (M2T.expu u L hord).le1 yE z)
  let ST : Finset (Fin L[j].n) := Finset.univ.filter (fun z => L[j].le1 y z)
  let eE : Fin SE.card ↪o Fin (M2T.expu u L hord).n := SE.orderEmbOfFin rfl
  let eT : Fin ST.card ↪o Fin L[j].n := ST.orderEmbOfFin rfl
  let emb : Fin L[j].n → Fin (M2T.expu u L hord).n :=
    fun z => finSumFinEquiv (.inr ((M2T.dsumTreeIn L j).fn z))
  have hemb_inj : Function.Injective emb :=
    finSumFinEquiv.injective.comp (Sum.inr_injective.comp (M2T.dsumTreeIn L j).inj)
  have hmem_iff : ∀ z : Fin (M2T.expu u L hord).n, z ∈ SE ↔ ∃ w ∈ ST, emb w = z := by
    intro z
    simp only [SE, ST, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hle
      cases hz : finSumFinEquiv.symm z with
      | inl _ => simp [M2T.expu, yE, hz] at hle
      | inr zF =>
        simp only [M2T.expu, yE, Equiv.symm_apply_apply, hz] at hle
        let d := M2T.dsumTreeDecomp L zF
        have hd : (M2T.dsumTreeIn L d.1).fn d.2 = zF := M2T.dsumTreeIn_decomp L zF
        rw [← hd] at hle
        have hij : j = d.1 := M2T.dsumTree_le1_in_idx hle
        rcases d with ⟨i, w⟩
        dsimp only at hij hd hle
        subst hij
        rw [M2T.dsumTree_le1_in_same] at hle
        refine ⟨w, hle, ?_⟩
        dsimp only [emb]
        rw [hd]
        exact (Equiv.symm_apply_eq finSumFinEquiv).1 hz |>.symm
    · rintro ⟨w, hw, rfl⟩
      simp only [M2T.expu, yE, emb, Equiv.symm_apply_apply]
      exact (M2T.dsumTreeIn L j).map_le1 y w hw
  have hcard : SE = ST.image emb := by ext z; rw [hmem_iff, Finset.mem_image]
  have hcard_eq : SE.card = ST.card := by rw [hcard, Finset.card_image_of_injective _ hemb_inj]
  have htoST : ∀ i : Fin SE.card, ∃ k : Fin ST.card, emb (eT k) = eE i := fun i => by
    have hi : eE i ∈ SE := Finset.orderEmbOfFin_mem SE rfl i
    obtain ⟨w, hw, hwEq⟩ := (hmem_iff (eE i)).1 hi
    have hwR : w ∈ Set.range eT := by rw [Finset.range_orderEmbOfFin]; exact hw
    obtain ⟨k, rfl⟩ := hwR; exact ⟨k, hwEq⟩
  let phi : Fin SE.card → Fin ST.card := fun i => Classical.choose (htoST i)
  have hphi : ∀ i, emb (eT (phi i)) = eE i := fun i => Classical.choose_spec (htoST i)
  have hphi_inj : Function.Injective phi := fun i1 i2 h =>
    eE.injective (by rw [← hphi i1, ← hphi i2, h])
  have hphi_bij : Function.Bijective phi :=
    ⟨hphi_inj, ((Fintype.bijective_iff_injective_and_card phi).2 ⟨hphi_inj, by simp [hcard_eq]⟩).2⟩
  refine ⟨⟨Equiv.ofBijective phi hphi_bij, ?_, ?_, ?_⟩⟩
  · intro i1 i2
    change (M2T.expu u L hord).le1 (eE i1) (eE i2) ↔ L[j].le1 (eT (phi i1)) (eT (phi i2))
    rw [← hphi i1, ← hphi i2]; simp only [M2T.expu, emb, Equiv.symm_apply_apply]
    exact M2T.dsumTree_le1_in_same j _ _
  · intro i1 i2
    change (M2T.expu u L hord).le2 (eE i1) (eE i2) ↔ L[j].le2 (eT (phi i1)) (eT (phi i2))
    rw [← hphi i1, ← hphi i2]; simp only [M2T.expu, emb, Equiv.symm_apply_apply]
    exact M2T.dsumTree_le2_in_same j _ _
  · intro i
    change (M2T.expu u L hord).delta (eE i) = L[j].delta (eT (phi i))
    rw [← hphi i]; simp only [M2T.expu, emb, Equiv.symm_apply_apply]
    exact M2T.dsumTree_delta_in j _

/-- Simultaneous root operation `ρ(P_1, …, P_m)` for order-0 double forests (Carlson 2017 Def. 3.10, Lemma 3.11). -/
def M2T.rho (L : List M2T) (_hord : ∀ T ∈ L, T.ord = 0) : M2T :=
  let F := M2F.dsum (L.map M2T.toM2F)
  { n := 1 + F.n
    le1 := fun x y =>
      match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
      | .inl _, _ => True
      | .inr _, .inl _ => False
      | .inr a, .inr b => F.le1 a b
    le2 := fun x y =>
      match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
      | .inl _, _ => True
      | .inr _, .inl _ => False
      | .inr a, .inr b => F.le2 a b
    delta := fun _ => 0
    le1_refl := fun x => by
      cases finSumFinEquiv.symm x with
      | inl _ => trivial
      | inr a => exact F.le1_refl a
    le1_antisymm := fun x y h1 h2 => by
      apply finSumFinEquiv.symm.injective
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        simp [hx, hy] at h1 h2
      · exact congrArg Sum.inl (Subsingleton.elim _ _)
      · exact congrArg Sum.inr (F.le1_antisymm _ _ h1 h2)
    le1_trans := fun x y z h1 h2 => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 ⊢
      exact F.le1_trans _ _ _ h1 h2
    le1_forest := fun x y z h1 h2 => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 ⊢
      exact F.le1_forest _ _ _ h1 h2
    le2_refl := fun x => by
      cases finSumFinEquiv.symm x with
      | inl _ => trivial
      | inr a => exact F.le2_refl a
    le2_sub := fun x y h => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        simp [hx, hy] at h ⊢
      exact F.le2_sub _ _ h
    le2_trans := fun x y z h1 h2 => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 ⊢
      exact F.le2_trans _ _ _ h1 h2
    le2_respects := fun x y z h1 h2 h3 => by
      cases hx : finSumFinEquiv.symm x <;> cases hy : finSumFinEquiv.symm y <;>
        cases hz : finSumFinEquiv.symm z <;> simp [hx, hy, hz] at h1 h2 h3 ⊢
      exact F.le2_respects _ _ _ h1 h2 h3
    delta_anti := fun _ _ _ => le_rfl
    delta_eq_of_le2 := fun _ _ _ => rfl
    root := finSumFinEquiv (.inl ⟨0, Nat.zero_lt_one⟩)
    root_le1 := fun y => by simp }

theorem M2T.rho_ord (L : List M2T) (hord : ∀ T ∈ L, T.ord = 0) :
    (M2T.rho L hord).ord = 0 := rfl

theorem M2T.rho_n (L : List M2T) (hord : ∀ T ∈ L, T.ord = 0) :
    (M2T.rho L hord).n = 1 + (L.map (fun T => T.n)).sum := by
  simp [M2T.rho, M2F.dsum_n, List.map_map, Function.comp_def]

/-- Restriction of a covering `ρ(L1) → ρ(L2)` to `⊕(L1) → ⊕(L2)`. -/
theorem cov_dsum_of_rho {L1 L2 : List M2T}
    (h1 : ∀ T ∈ L1, T.ord = 0) (h2 : ∀ T ∈ L2, T.ord = 0)
    (hcov : Covers (M2T.rho L1 h1).toM2F (M2T.rho L2 h2).toM2F) :
    Covers (M2F.dsum (L1.map M2T.toM2F)) (M2F.dsum (L2.map M2T.toM2F)) := by
  rcases hcov with ⟨f⟩
  let A1 := M2T.rho L1 h1
  let A2 := M2T.rho L2 h2
  let F1 := M2F.dsum (L1.map M2T.toM2F)
  let F2 := M2F.dsum (L2.map M2T.toM2F)
  have hnot_root : ∀ a : Fin F1.n, ∃ b : Fin F2.n,
      f.fn (finSumFinEquiv (.inr a)) = finSumFinEquiv (.inr b) := by
    intro a
    cases hfa : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr a))) with
    | inl r =>
      exfalso
      have hle1 : A2.le1 (f.fn A1.root) (f.fn (finSumFinEquiv (.inr a))) :=
        f.map_le1 A1.root _ (A1.root_le1 _)
      have hle2 : A2.le1 (f.fn (finSumFinEquiv (.inr a))) (f.fn A1.root) := by
        have : f.fn (finSumFinEquiv (.inr a)) = A2.root := by
          have h := (Equiv.symm_apply_eq finSumFinEquiv).1 hfa
          simpa [A2, M2T.rho, Subsingleton.elim r ⟨0, Nat.zero_lt_one⟩] using h
        rw [this]; exact A2.root_le1 _
      have heq := f.inj (A2.le1_antisymm _ _ hle1 hle2)
      have := congrArg finSumFinEquiv.symm heq
      simp [A1, M2T.rho] at this
    | inr b =>
      refine ⟨b, (Equiv.symm_apply_eq finSumFinEquiv).1 hfa⟩
  let gfn : Fin F1.n → Fin F2.n := fun a => Classical.choose (hnot_root a)
  have hgfn : ∀ a, f.fn (finSumFinEquiv (.inr a)) = finSumFinEquiv (.inr (gfn a)) :=
    fun a => Classical.choose_spec (hnot_root a)
  refine ⟨⟨gfn, ?_, ?_, ?_, ?_⟩⟩
  · intro a1 a2 heq
    exact Sum.inr_injective (finSumFinEquiv.injective (f.inj (by rw [hgfn a1, hgfn a2, heq])))
  · intro a1 a2 hle
    have h := f.map_le1 (finSumFinEquiv (.inr a1)) (finSumFinEquiv (.inr a2))
      (by simp [M2T.rho, hle])
    rw [hgfn a1, hgfn a2] at h; simpa [A2, M2T.rho] using h
  · intro a1 a2 hle
    have h := f.map_le2 (finSumFinEquiv (.inr a1)) (finSumFinEquiv (.inr a2))
      (by simp [M2T.rho, hle])
    rw [hgfn a1, hgfn a2] at h; simpa [A2, M2T.rho] using h
  · intro a
    rw [M2T.dsumTree_delta]
    have hmem : L1[(M2T.dsumTreeDecomp L1 a).1] ∈ L1 := List.getElem_mem _
    have := L1[(M2T.dsumTreeDecomp L1 a).1].delta_le_ord (M2T.dsumTreeDecomp L1 a).2
    rw [h1 _ hmem] at this; omega

end MonotoneDoubleForests

/-!
## Section 3: Reducing Ordinal Terms to Double Trees (Carlson 2017 §§2–3)

We define `PsiColl`, `Psi` (`Ψ_u`), and `toM2T` (`T(a)` for principal `a ∈ OT(ω)`),
and prove Carlson (2017) Lemmas 3.6–3.8, the descending-sequence covering lemma,
head cancellation `dsum_cancel_head`, **Theorem 3.9** (`T(a) ≼_c T(b) → a ≼ b`),
and **Corollary 3.12** (`ρ(T(a_1), …, T(a_m)) ≼_c ρ(T(b_1), …, T(b_n)) → a ≼ b`).
-/

section ReducingOT

/-- A list of monotone double trees is order-descending if `ord(T_{i+1}) ≤ ord(T_i)`. -/
def OrderDesc (L : List M2T) : Prop :=
  L.Pairwise (fun A B => B.ord ≤ A.ord)

theorem orderDesc_nil : OrderDesc [] := List.Pairwise.nil

theorem orderDesc_filter {L : List M2T} (h : OrderDesc L) (p : M2T → Bool) :
    OrderDesc (L.filter p) :=
  h.filter p

theorem orderDesc_cons_of_le {A : M2T} {L : List M2T}
    (hA : ∀ B ∈ L, B.ord ≤ A.ord) (hL : OrderDesc L) :
    OrderDesc (A :: L) :=
  List.pairwise_cons.2 ⟨hA, hL⟩

/-- Maximum order of an order-descending list of trees (the head's order, or 0 if empty). -/
def maxOrd : List M2T → ℕ
  | [] => 0
  | T :: _ => T.ord

theorem ord_le_maxOrd {L : List M2T} (h : OrderDesc L) {T : M2T} (hT : T ∈ L) :
    T.ord ≤ maxOrd L := by
  cases L with
  | nil => simp at hT
  | cons A rest =>
    simp only [maxOrd]
    rcases List.mem_cons.mp hT with rfl | hmem
    · exact le_rfl
    · exact (List.pairwise_cons.1 h).1 T hmem

/-- Helper returning `PsiColl u L` bundled with its order `u`. -/
def PsiCollAux (u : ℕ) (L : List M2T) (hdesc : OrderDesc L) (_hgt : ∀ T ∈ L, u < T.ord) :
    { T : M2T // T.ord = u } :=
  let hi := L.filter (fun T => decide (u + 1 < T.ord))
  let eq := L.filter (fun T => decide (T.ord = u + 1))
  if hhi : hi = [] then
    ⟨M2T.coll u eq (fun T hT => by
      have := (List.mem_filter.1 hT).2; simpa using this),
     M2T.coll_ord u eq _⟩
  else
    have hhi_desc : OrderDesc hi := orderDesc_filter hdesc _
    have hhi_gt : ∀ T ∈ hi, u + 1 < T.ord := fun T hT => by
      have := (List.mem_filter.1 hT).2; simpa using this
    have _hterm : maxOrd hi - (u + 1) < maxOrd L - u := by
      cases hhi_eq : hi with
      | nil => exact False.elim (hhi hhi_eq)
      | cons A rest =>
        have hAmem : A ∈ hi := by rw [hhi_eq]; exact List.mem_cons_self
        have hAL : A ∈ L := (List.mem_filter.1 hAmem).1
        have hAgt : u + 1 < A.ord := hhi_gt A hAmem
        have hAle : A.ord ≤ maxOrd L := ord_le_maxOrd hdesc hAL
        change A.ord - (u + 1) < maxOrd L - u
        omega
    let head := PsiCollAux (u + 1) hi hhi_desc hhi_gt
    ⟨M2T.coll u (head.val :: eq) (fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hmem
      · exact head.property
      · have := (List.mem_filter.1 hmem).2; simpa using this),
     M2T.coll_ord u _ _⟩
termination_by maxOrd L - u

/-- `PsiColl u L`: Carlson (2017) Def. 2.9, `Ψ_u(T_1, …, T_m)` when every `T ∈ L` has `u < T.ord`. -/
def PsiColl (u : ℕ) (L : List M2T) (hdesc : OrderDesc L) (hgt : ∀ T ∈ L, u < T.ord) : M2T :=
  (PsiCollAux u L hdesc hgt).val

theorem PsiColl_ord (u : ℕ) (L : List M2T) (hdesc : OrderDesc L) (hgt : ∀ T ∈ L, u < T.ord) :
    (PsiColl u L hdesc hgt).ord = u :=
  (PsiCollAux u L hdesc hgt).property

/-- `Psi u L`: Carlson (2017) Defs. 2.9 & 2.14, `Ψ_u(T_1, …, T_m)` for any order-descending list `L`. -/
def Psi (u : ℕ) (L : List M2T) (hdesc : OrderDesc L) : M2T :=
  let hi := L.filter (fun T => decide (u < T.ord))
  let lo := L.filter (fun T => decide (T.ord ≤ u))
  if hhi : hi = [] then
    M2T.expu u lo (fun T hT => by have := (List.mem_filter.1 hT).2; simpa using this)
  else if hlo : lo = [] then
    PsiColl u hi (orderDesc_filter hdesc _) (fun T hT => by
      have := (List.mem_filter.1 hT).2; simpa using this)
  else
    let head := PsiColl u hi (orderDesc_filter hdesc _) (fun T hT => by
      have := (List.mem_filter.1 hT).2; simpa using this)
    M2T.expu u (head :: lo) (fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hmem
      · rw [PsiColl_ord]
      · have := (List.mem_filter.1 hmem).2; simpa using this)

theorem Psi_ord (u : ℕ) (L : List M2T) (hdesc : OrderDesc L) :
    (Psi u L hdesc).ord = u := by
  unfold Psi
  dsimp only
  split_ifs
  · exact M2T.expu_ord u _ _
  · exact PsiColl_ord u _ _ _
  · exact M2T.expu_ord u _ _

/-- Membership and filtering helpers for `IsOT` and `SubscriptsLt`. -/
theorem isOTP_of_mem_isOT {as : Term} (h : IsOT as) {x : PTerm} (hx : x ∈ as) : IsOTP x := by
  induction as with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact ih h.2.1 hx'

theorem isOT_pairwise {as : Term} (h : IsOT as) : as.Pairwise (fun x y => PLE y x) := by
  induction as with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact List.pairwise_cons.2 ⟨h.2.2, ih h.2.1⟩

theorem isOT_filter (p : PTerm → Bool) {as : Term} (h : IsOT as) : IsOT (as.filter p) := by
  induction as with
  | nil => trivial
  | cons x xs ih =>
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx]
      refine ⟨h.1, ih h.2.1, fun y hy => h.2.2 y (List.mem_filter.1 hy).1⟩
    · rw [List.filter_cons_of_neg hx]
      exact ih h.2.1

theorem subscriptsLt_filter (p : PTerm → Bool) {w : OrdIdx} {as : Term}
    (h : Term.SubscriptsLt w as) : Term.SubscriptsLt w (as.filter p) := by
  induction as with
  | nil => trivial
  | cons x xs ih =>
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx]; exact ⟨h.1, ih h.2⟩
    · rw [List.filter_cons_of_neg hx]; exact ih h.2

/-- Natural-number order of a principal term in `OT(ω)`. -/
def PTerm.natOrd : (a : PTerm) → a.SubscriptsLt .omega → ℕ
  | .D (.fin u) _, _ => u
  | .D .omega _, h => False.elim (OrdIdx.not_omega_lt .omega h.1)

theorem PTerm.ord_eq_fin_natOrd (a : PTerm) (h : a.SubscriptsLt .omega) :
    a.ord = .fin (a.natOrd h) := by
  cases a with | D v as =>
  cases v with
  | fin u => rfl
  | omega => exact False.elim (OrdIdx.not_omega_lt .omega h.1)

theorem PTerm.natOrd_le_of_PLE {a b : PTerm} {ha : a.SubscriptsLt .omega} {hb : b.SubscriptsLt .omega}
    (h : PLE a b) : a.natOrd ha ≤ b.natOrd hb := by
  have hle := ord_le_of_PLE h
  rw [PTerm.ord_eq_fin_natOrd a ha, PTerm.ord_eq_fin_natOrd b hb] at hle
  rcases hle with hlt | heq
  · exact Nat.le_of_lt ((OrdIdx.fin_lt_fin _ _).1 hlt)
  · injection heq with h'
    exact h'.le

theorem Term.wt_mem_lt {x : PTerm} {as : Term} (hx : x ∈ as) : x.wt < Term.wt as := by
  induction as with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp only [Term.wt]; omega
    · have := ih hx'; simp only [Term.wt]; omega

/-- Auxiliary recursion for `T(a)` bundled with `T(a).ord = a.natOrd` (Carlson 2017 Def. 3.5). -/
def toM2TAux : (a : PTerm) → (ha : IsOTPBelow .omega a) → { T : M2T // T.ord = a.natOrd ha.2 }
  | .D (.fin u) as, ha =>
    have hmap : ∀ x ∈ as, IsOTPBelow .omega x := fun x hx =>
      ⟨isOTP_of_mem_isOT ha.1.1 hx, Term.subscriptsLt_mem ha.2.2 hx⟩
    let childFn : (p : { x // x ∈ as }) → { T : M2T // T.ord = p.val.natOrd (hmap p.val p.property).2 } :=
      fun ⟨x, hx⟩ =>
        have _ : x.wt < (PTerm.D (.fin u) as).wt := by
          have := Term.wt_mem_lt hx
          simp only [PTerm.wt]; omega
        toM2TAux x (hmap x hx)
    let trees : List M2T := as.attach.map (fun p => (childFn p).val)
    have hdesc : OrderDesc trees := by
      have hpw : as.Pairwise (fun x y => PLE y x) := isOT_pairwise ha.1.1
      have hpw_att : as.attach.Pairwise (fun x y => PLE y.val x.val) := by
        rw [List.pairwise_iff_getElem] at hpw ⊢
        intro i j hi hj hij
        simpa using hpw i j (by simpa using hi) (by simpa using hj) hij
      rw [OrderDesc, List.pairwise_map]
      refine hpw_att.imp ?_
      intro x y hxy
      show (childFn y).val.ord ≤ (childFn x).val.ord
      rw [(childFn y).property, (childFn x).property]
      exact PTerm.natOrd_le_of_PLE hxy
    ⟨Psi u trees hdesc, Psi_ord u trees hdesc⟩
  | .D .omega _, ha => False.elim (OrdIdx.not_omega_lt .omega ha.2.1)
termination_by a => a.wt

/-- **Carlson (2017) Def. 3.5**: the monotone double tree `T(a)` associated with principal `a ∈ OT(ω)`. -/
def toM2T (a : PTerm) (ha : IsOTPBelow .omega a) : M2T :=
  (toM2TAux a ha).val

/-- **Carlson (2017) Lemma 3.6**: `ord(T(a)) = ord(a)`. -/
theorem toM2T_ord (a : PTerm) (ha : IsOTPBelow .omega a) :
    (toM2T a ha).ord = a.natOrd ha.2 :=
  (toM2TAux a ha).property

theorem toM2T_ord_fin (u : ℕ) (as : Term) (ha : IsOTPBelow .omega (.D (.fin u) as)) :
    (toM2T (.D (.fin u) as) ha).ord = u :=
  toM2T_ord (.D (.fin u) as) ha

/-- List of child trees `[T(a_1), …, T(a_m)]` for `as : Term` in `OT(ω)`. -/
def termTrees (as : Term) (has : IsOTBelow .omega as) : List M2T :=
  as.attach.map (fun ⟨x, hx⟩ =>
    toM2T x ⟨isOTP_of_mem_isOT has.1 hx, Term.subscriptsLt_mem has.2 hx⟩)

theorem termTrees_length (as : Term) (has : IsOTBelow .omega as) :
    (termTrees as has).length = as.length := by
  simp [termTrees]

theorem termTrees_getElem (as : Term) (has : IsOTBelow .omega as) (i : ℕ) (hi : i < as.length) :
    (termTrees as has)[i]'(by simpa [termTrees_length] using hi) =
      toM2T as[i] ⟨isOTP_of_mem_isOT has.1 (List.getElem_mem hi),
                   Term.subscriptsLt_mem has.2 (List.getElem_mem hi)⟩ := by
  simp [termTrees]

theorem termTrees_orderDesc (as : Term) (has : IsOTBelow .omega as) :
    OrderDesc (termTrees as has) := by
  have hpw : as.Pairwise (fun x y => PLE y x) := isOT_pairwise has.1
  have hpw_att : as.attach.Pairwise (fun x y => PLE y.val x.val) := by
    rw [List.pairwise_iff_getElem] at hpw ⊢
    intro i j hi hj hij
    simpa using hpw i j (by simpa using hi) (by simpa using hj) hij
  rw [OrderDesc, termTrees, List.pairwise_map]
  refine hpw_att.imp ?_
  intro x y hxy
  show (toM2T y.val _).ord ≤ (toM2T x.val _).ord
  rw [toM2T_ord, toM2T_ord]
  exact PTerm.natOrd_le_of_PLE hxy

theorem toM2T_eq_Psi (u : ℕ) (as : Term) (ha : IsOTPBelow .omega (.D (.fin u) as)) :
    toM2T (.D (.fin u) as) ha =
      Psi u (termTrees as ⟨ha.1.1, ha.2.2⟩) (termTrees_orderDesc as ⟨ha.1.1, ha.2.2⟩) := by
  simp only [toM2T, toM2TAux, termTrees]

theorem termTrees_congr {a b : Term} (h : a = b) (ha : IsOTBelow .omega a) (hb : IsOTBelow .omega b) :
    termTrees a ha = termTrees b hb := by
  subst h; rfl

/-- Filtering `termTrees` by a predicate on `T.ord` corresponds to filtering `as` by the
corresponding predicate on `x.ord`. -/
theorem termTrees_filter_ord (p : ℕ → Bool) (as : Term) (has : IsOTBelow .omega as) :
    (termTrees as has).filter (fun T => p T.ord) =
      termTrees (as.filter (fun x => match x with | .D (.fin k) _ => p k | .D .omega _ => false))
        ⟨isOT_filter _ has.1, subscriptsLt_filter _ has.2⟩ := by
  induction as with
  | nil => simp [termTrees]
  | cons x xs ih =>
    have hxs : IsOTBelow .omega xs := ⟨has.1.2.1, has.2.2⟩
    have hx : IsOTPBelow .omega x := ⟨has.1.1, has.2.1⟩
    have hcons : termTrees (x :: xs) has = toM2T x hx :: termTrees xs hxs := by
      simp [termTrees, List.attach_cons]
    rw [hcons]
    cases x with | D v ds =>
    cases v with
    | omega => exact False.elim (OrdIdx.not_omega_lt .omega has.2.1.1)
    | fin k =>
      have hord : (toM2T (.D (.fin k) ds) hx).ord = k := toM2T_ord_fin k ds hx
      let f : PTerm → Bool := fun x => match x with | .D (.fin k) _ => p k | .D .omega _ => false
      by_cases hpk : p k = true
      · rw [List.filter_cons_of_pos (by rw [hord]; exact hpk)]
        have hflt : (PTerm.D (.fin k) ds :: xs).filter f = PTerm.D (.fin k) ds :: xs.filter f :=
          List.filter_cons_of_pos hpk
        have hmem_ot : IsOTBelow .omega (PTerm.D (.fin k) ds :: xs.filter f) := by
          rw [← hflt]; exact ⟨isOT_filter f has.1, subscriptsLt_filter f has.2⟩
        rw [termTrees_congr hflt ⟨isOT_filter f has.1, subscriptsLt_filter f has.2⟩ hmem_ot]
        have hcons2 : termTrees (.D (.fin k) ds :: xs.filter f) hmem_ot =
            toM2T (.D (.fin k) ds) hx ::
            termTrees (xs.filter f) ⟨isOT_filter f hxs.1, subscriptsLt_filter f hxs.2⟩ := by
          simp [termTrees, List.attach_cons]
        rw [hcons2, ih hxs]
      · rw [List.filter_cons_of_neg (by rw [hord]; exact hpk)]
        have hflt : (PTerm.D (.fin k) ds :: xs).filter f = xs.filter f :=
          List.filter_cons_of_neg hpk
        rw [termTrees_congr hflt ⟨isOT_filter f has.1, subscriptsLt_filter f has.2⟩
              ⟨isOT_filter f hxs.1, subscriptsLt_filter f hxs.2⟩]
        exact ih hxs

/-- Helper predicate on `PTerm` matching `u < T.ord`, `T.ord ≤ u`, `T.ord = u + 1`. -/
def pOrdGt (w : ℕ) : PTerm → Bool
  | .D (.fin k) _ => decide (w < k)
  | .D .omega _ => false

def pOrdLe (w : ℕ) : PTerm → Bool
  | .D (.fin k) _ => decide (k ≤ w)
  | .D .omega _ => false

def pOrdEq (w : ℕ) : PTerm → Bool
  | .D (.fin k) _ => decide (k = w)
  | .D .omega _ => false

theorem filter_split_term (w : ℕ) (as : Term) (has : IsOTBelow .omega as) :
    as = as.filter (pOrdGt w) ++ as.filter (pOrdLe w) := by
  induction as with
  | nil => simp
  | cons x xs ih =>
    have hxs : IsOTBelow .omega xs := ⟨has.1.2.1, has.2.2⟩
    cases x with | D v ds =>
    cases v with
    | omega => exact False.elim (OrdIdx.not_omega_lt .omega has.2.1.1)
    | fin k =>
      by_cases hk : w < k
      · rw [List.filter_cons_of_pos (by simp [pOrdGt, hk]),
            List.filter_cons_of_neg (by simp [pOrdLe]; omega),
            List.cons_append]
        exact congrArg (PTerm.D (.fin k) ds :: ·) (ih hxs)
      · have hhi_xs : xs.filter (pOrdGt w) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          cases y with | D vy _ =>
          cases vy with
          | omega => simp [pOrdGt]
          | fin ky =>
            have hle := PTerm.natOrd_le_of_PLE (ha := Term.subscriptsLt_mem has.2.2 hy)
              (hb := has.2.1) (has.1.2.2 _ hy)
            simp [PTerm.natOrd] at hle
            simp [pOrdGt]; omega
        have hlo_xs : xs.filter (pOrdLe w) = xs := by
          rw [List.filter_eq_self]
          intro y hy
          cases y with | D vy _ =>
          cases vy with
          | omega => exact False.elim (OrdIdx.not_omega_lt .omega (Term.subscriptsLt_mem has.2.2 hy).1)
          | fin ky =>
            have hle := PTerm.natOrd_le_of_PLE (ha := Term.subscriptsLt_mem has.2.2 hy)
              (hb := has.2.1) (has.1.2.2 _ hy)
            simp [PTerm.natOrd] at hle
            simp [pOrdLe]; omega
        rw [List.filter_cons_of_neg (by simp [pOrdGt, hk]),
            List.filter_cons_of_pos (by simp [pOrdLe]; omega),
            hhi_xs, hlo_xs, List.nil_append]

/-- Prefix preservation of `IsOTPBelow .omega`: if `D_u (hi ++ lo) ∈ OT(ω)` then `D_u hi ∈ OT(ω)`. -/
theorem isOTPBelow_prefix {u : ℕ} {hi lo : Term}
    (ha : IsOTPBelow .omega (.D (.fin u) (hi ++ lo))) :
    IsOTPBelow .omega (.D (.fin u) hi) :=
  ⟨lemma_3_2 ha.1, OrdIdx.fin_lt_omega u, (Term.subscriptsLt_append.1 ha.2.2).1⟩

/-- **Carlson (2017) Lemma 3.7** (all 4 exact decomposition equations for `toM2T (.D (.fin u) as)`). -/
theorem toM2T_eq_expu_hi_nil {u : ℕ} {as : Term} (ha : IsOTPBelow .omega (.D (.fin u) as))
    (hhi : as.filter (pOrdGt u) = []) :
    toM2T (.D (.fin u) as) ha =
      M2T.expu u (termTrees as ⟨ha.1.1, ha.2.2⟩) (fun T hT => by
        rw [termTrees, List.mem_map] at hT
        rcases hT with ⟨⟨x, hx⟩, _, rfl⟩
        rw [toM2T_ord]
        cases x with | D v ds =>
        cases v with
        | omega => exact False.elim (OrdIdx.not_omega_lt .omega (Term.subscriptsLt_mem ha.2.2 hx).1)
        | fin k =>
          have hnot : pOrdGt u (.D (.fin k) ds) ≠ true := fun h => by
            have := List.mem_filter.2 ⟨hx, h⟩
            rw [hhi] at this; simp at this
          simp [pOrdGt] at hnot; exact hnot) := by
  have has : IsOTBelow .omega as := ⟨ha.1.1, ha.2.2⟩
  have hlo : as.filter (pOrdLe u) = as := by
    have hsp := filter_split_term u as has
    rw [hhi, List.nil_append] at hsp; exact hsp.symm
  rw [toM2T_eq_Psi]
  unfold Psi
  have hf1 : (termTrees as has).filter (fun T => decide (u < T.ord)) = [] := by
    rw [termTrees_filter_ord (fun k => decide (u < k)) as has]
    change termTrees (as.filter (pOrdGt u)) _ = []
    simp [hhi, termTrees]
  have hf2 : (termTrees as has).filter (fun T => decide (T.ord ≤ u)) = termTrees as has := by
    rw [termTrees_filter_ord (fun k => decide (k ≤ u)) as has]
    change termTrees (as.filter (pOrdLe u)) _ = termTrees as has
    simp [hlo]
  simp only [hf1, ↓reduceDIte]
  congr 1

theorem toM2T_eq_expu_hi_cons {u : ℕ} {as : Term} (ha : IsOTPBelow .omega (.D (.fin u) as))
    (hhi : as.filter (pOrdGt u) ≠ []) (hlo : as.filter (pOrdLe u) ≠ []) :
    let hi := as.filter (pOrdGt u)
    let lo := as.filter (pOrdLe u)
    have hha : IsOTPBelow .omega (.D (.fin u) hi) := by
      have hsp := filter_split_term u as ⟨ha.1.1, ha.2.2⟩
      have ha' : IsOTPBelow .omega (.D (.fin u) (hi ++ lo)) := hsp ▸ ha
      exact isOTPBelow_prefix ha'
    have hlo_ot : IsOTBelow .omega lo := ⟨isOT_filter _ ha.1.1, subscriptsLt_filter _ ha.2.2⟩
    toM2T (.D (.fin u) as) ha =
      M2T.expu u (toM2T (.D (.fin u) hi) hha :: termTrees lo hlo_ot) (fun T hT => by
        rcases List.mem_cons.mp hT with rfl | hmem
        · rw [toM2T_ord_fin]
        · rw [termTrees, List.mem_map] at hmem
          rcases hmem with ⟨⟨x, hx⟩, _, rfl⟩
          rw [toM2T_ord]
          have hfx := (List.mem_filter.1 hx).2
          cases x with | D v ds =>
          cases v with
          | omega => simp [pOrdLe] at hfx
          | fin k => simp [pOrdLe] at hfx; exact hfx) := by
  intro hi lo hha hlo_ot
  have has : IsOTBelow .omega as := ⟨ha.1.1, ha.2.2⟩
  have hf1 : (termTrees as has).filter (fun T => decide (u < T.ord)) =
      termTrees hi ⟨hha.1.1, hha.2.2⟩ :=
    termTrees_filter_ord (fun k => decide (u < k)) as has
  have hf2 : (termTrees as has).filter (fun T => decide (T.ord ≤ u)) = termTrees lo hlo_ot :=
    termTrees_filter_ord (fun k => decide (k ≤ u)) as has
  have hf1_ne : (termTrees as has).filter (fun T => decide (u < T.ord)) ≠ [] := by
    rw [hf1]; intro h; apply hhi
    have := congrArg List.length h; rw [termTrees_length] at this
    exact List.eq_nil_of_length_eq_zero this
  have hf2_ne : (termTrees as has).filter (fun T => decide (T.ord ≤ u)) ≠ [] := by
    rw [hf2]; intro h; apply hlo
    have := congrArg List.length h; rw [termTrees_length] at this
    exact List.eq_nil_of_length_eq_zero this
  have hhead : PsiColl u ((termTrees as has).filter (fun T => decide (u < T.ord)))
      (orderDesc_filter (termTrees_orderDesc as has) _)
      (fun T hT => by have := (List.mem_filter.1 hT).2; simpa using this) =
      toM2T (.D (.fin u) hi) hha := by
    rw [toM2T_eq_Psi]
    unfold Psi
    have hhi_gt : hi.filter (pOrdGt u) = hi := by
      rw [List.filter_eq_self]; intro x hx; exact (List.mem_filter.1 hx).2
    have hhi_le : hi.filter (pOrdLe u) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx
      have hgx := (List.mem_filter.1 hx).2
      cases x with | D v _ =>
      cases v with
      | omega => simp [pOrdLe]
      | fin k => simp [pOrdGt] at hgx; simp [pOrdLe]; omega
    have h1 : (termTrees hi ⟨hha.1.1, hha.2.2⟩).filter (fun T => decide (u < T.ord)) =
        termTrees hi ⟨hha.1.1, hha.2.2⟩ := by
      rw [termTrees_filter_ord (fun k => decide (u < k)) hi ⟨hha.1.1, hha.2.2⟩]
      change termTrees (hi.filter (pOrdGt u)) _ = termTrees hi _
      simp [hhi_gt]
    have h2 : (termTrees hi ⟨hha.1.1, hha.2.2⟩).filter (fun T => decide (T.ord ≤ u)) = [] := by
      rw [termTrees_filter_ord (fun k => decide (k ≤ u)) hi ⟨hha.1.1, hha.2.2⟩]
      change termTrees (hi.filter (pOrdLe u)) _ = []
      simp [hhi_le, termTrees]
    have h1_ne : (termTrees hi ⟨hha.1.1, hha.2.2⟩).filter (fun T => decide (u < T.ord)) ≠ [] := by
      rw [h1]; intro h; apply hhi
      have := congrArg List.length h; rw [termTrees_length] at this
      exact List.eq_nil_of_length_eq_zero this
    simp only [h1_ne, ↓reduceDIte, h2]
    congr 1
    rw [hf1, h1]
  rw [toM2T_eq_Psi]
  unfold Psi
  simp only [hf1_ne, hf2_ne, ↓reduceDIte]
  congr 1
  rw [hhead, hf2]

theorem toM2T_eq_coll_hi_nil {u : ℕ} {as : Term} (ha : IsOTPBelow .omega (.D (.fin u) as))
    (has_ne : as ≠ []) (hlo : as.filter (pOrdLe u) = []) (hhi1 : as.filter (pOrdGt (u + 1)) = []) :
    toM2T (.D (.fin u) as) ha =
      M2T.coll u (termTrees as ⟨ha.1.1, ha.2.2⟩) (fun T hT => by
        rw [termTrees, List.mem_map] at hT
        rcases hT with ⟨⟨x, hx⟩, _, rfl⟩
        rw [toM2T_ord]
        cases x with | D v ds =>
        cases v with
        | omega => exact False.elim (OrdIdx.not_omega_lt .omega (Term.subscriptsLt_mem ha.2.2 hx).1)
        | fin k =>
          have h1 : pOrdLe u (.D (.fin k) ds) ≠ true := fun h => by
            have := List.mem_filter.2 ⟨hx, h⟩; rw [hlo] at this; simp at this
          have h2 : pOrdGt (u + 1) (.D (.fin k) ds) ≠ true := fun h => by
            have := List.mem_filter.2 ⟨hx, h⟩; rw [hhi1] at this; simp at this
          simp [pOrdLe] at h1; simp [pOrdGt] at h2; simp [PTerm.natOrd]; omega) := by
  have has : IsOTBelow .omega as := ⟨ha.1.1, ha.2.2⟩
  have hhi : as.filter (pOrdGt u) = as := by
    have hsp := filter_split_term u as has
    rw [hlo, List.append_nil] at hsp; exact hsp.symm
  have heq1 : as.filter (pOrdEq (u + 1)) = as := by
    rw [List.filter_eq_self]; intro x hx
    cases x with | D v ds =>
    cases v with
    | omega => exact False.elim (OrdIdx.not_omega_lt .omega (Term.subscriptsLt_mem ha.2.2 hx).1)
    | fin k =>
      have h1 : pOrdLe u (.D (.fin k) ds) ≠ true := fun h => by
        have := List.mem_filter.2 ⟨hx, h⟩; rw [hlo] at this; simp at this
      have h2 : pOrdGt (u + 1) (.D (.fin k) ds) ≠ true := fun h => by
        have := List.mem_filter.2 ⟨hx, h⟩; rw [hhi1] at this; simp at this
      simp [pOrdLe] at h1; simp [pOrdGt] at h2; simp [pOrdEq]; omega
  rw [toM2T_eq_Psi]
  unfold Psi
  have hf1 : (termTrees as has).filter (fun T => decide (u < T.ord)) = termTrees as has := by
    rw [termTrees_filter_ord (fun k => decide (u < k)) as has]
    change termTrees (as.filter (pOrdGt u)) _ = termTrees as has; simp [hhi]
  have hf2 : (termTrees as has).filter (fun T => decide (T.ord ≤ u)) = [] := by
    rw [termTrees_filter_ord (fun k => decide (k ≤ u)) as has]
    change termTrees (as.filter (pOrdLe u)) _ = []; simp [hlo, termTrees]
  have hf1_ne : (termTrees as has).filter (fun T => decide (u < T.ord)) ≠ [] := by
    rw [hf1]; intro h; apply has_ne
    have := congrArg List.length h; rw [termTrees_length] at this
    exact List.eq_nil_of_length_eq_zero this
  simp only [hf1_ne, hf2, ↓reduceDIte]
  unfold PsiColl
  rw [PsiCollAux]
  have h1 : ((termTrees as has).filter (fun T => decide (u < T.ord))).filter
      (fun T => decide (u + 1 < T.ord)) = [] := by
    rw [hf1, termTrees_filter_ord (fun k => decide (u + 1 < k)) as has]
    change termTrees (as.filter (pOrdGt (u + 1))) _ = []; simp [hhi1, termTrees]
  have h2 : ((termTrees as has).filter (fun T => decide (u < T.ord))).filter
      (fun T => decide (T.ord = u + 1)) = termTrees as has := by
    rw [hf1, termTrees_filter_ord (fun k => decide (k = u + 1)) as has]
    change termTrees (as.filter (pOrdEq (u + 1))) _ = termTrees as has; simp [heq1]
  simp only [h1, ↓reduceDIte]
  congr 1

theorem toM2T_eq_coll_hi_cons {u : ℕ} {as : Term} (ha : IsOTPBelow .omega (.D (.fin u) as))
    (hlo : as.filter (pOrdLe u) = []) (hhi1 : as.filter (pOrdGt (u + 1)) ≠ []) :
    let hi1 := as.filter (pOrdGt (u + 1))
    let eq1 := as.filter (pOrdEq (u + 1))
    have hha1 : IsOTPBelow .omega (.D (.fin (u + 1)) hi1) := by
      have ha1 : IsOTPBelow .omega (.D (.fin (u + 1)) as) :=
        ⟨lemma_3_1 ha.1 (Or.inl ((OrdIdx.fin_lt_fin u (u + 1)).2 (Nat.lt_succ_self u))),
         OrdIdx.fin_lt_omega (u + 1), ha.2.2⟩
      have hsp := filter_split_term (u + 1) as ⟨ha.1.1, ha.2.2⟩
      have ha1' : IsOTPBelow .omega (.D (.fin (u + 1)) (hi1 ++ as.filter (pOrdLe (u + 1)))) :=
        hsp ▸ ha1
      exact isOTPBelow_prefix ha1'
    have heq1_ot : IsOTBelow .omega eq1 := ⟨isOT_filter _ ha.1.1, subscriptsLt_filter _ ha.2.2⟩
    toM2T (.D (.fin u) as) ha =
      M2T.coll u (toM2T (.D (.fin (u + 1)) hi1) hha1 :: termTrees eq1 heq1_ot) (fun T hT => by
        rcases List.mem_cons.mp hT with rfl | hmem
        · exact toM2T_ord_fin (u + 1) hi1 hha1
        · rw [termTrees, List.mem_map] at hmem
          rcases hmem with ⟨⟨x, hx⟩, _, rfl⟩
          rw [toM2T_ord]
          have hfx := (List.mem_filter.1 hx).2
          cases x with | D v ds =>
          cases v with
          | omega => simp [pOrdEq] at hfx
          | fin k => simp [pOrdEq] at hfx; exact hfx) := by
  intro hi1 eq1 hha1 heq1_ot
  have has : IsOTBelow .omega as := ⟨ha.1.1, ha.2.2⟩
  have hhi : as.filter (pOrdGt u) = as := by
    have hsp := filter_split_term u as has
    rw [hlo, List.append_nil] at hsp; exact hsp.symm
  have hf1 : (termTrees as has).filter (fun T => decide (u < T.ord)) = termTrees as has := by
    rw [termTrees_filter_ord (fun k => decide (u < k)) as has]
    change termTrees (as.filter (pOrdGt u)) _ = termTrees as has; simp [hhi]
  have hf2 : (termTrees as has).filter (fun T => decide (T.ord ≤ u)) = [] := by
    rw [termTrees_filter_ord (fun k => decide (k ≤ u)) as has]
    change termTrees (as.filter (pOrdLe u)) _ = []; simp [hlo, termTrees]
  have has_ne : as ≠ [] := by
    intro h; apply hhi1; simp [h]
  have hf1_ne : (termTrees as has).filter (fun T => decide (u < T.ord)) ≠ [] := by
    rw [hf1]; intro h; apply has_ne
    have := congrArg List.length h; rw [termTrees_length] at this
    exact List.eq_nil_of_length_eq_zero this
  have h1 : ((termTrees as has).filter (fun T => decide (u < T.ord))).filter
      (fun T => decide (u + 1 < T.ord)) = termTrees hi1 ⟨hha1.1.1, hha1.2.2⟩ := by
    rw [hf1]; exact termTrees_filter_ord (fun k => decide (u + 1 < k)) as has
  have h1_ne : ((termTrees as has).filter (fun T => decide (u < T.ord))).filter
      (fun T => decide (u + 1 < T.ord)) ≠ [] := by
    rw [h1]; intro h; apply hhi1
    have := congrArg List.length h; rw [termTrees_length] at this
    exact List.eq_nil_of_length_eq_zero this
  have h2 : ((termTrees as has).filter (fun T => decide (u < T.ord))).filter
      (fun T => decide (T.ord = u + 1)) = termTrees eq1 heq1_ot := by
    rw [hf1]; exact termTrees_filter_ord (fun k => decide (k = u + 1)) as has
  have hhead : (PsiCollAux (u + 1)
      (((termTrees as has).filter (fun T => decide (u < T.ord))).filter
        (fun T => decide (u + 1 < T.ord)))
      (orderDesc_filter (orderDesc_filter (termTrees_orderDesc as has) _) _)
      (fun T hT => by have := (List.mem_filter.1 hT).2; simpa using this)).val =
      toM2T (.D (.fin (u + 1)) hi1) hha1 := by
    change PsiColl (u + 1) _ _ _ = toM2T (.D (.fin (u + 1)) hi1) hha1
    rw [toM2T_eq_Psi]
    unfold Psi
    have hhi1_gt : hi1.filter (pOrdGt (u + 1)) = hi1 := by
      rw [List.filter_eq_self]; intro x hx; exact (List.mem_filter.1 hx).2
    have hhi1_le : hi1.filter (pOrdLe (u + 1)) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx
      have hgx := (List.mem_filter.1 hx).2
      cases x with | D v _ =>
      cases v with
      | omega => simp [pOrdLe]
      | fin k => simp [pOrdGt] at hgx; simp [pOrdLe]; omega
    have hg1 : (termTrees hi1 ⟨hha1.1.1, hha1.2.2⟩).filter (fun T => decide (u + 1 < T.ord)) =
        termTrees hi1 ⟨hha1.1.1, hha1.2.2⟩ := by
      rw [termTrees_filter_ord (fun k => decide (u + 1 < k)) hi1 ⟨hha1.1.1, hha1.2.2⟩]
      change termTrees (hi1.filter (pOrdGt (u + 1))) _ = termTrees hi1 _; simp [hhi1_gt]
    have hg2 : (termTrees hi1 ⟨hha1.1.1, hha1.2.2⟩).filter (fun T => decide (T.ord ≤ u + 1)) = [] := by
      rw [termTrees_filter_ord (fun k => decide (k ≤ u + 1)) hi1 ⟨hha1.1.1, hha1.2.2⟩]
      change termTrees (hi1.filter (pOrdLe (u + 1))) _ = []; simp [hhi1_le, termTrees]
    have hg1_ne : (termTrees hi1 ⟨hha1.1.1, hha1.2.2⟩).filter (fun T => decide (u + 1 < T.ord)) ≠ [] := by
      rw [hg1]; intro h; apply hhi1
      have := congrArg List.length h; rw [termTrees_length] at this
      exact List.eq_nil_of_length_eq_zero this
    simp only [hg1_ne, hg2, ↓reduceDIte]
    congr 1
    rw [h1, hg1]
  rw [toM2T_eq_Psi]
  unfold Psi
  simp only [hf1_ne, hf2, ↓reduceDIte]
  unfold PsiColl
  rw [PsiCollAux]
  simp only [h1_ne, ↓reduceDIte]
  congr 1
  rw [hhead, h2]

/-! ### Section 3B: Structural lemmas, Lemma 3.8, head cancellation, Theorem 3.9 & Corollary 3.12 -/

def M2FIso.trans {A B C : M2F} (f : M2FIso A B) (g : M2FIso B C) : M2FIso A C where
  equiv := f.equiv.trans g.equiv
  map_le1 := fun x y => (f.map_le1 x y).trans (g.map_le1 _ _)
  map_le2 := fun x y => (f.map_le2 x y).trans (g.map_le2 _ _)
  map_delta := fun x => (f.map_delta x).trans (g.map_delta _)

theorem M2T.eq_delta {A B : M2T} (h : A = B) (x : Fin A.n) :
    B.delta (h ▸ x) = A.delta x := by subst h; rfl

theorem M2T.eq_min {A B : M2T} (h : A = B) (x : Fin A.n) (v : ℕ)
    (hmin : ∀ y, A.le1 y x → A.delta y = v → y = x) :
    ∀ y, B.le1 y (h ▸ x) → B.delta y = v → y = h ▸ x := by subst h; exact hmin

theorem M2T.eq_subT {A B : M2T} (h : A = B) (x : Fin A.n) :
    (A.toM2F.subT x).toM2F = (B.toM2F.subT (h ▸ x)).toM2F := by subst h; rfl

theorem M2T.mem_n_lt_sum {L : List M2T} {T : M2T} (hT : T ∈ L) :
    T.n < 1 + (L.map (fun S => S.n)).sum := by
  have hle : T.n ≤ (L.map (fun S => S.n)).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨T, hT, rfl⟩)
  omega

theorem M2T.mem_n_lt_coll {u : ℕ} {L : List M2T} {hord : ∀ T ∈ L, T.ord = u + 1}
    {T : M2T} (hT : T ∈ L) : T.n < (M2T.coll u L hord).n := by
  rw [M2T.coll_n]; exact M2T.mem_n_lt_sum hT

theorem M2T.mem_n_lt_expu {u : ℕ} {L : List M2T} {hord : ∀ T ∈ L, T.ord ≤ u}
    {T : M2T} (hT : T ∈ L) : T.n < (M2T.expu u L hord).n := by
  rw [M2T.expu_n]; exact M2T.mem_n_lt_sum hT

theorem M2T.subT_n_le (T : M2T) (x : Fin T.n) : (T.toM2F.subT x).n ≤ T.n := by
  classical
  change (Finset.univ.filter (fun z : Fin T.n => T.le1 x z)).card ≤ T.n
  calc (Finset.univ.filter (fun z : Fin T.n => T.le1 x z)).card
      ≤ (Finset.univ : Finset (Fin T.n)).card := Finset.card_filter_le _ _
    _ = T.n := by simp

/-- Every tree is isomorphic to its own root subtree `T_r ≃ T`. -/
theorem M2T.subT_root_iso (T : M2T) :
    Nonempty (M2FIso (T.toM2F.subT T.root).toM2F T.toM2F) := by
  classical
  let S : Finset (Fin T.n) := Finset.univ.filter (fun z => T.le1 T.root z)
  have hS : S = Finset.univ := by
    ext z; simp [S, T.root_le1 z]
  let e : Fin S.card ↪o Fin T.n := S.orderEmbOfFin rfl
  have hcard : S.card = T.n := by rw [hS]; simp
  have hbij : Function.Bijective e :=
    ⟨e.injective, ((Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, by simp [hcard]⟩).2⟩
  exact ⟨⟨Equiv.ofBijective e hbij, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl⟩⟩

/-- Restriction of a covering `exp_u(L1) → exp_u(L2)` to `⊕(L1) → ⊕(L2)`. -/
theorem M2T.expu_cov_dsum {u : ℕ} {L1 L2 : List M2T}
    (h1 : ∀ T ∈ L1, T.ord ≤ u) (h2 : ∀ T ∈ L2, T.ord ≤ u)
    (hcov : Covers (M2T.expu u L1 h1).toM2F (M2T.expu u L2 h2).toM2F) :
    Covers (M2F.dsum (L1.map M2T.toM2F)) (M2F.dsum (L2.map M2T.toM2F)) := by
  rcases hcov with ⟨f⟩
  let A1 := M2T.expu u L1 h1
  let A2 := M2T.expu u L2 h2
  let F1 := M2F.dsum (L1.map M2T.toM2F)
  let F2 := M2F.dsum (L2.map M2T.toM2F)
  have hnot_root : ∀ a : Fin F1.n, ∃ b : Fin F2.n,
      f.fn (finSumFinEquiv (.inr a)) = finSumFinEquiv (.inr b) := by
    intro a
    cases hfa : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr a))) with
    | inl r =>
      exfalso
      have hle1 : A2.le1 (f.fn A1.root) (f.fn (finSumFinEquiv (.inr a))) :=
        f.map_le1 A1.root _ (A1.root_le1 _)
      have hle2 : A2.le1 (f.fn (finSumFinEquiv (.inr a))) (f.fn A1.root) := by
        have : f.fn (finSumFinEquiv (.inr a)) = A2.root := by
          have h := (Equiv.symm_apply_eq finSumFinEquiv).1 hfa
          simpa [A2, M2T.expu, Subsingleton.elim r ⟨0, Nat.zero_lt_one⟩] using h
        rw [this]; exact A2.root_le1 _
      have heq := f.inj (A2.le1_antisymm _ _ hle1 hle2)
      have := congrArg finSumFinEquiv.symm heq
      simp [A1, M2T.expu] at this
    | inr b =>
      exact ⟨b, (Equiv.symm_apply_eq finSumFinEquiv).1 hfa⟩
  let gfn : Fin F1.n → Fin F2.n := fun a => Classical.choose (hnot_root a)
  have hgfn : ∀ a, f.fn (finSumFinEquiv (.inr a)) = finSumFinEquiv (.inr (gfn a)) :=
    fun a => Classical.choose_spec (hnot_root a)
  refine ⟨⟨gfn, ?_, ?_, ?_, ?_⟩⟩
  · intro a1 a2 heq
    exact Sum.inr_injective (finSumFinEquiv.injective (f.inj (by rw [hgfn a1, hgfn a2, heq])))
  · intro a1 a2 hle
    have h := f.map_le1 (finSumFinEquiv (.inr a1)) (finSumFinEquiv (.inr a2))
      (by simp [M2T.expu, hle])
    rw [hgfn a1, hgfn a2] at h; simpa [A2, M2T.expu] using h
  · intro a1 a2 hle
    have h := f.map_le2 (finSumFinEquiv (.inr a1)) (finSumFinEquiv (.inr a2))
      (by simp [M2T.expu, hle])
    rw [hgfn a1, hgfn a2] at h; simpa [A2, M2T.expu] using h
  · intro a
    have h := f.map_delta (finSumFinEquiv (.inr a))
    rw [hgfn a] at h; simpa [A1, A2, M2T.expu] using h

/-- Case 3 helper: a non-empty `coll_u(L1)` cannot map its root to the root of `exp_u(L2)`,
so it embeds into one of the children `L2[j]`. -/
theorem M2T.coll_cov_expu {u : ℕ} {L1 L2 : List M2T}
    (h1 : ∀ T ∈ L1, T.ord = u + 1) (h2 : ∀ T ∈ L2, T.ord ≤ u)
    (hne : L1 ≠ [])
    (hcov : Covers (M2T.coll u L1 h1).toM2F (M2T.expu u L2 h2).toM2F) :
    ∃ j : Fin L2.length, Covers (M2T.coll u L1 h1).toM2F L2[j].toM2F := by
  rcases hcov with ⟨f⟩
  let A1 := M2T.coll u L1 h1
  let A2 := M2T.expu u L2 h2
  let F2 := M2F.dsum (L2.map M2T.toM2F)
  have hpos1 : 0 < L1.length := List.length_pos_of_ne_nil hne
  let i0 : Fin L1.length := ⟨0, hpos1⟩
  let x1 : Fin A1.n := finSumFinEquiv (.inr ((M2T.dsumTreeIn L1 i0).fn L1[i0].root))
  have hx1_ne : x1 ≠ A1.root := by
    intro heq
    have := congrArg finSumFinEquiv.symm heq
    simp [x1, A1, M2T.coll] at this
  have hx1_le2 : A1.le2 A1.root x1 := by
    simp only [A1, M2T.coll, x1, Equiv.symm_apply_apply]
    rw [M2T.dsumTree_delta_in]
    exact h1 L1[i0] (List.getElem_mem _)
  have hnot_root : ∀ a : Fin A1.n, ∃ b : Fin F2.n, f.fn a = finSumFinEquiv (.inr b) := by
    intro a
    cases hfa : finSumFinEquiv.symm (f.fn a) with
    | inl r =>
      exfalso
      have ha_eq : f.fn a = A2.root := by
        have h := (Equiv.symm_apply_eq finSumFinEquiv).1 hfa
        simpa [A2, M2T.expu, Subsingleton.elim r ⟨0, Nat.zero_lt_one⟩] using h
      have hroot_eq : a = A1.root := by
        have hle1 : A2.le1 (f.fn A1.root) (f.fn a) := f.map_le1 A1.root a (A1.root_le1 a)
        have hle2 : A2.le1 (f.fn a) (f.fn A1.root) := by rw [ha_eq]; exact A2.root_le1 _
        exact (f.inj (A2.le1_antisymm _ _ hle1 hle2)).symm
      subst hroot_eq
      have hle2 := f.map_le2 A1.root x1 hx1_le2
      rw [ha_eq] at hle2
      cases hfx1 : finSumFinEquiv.symm (f.fn x1) with
      | inl r' =>
        have hx1_eq : f.fn x1 = A2.root := by
          have h := (Equiv.symm_apply_eq finSumFinEquiv).1 hfx1
          simpa [A2, M2T.expu, Subsingleton.elim r' ⟨0, Nat.zero_lt_one⟩] using h
        exact hx1_ne (f.inj (hx1_eq.trans ha_eq.symm))
      | inr _ =>
        simp [A2, M2T.expu, hfx1] at hle2
    | inr b =>
      exact ⟨b, (Equiv.symm_apply_eq finSumFinEquiv).1 hfa⟩
  let gfn : Fin A1.n → Fin F2.n := fun a => Classical.choose (hnot_root a)
  have hgfn : ∀ a, f.fn a = finSumFinEquiv (.inr (gfn a)) :=
    fun a => Classical.choose_spec (hnot_root a)
  let gCov : M2FCov A1.toM2F F2 := ⟨gfn,
    fun a1 a2 heq => f.inj (by rw [hgfn a1, hgfn a2, heq]),
    fun a1 a2 hle => by
      have h := f.map_le1 a1 a2 hle
      rw [hgfn a1, hgfn a2] at h; simpa [A2, M2T.expu] using h,
    fun a1 a2 hle => by
      have h := f.map_le2 a1 a2 hle
      rw [hgfn a1, hgfn a2] at h; simpa [A2, M2T.expu] using h,
    fun a => by
      have h := f.map_delta a
      rw [hgfn a] at h; simpa [A2, M2T.expu] using h⟩
  obtain ⟨j, g', _⟩ := cov_tree_dsum gCov
  let j' : Fin L2.length := ⟨j.val, by simpa using j.isLt⟩
  exact ⟨j', ⟨by simpa [j'] using g'⟩⟩

/-- Every vertex `x` of order `v` has a `≤₁`-minimal ancestor `x0 ≤₁ x` of order `v`,
and `T_x ≼_c T_{x0}`. -/
theorem M2T.minimal_of_delta (T : M2T) {v : ℕ} (x : Fin T.n) (hx : T.delta x = v) :
    ∃ x0 : Fin T.n, T.le1 x0 x ∧ T.delta x0 = v ∧
      (∀ y : Fin T.n, T.le1 y x0 → T.delta y = v → y = x0) ∧
      Covers (T.toM2F.subT x).toM2F (T.toM2F.subT x0).toM2F := by
  classical
  let anc : Fin T.n → Finset (Fin T.n) := fun z =>
    Finset.univ.filter (fun y => T.le1 y z ∧ T.delta y = v)
  have hmin : ∀ k : ℕ, ∀ z : Fin T.n, T.delta z = v → (anc z).card ≤ k →
      ∃ x0 : Fin T.n, T.le1 x0 z ∧ T.delta x0 = v ∧
        (∀ y : Fin T.n, T.le1 y x0 → T.delta y = v → y = x0) := by
    intro k
    induction k with
    | zero =>
      intro z hz hc
      have hmem : z ∈ anc z := by simp [anc, T.le1_refl z, hz]
      have hpos : 0 < (anc z).card := Finset.card_pos.2 ⟨z, hmem⟩
      omega
    | succ k ih =>
      intro z hz hc
      by_cases h : ∀ y : Fin T.n, T.le1 y z → T.delta y = v → y = z
      · exact ⟨z, T.le1_refl z, hz, h⟩
      · push Not at h
        rcases h with ⟨y, hyz, hyv, hyne⟩
        have hsub : anc y ⊂ anc z := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => ?_, fun heq => ?_⟩
          · simp only [anc, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            exact ⟨T.le1_trans w y z hw.1 hyz, hw.2⟩
          · have hz_in : z ∈ anc y := by
              rw [heq]; simp [anc, T.le1_refl z, hz]
            simp only [anc, Finset.mem_filter, Finset.mem_univ, true_and] at hz_in
            exact hyne (T.le1_antisymm y z hyz hz_in.1)
        have hlt : (anc y).card < (anc z).card := Finset.card_lt_card hsub
        obtain ⟨x0, hx0y, hx0v, hx0min⟩ := ih y hyv (by omega)
        exact ⟨x0, T.le1_trans x0 y z hx0y hyz, hx0v, hx0min⟩
  obtain ⟨x0, hx0x, hx0v, hx0min⟩ := hmin (anc x).card x hx le_rfl
  refine ⟨x0, hx0x, hx0v, hx0min, ?_⟩
  let Sx : Finset (Fin T.n) := Finset.univ.filter (fun z => T.le1 x z)
  let Sx0 : Finset (Fin T.n) := Finset.univ.filter (fun z => T.le1 x0 z)
  let ex : Fin Sx.card ↪o Fin T.n := Sx.orderEmbOfFin rfl
  let ex0 : Fin Sx0.card ↪o Fin T.n := Sx0.orderEmbOfFin rfl
  have himg : ∀ i : Fin Sx.card, ∃ j : Fin Sx0.card, ex0 j = ex i := fun i => by
    have hi : ex i ∈ Sx := Finset.orderEmbOfFin_mem Sx rfl i
    simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi0 : ex i ∈ Set.range ex0 := by
      rw [Finset.range_orderEmbOfFin]
      simp [Sx0, T.le1_trans x0 x (ex i) hx0x hi]
    exact hi0
  let gfn : Fin Sx.card → Fin Sx0.card := fun i => Classical.choose (himg i)
  have hgfn : ∀ i, ex0 (gfn i) = ex i := fun i => Classical.choose_spec (himg i)
  exact ⟨⟨gfn,
    fun i1 i2 heq => ex.injective (by rw [← hgfn i1, ← hgfn i2, heq]),
    fun i1 i2 hle => by
      change T.le1 (ex0 (gfn i1)) (ex0 (gfn i2))
      rw [hgfn i1, hgfn i2]; exact hle,
    fun i1 i2 hle => by
      change T.le2 (ex0 (gfn i1)) (ex0 (gfn i2))
      rw [hgfn i1, hgfn i2]; exact hle,
    fun i => by
      change T.delta (ex i) ≤ T.delta (ex0 (gfn i))
      rw [hgfn i]⟩⟩

theorem isPUSubtermList_of_filter {u : OrdIdx} {c : PTerm} {p : PTerm → Bool} {as : Term}
    (h : IsPUSubtermList u c (as.filter p)) : IsPUSubtermList u c as := by
  induction as with
  | nil => simp [IsPUSubtermList] at h
  | cons x xs ih =>
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx] at h
      rcases h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (ih h2)
    · rw [List.filter_cons_of_neg hx] at h
      exact Or.inr (ih h)

/-- **Carlson (2017) Lemma 3.8**: if `x ∈ T(a)` is `≤₁`-minimal among elements of order `v`,
then `T(a)_x ≃ T(c)` for some principal `v`-subterm `c` of `a` of order `v`. -/
theorem lemma_3_8_aux : ∀ N : ℕ, ∀ (a : PTerm) (ha : IsOTPBelow .omega a),
    (toM2T a ha).n ≤ N →
    ∀ (v : ℕ) (x : Fin (toM2T a ha).n),
      (toM2T a ha).delta x = v →
      (∀ y : Fin (toM2T a ha).n, (toM2T a ha).le1 y x → (toM2T a ha).delta y = v → y = x) →
      ∃ (c : PTerm) (hc : IsOTPBelow .omega c),
        IsPUSubterm (.fin v) c a ∧ c.ord = .fin v ∧
        Nonempty (M2FIso ((toM2T a ha).toM2F.subT x).toM2F (toM2T c hc).toM2F) := by
  intro N
  induction N with
  | zero =>
    intro a ha hle
    have hpos := (toM2T a ha).n_pos
    omega
  | succ N ih =>
    intro a ha hle v x hxv hxmin
    cases a with | D w as =>
    cases w with
    | omega => exact False.elim (OrdIdx.not_omega_lt .omega ha.2.1)
    | fin u =>
      have hvu : v ≤ u := by
        have h1 := (toM2T (.D (.fin u) as) ha).delta_le_ord x
        rw [hxv, toM2T_ord_fin] at h1; exact h1
      by_cases hveq : v = u
      · subst hveq
        have hxroot : x = (toM2T (.D (.fin v) as) ha).root := by
          have hr := (toM2T (.D (.fin v) as) ha).root_le1 x
          have hrd : (toM2T (.D (.fin v) as) ha).delta (toM2T (.D (.fin v) as) ha).root = v :=
            toM2T_ord_fin v as ha
          exact (hxmin _ hr hrd).symm
        subst hxroot
        exact ⟨.D (.fin v) as, ha, Or.inl rfl, rfl, M2T.subT_root_iso _⟩
      · have hvlt : v < u := lt_of_le_of_ne hvu hveq
        have hnu : ¬ (OrdIdx.fin u < OrdIdx.fin v) := by
          intro h; have := (OrdIdx.fin_lt_fin u v).1 h; omega
        -- Helper to step into a child tree `T(d)` of `expu u L`
        have step_expu : ∀ (L : List M2T) (hord : ∀ T ∈ L, T.ord ≤ u)
            (heqT : toM2T (.D (.fin u) as) ha = M2T.expu u L hord)
            (hchild : ∀ j : Fin L.length, ∃ (d : PTerm) (hd : IsOTPBelow .omega d),
              L[j] = toM2T d hd ∧
              (∀ c, c.ord = .fin v → IsPUSubterm (.fin v) c d → IsPUSubtermList (.fin v) c as)),
            ∃ (c : PTerm) (hc : IsOTPBelow .omega c),
              IsPUSubterm (.fin v) c (.D (.fin u) as) ∧ c.ord = .fin v ∧
              Nonempty (M2FIso ((toM2T (.D (.fin u) as) ha).toM2F.subT x).toM2F (toM2T c hc).toM2F) := by
          intro L hord heqT hchild
          let xE : Fin (M2T.expu u L hord).n := heqT ▸ x
          have hxE_v : (M2T.expu u L hord).delta xE = v :=
            (M2T.eq_delta heqT x).trans hxv
          have hxE_min : ∀ y, (M2T.expu u L hord).le1 y xE →
              (M2T.expu u L hord).delta y = v → y = xE :=
            M2T.eq_min heqT x v hxmin
          cases hxS : finSumFinEquiv.symm xE with
          | inl _ =>
            exfalso
            have : (M2T.expu u L hord).delta xE = u := by simp [M2T.expu, hxS]
            omega
          | inr yF =>
            let dec := M2T.dsumTreeDecomp L yF
            let j : Fin L.length := dec.1
            let y : Fin L[j].n := dec.2
            have hyRec : (M2T.dsumTreeIn L j).fn y = yF := M2T.dsumTreeIn_decomp L yF
            have hxE_eq : xE = finSumFinEquiv (.inr ((M2T.dsumTreeIn L j).fn y)) := by
              rw [hyRec]; exact (Equiv.symm_apply_eq finSumFinEquiv).1 hxS
            have hyv : L[j].delta y = v := by
              have h1 : (M2T.expu u L hord).delta xE = (M2F.dsum (L.map M2T.toM2F)).delta yF := by
                simp [M2T.expu, hxS]
              rw [hxE_v, ← hyRec, M2T.dsumTree_delta_in] at h1; exact h1.symm
            have hymin : ∀ z : Fin L[j].n, L[j].le1 z y → L[j].delta z = v → z = y := by
              intro z hzy hzv
              let zE : Fin (M2T.expu u L hord).n :=
                finSumFinEquiv (.inr ((M2T.dsumTreeIn L j).fn z))
              have hz_le1 : (M2T.expu u L hord).le1 zE xE := by
                rw [hxE_eq]; simp only [M2T.expu, zE, Equiv.symm_apply_apply]
                exact (M2T.dsumTreeIn L j).map_le1 z y hzy
              have hz_d : (M2T.expu u L hord).delta zE = v := by
                simp only [M2T.expu, zE, Equiv.symm_apply_apply, M2T.dsumTree_delta_in]; exact hzv
              have hzeq := hxE_min zE hz_le1 hz_d
              rw [hxE_eq] at hzeq
              exact (M2T.dsumTreeIn L j).inj (Sum.inr_injective (finSumFinEquiv.injective hzeq))
            obtain ⟨d, hd, hLj_eq, hsub_d⟩ := hchild j
            have hdn : (toM2T d hd).n ≤ N := by
              have hlt : L[j].n < (M2T.expu u L hord).n :=
                M2T.mem_n_lt_expu (List.getElem_mem _)
              rw [hLj_eq, ← heqT] at hlt; omega
            let yd : Fin (toM2T d hd).n := hLj_eq ▸ y
            have hydv : (toM2T d hd).delta yd = v := (M2T.eq_delta hLj_eq y).trans hyv
            have hydmin : ∀ z, (toM2T d hd).le1 z yd → (toM2T d hd).delta z = v → z = yd :=
              M2T.eq_min hLj_eq y v hymin
            obtain ⟨c, hc, hcd, hcord, ⟨iso2⟩⟩ := ih d hd hdn v yd hydv hydmin
            have ⟨iso1⟩ := expu_subT_iso hord j y
            have iso_step : M2FIso ((toM2T (.D (.fin u) as) ha).toM2F.subT x).toM2F
                (L[j].toM2F.subT y).toM2F := by
              have h1 : ((toM2T (.D (.fin u) as) ha).toM2F.subT x).toM2F =
                  ((M2T.expu u L hord).toM2F.subT
                    (finSumFinEquiv (.inr ((M2T.dsumTreeIn L j).fn y)))).toM2F := by
                rw [← hxE_eq]; exact M2T.eq_subT heqT x
              rw [h1]; exact iso1
            have iso_step2 : M2FIso (L[j].toM2F.subT y).toM2F (toM2T c hc).toM2F := by
              rw [M2T.eq_subT hLj_eq y]; exact iso2
            exact ⟨c, hc, Or.inr ⟨hnu, hsub_d c hcord hcd⟩, hcord, ⟨iso_step.trans iso_step2⟩⟩
        -- Helper to step into a child tree `T(d)` of `coll u L`
        have step_coll : ∀ (L : List M2T) (hord : ∀ T ∈ L, T.ord = u + 1)
            (heqT : toM2T (.D (.fin u) as) ha = M2T.coll u L hord)
            (hchild : ∀ j : Fin L.length, ∃ (d : PTerm) (hd : IsOTPBelow .omega d),
              L[j] = toM2T d hd ∧
              (∀ c, c.ord = .fin v → IsPUSubterm (.fin v) c d → IsPUSubtermList (.fin v) c as)),
            ∃ (c : PTerm) (hc : IsOTPBelow .omega c),
              IsPUSubterm (.fin v) c (.D (.fin u) as) ∧ c.ord = .fin v ∧
              Nonempty (M2FIso ((toM2T (.D (.fin u) as) ha).toM2F.subT x).toM2F (toM2T c hc).toM2F) := by
          intro L hord heqT hchild
          let xC : Fin (M2T.coll u L hord).n := heqT ▸ x
          have hxC_v : (M2T.coll u L hord).delta xC = v :=
            (M2T.eq_delta heqT x).trans hxv
          have hxC_min : ∀ y, (M2T.coll u L hord).le1 y xC →
              (M2T.coll u L hord).delta y = v → y = xC :=
            M2T.eq_min heqT x v hxmin
          cases hxS : finSumFinEquiv.symm xC with
          | inl _ =>
            exfalso
            have : (M2T.coll u L hord).delta xC = u := by simp [M2T.coll, hxS]
            omega
          | inr yF =>
            let dec := M2T.dsumTreeDecomp L yF
            let j : Fin L.length := dec.1
            let y : Fin L[j].n := dec.2
            have hyRec : (M2T.dsumTreeIn L j).fn y = yF := M2T.dsumTreeIn_decomp L yF
            have hxC_eq : xC = finSumFinEquiv (.inr ((M2T.dsumTreeIn L j).fn y)) := by
              rw [hyRec]; exact (Equiv.symm_apply_eq finSumFinEquiv).1 hxS
            have hyv : L[j].delta y = v := by
              have h1 : (M2T.coll u L hord).delta xC = min ((M2F.dsum (L.map M2T.toM2F)).delta yF) u := by
                simp [M2T.coll, hxS]
              rw [hxC_v, ← hyRec, M2T.dsumTree_delta_in] at h1
              omega
            have hymin : ∀ z : Fin L[j].n, L[j].le1 z y → L[j].delta z = v → z = y := by
              intro z hzy hzv
              let zC : Fin (M2T.coll u L hord).n :=
                finSumFinEquiv (.inr ((M2T.dsumTreeIn L j).fn z))
              have hz_le1 : (M2T.coll u L hord).le1 zC xC := by
                rw [hxC_eq]; simp only [M2T.coll, zC, Equiv.symm_apply_apply]
                exact (M2T.dsumTreeIn L j).map_le1 z y hzy
              have hz_d : (M2T.coll u L hord).delta zC = v := by
                simp only [M2T.coll, zC, Equiv.symm_apply_apply, M2T.dsumTree_delta_in, hzv]
                omega
              have hzeq := hxC_min zC hz_le1 hz_d
              rw [hxC_eq] at hzeq
              exact (M2T.dsumTreeIn L j).inj (Sum.inr_injective (finSumFinEquiv.injective hzeq))
            obtain ⟨d, hd, hLj_eq, hsub_d⟩ := hchild j
            have hdn : (toM2T d hd).n ≤ N := by
              have hlt : L[j].n < (M2T.coll u L hord).n :=
                M2T.mem_n_lt_coll (List.getElem_mem _)
              rw [hLj_eq, ← heqT] at hlt; omega
            let yd : Fin (toM2T d hd).n := hLj_eq ▸ y
            have hydv : (toM2T d hd).delta yd = v := (M2T.eq_delta hLj_eq y).trans hyv
            have hydmin : ∀ z, (toM2T d hd).le1 z yd → (toM2T d hd).delta z = v → z = yd :=
              M2T.eq_min hLj_eq y v hymin
            obtain ⟨c, hc, hcd, hcord, ⟨iso2⟩⟩ := ih d hd hdn v yd hydv hydmin
            have ⟨iso1⟩ := coll_subT_iso hord j y (by omega)
            have iso_step : M2FIso ((toM2T (.D (.fin u) as) ha).toM2F.subT x).toM2F
                (L[j].toM2F.subT y).toM2F := by
              have h1 : ((toM2T (.D (.fin u) as) ha).toM2F.subT x).toM2F =
                  ((M2T.coll u L hord).toM2F.subT
                    (finSumFinEquiv (.inr ((M2T.dsumTreeIn L j).fn y)))).toM2F := by
                rw [← hxC_eq]; exact M2T.eq_subT heqT x
              rw [h1]; exact iso1
            have iso_step2 : M2FIso (L[j].toM2F.subT y).toM2F (toM2T c hc).toM2F := by
              rw [M2T.eq_subT hLj_eq y]; exact iso2
            exact ⟨c, hc, Or.inr ⟨hnu, hsub_d c hcord hcd⟩, hcord, ⟨iso_step.trans iso_step2⟩⟩
        -- Now split on the 4 cases of Lemma 3.7!
        by_cases hhi : as.filter (pOrdGt u) = []
        · exact step_expu _ _ (toM2T_eq_expu_hi_nil ha hhi) (fun j => by
            have hj : j.val < as.length := by simpa [termTrees_length] using j.isLt
            refine ⟨as[j.val]'hj, ⟨isOTP_of_mem_isOT ha.1.1 (List.getElem_mem hj),
              Term.subscriptsLt_mem ha.2.2 (List.getElem_mem hj)⟩,
              termTrees_getElem as ⟨ha.1.1, ha.2.2⟩ j.val hj,
              fun c _ hc => isPUSubtermList_of_mem (List.getElem_mem hj) hc⟩)
        · by_cases hlo : as.filter (pOrdLe u) = []
          · have has_ne : as ≠ [] := fun h => hhi (by simp [h])
            by_cases hhi1 : as.filter (pOrdGt (u + 1)) = []
            · exact step_coll _ _ (toM2T_eq_coll_hi_nil ha has_ne hlo hhi1) (fun j => by
                have hj : j.val < as.length := by simpa [termTrees_length] using j.isLt
                refine ⟨as[j.val]'hj, ⟨isOTP_of_mem_isOT ha.1.1 (List.getElem_mem hj),
                  Term.subscriptsLt_mem ha.2.2 (List.getElem_mem hj)⟩,
                  termTrees_getElem as ⟨ha.1.1, ha.2.2⟩ j.val hj,
                  fun c _ hc => isPUSubtermList_of_mem (List.getElem_mem hj) hc⟩)
            · exact step_coll _ _ (toM2T_eq_coll_hi_cons ha hlo hhi1) (fun j => by
                let hi1 := as.filter (pOrdGt (u + 1))
                let eq1 := as.filter (pOrdEq (u + 1))
                have hha1 : IsOTPBelow .omega (.D (.fin (u + 1)) hi1) := by
                  have ha1 : IsOTPBelow .omega (.D (.fin (u + 1)) as) :=
                    ⟨lemma_3_1 ha.1 (Or.inl ((OrdIdx.fin_lt_fin u (u + 1)).2 (Nat.lt_succ_self u))),
                     OrdIdx.fin_lt_omega (u + 1), ha.2.2⟩
                  have hsp := filter_split_term (u + 1) as ⟨ha.1.1, ha.2.2⟩
                  exact isOTPBelow_prefix (hsp ▸ ha1)
                rcases j with ⟨k, hk⟩
                cases k with
                | zero =>
                  refine ⟨.D (.fin (u + 1)) hi1, hha1, rfl, fun c hcord hc => ?_⟩
                  rcases hc with rfl | ⟨_, hsub⟩
                  · simp [PTerm.ord] at hcord; omega
                  · exact isPUSubtermList_of_filter hsub
                | succ k =>
                  have hk' : k < eq1.length := by simpa [termTrees_length] using Nat.lt_of_succ_lt_succ hk
                  have hmem_as : eq1[k]'hk' ∈ as := (List.mem_filter.1 (List.getElem_mem hk')).1
                  refine ⟨eq1[k]'hk', ⟨isOTP_of_mem_isOT ha.1.1 hmem_as,
                    Term.subscriptsLt_mem ha.2.2 hmem_as⟩,
                    termTrees_getElem eq1 ⟨isOT_filter _ ha.1.1, subscriptsLt_filter _ ha.2.2⟩ k hk',
                    fun c _ hc => isPUSubtermList_of_mem hmem_as hc⟩)
          · exact step_expu _ _ (toM2T_eq_expu_hi_cons ha hhi hlo) (fun j => by
              let hi := as.filter (pOrdGt u)
              let lo := as.filter (pOrdLe u)
              have hha : IsOTPBelow .omega (.D (.fin u) hi) := by
                have hsp := filter_split_term u as ⟨ha.1.1, ha.2.2⟩
                exact isOTPBelow_prefix (hsp ▸ ha)
              rcases j with ⟨k, hk⟩
              cases k with
              | zero =>
                refine ⟨.D (.fin u) hi, hha, rfl, fun c hcord hc => ?_⟩
                rcases hc with rfl | ⟨_, hsub⟩
                · simp [PTerm.ord] at hcord; omega
                · exact isPUSubtermList_of_filter hsub
              | succ k =>
                have hk' : k < lo.length := by simpa [termTrees_length] using Nat.lt_of_succ_lt_succ hk
                have hmem_as : lo[k]'hk' ∈ as := (List.mem_filter.1 (List.getElem_mem hk')).1
                refine ⟨lo[k]'hk', ⟨isOTP_of_mem_isOT ha.1.1 hmem_as,
                  Term.subscriptsLt_mem ha.2.2 hmem_as⟩,
                  termTrees_getElem lo ⟨isOT_filter _ ha.1.1, subscriptsLt_filter _ ha.2.2⟩ k hk',
                  fun c _ hc => isPUSubtermList_of_mem hmem_as hc⟩)

theorem lemma_3_8 (a : PTerm) (ha : IsOTPBelow .omega a) (v : ℕ) (x : Fin (toM2T a ha).n)
    (hxv : (toM2T a ha).delta x = v) :
    ∃ (c : PTerm) (hc : IsOTPBelow .omega c),
      IsPUSubterm (.fin v) c a ∧ c.ord = .fin v ∧
      Covers ((toM2T a ha).toM2F.subT x).toM2F (toM2T c hc).toM2F ∧
      (toM2T c hc).n ≤ (toM2T a ha).n := by
  obtain ⟨x0, _, hx0v, hx0min, hcov0⟩ := (toM2T a ha).minimal_of_delta x hxv
  obtain ⟨c, hc, hsub, hcord, ⟨iso⟩⟩ := lemma_3_8_aux (toM2T a ha).n a ha le_rfl v x0 hx0v hx0min
  have hcard : (toM2T c hc).n = ((toM2T a ha).toM2F.subT x0).n := by
    simpa using (Fintype.card_congr iso.equiv).symm
  refine ⟨c, hc, hsub, hcord, hcov0.trans ⟨iso.toCov⟩, ?_⟩
  rw [hcard]; exact (toM2T a ha).subT_n_le x0

/-- Order monotonicity of tree coverings: `A ≼_c B → A.ord ≤ B.ord`. -/
theorem ord_le_of_covers {A B : M2T} (h : Covers A.toM2F B.toM2F) : A.ord ≤ B.ord := by
  rcases h with ⟨f⟩
  exact le_trans (f.map_delta A.root) (B.delta_le_ord (f.fn A.root))

theorem PLT_of_PLE_of_PLT {a b c : PTerm} (h1 : PLE a b) (h2 : PLT b c) : PLT a c := by
  rcases h1 with hlt | rfl
  · exact PLT_trans hlt h2
  · exact h2

theorem PLT_of_PLT_of_PLE {a b c : PTerm} (h1 : PLT a b) (h2 : PLE b c) : PLT a c := by
  rcases h2 with hlt | rfl
  · exact PLT_trans h1 hlt
  · exact h1

/-- Head cancellation for disjoint sums with a tree head: `A ⊕ F1 ≼_c A ⊕ F2 → F1 ≼_c F2`. -/
theorem dsum_cancel_head {A : M2T} {F1 F2 : M2F}
    (hcov : Covers (M2F.dsum2 A.toM2F F1) (M2F.dsum2 A.toM2F F2)) :
    Covers F1 F2 := by
  classical
  rcases hcov with ⟨f⟩
  cases hr : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inl A.root))) with
  | inl r =>
    -- Case 1: `f` maps `A` into `A` (hence onto `A` by finiteness), so `f` maps `F1` into `F2`.
    have hA_in : ∀ a : Fin A.n, ∃ b : Fin A.n,
        f.fn (finSumFinEquiv (.inl a)) = finSumFinEquiv (.inl b) := by
      intro a
      cases hfa : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inl a))) with
      | inl b => exact ⟨b, (Equiv.symm_apply_eq finSumFinEquiv).1 hfa⟩
      | inr y =>
        exfalso
        have hle := f.map_le1 (finSumFinEquiv (.inl A.root)) (finSumFinEquiv (.inl a))
          (by simp only [M2F.dsum2, Equiv.symm_apply_apply]; exact A.root_le1 a)
        simp only [M2F.dsum2, hr, hfa] at hle
    let gA : Fin A.n → Fin A.n := fun a => Classical.choose (hA_in a)
    have hgA : ∀ a, f.fn (finSumFinEquiv (.inl a)) = finSumFinEquiv (.inl (gA a)) :=
      fun a => Classical.choose_spec (hA_in a)
    have hgA_inj : Function.Injective gA := fun a1 a2 heq =>
      Sum.inl_injective (finSumFinEquiv.injective (f.inj (by rw [hgA a1, hgA a2, heq])))
    have hgA_surj : Function.Surjective gA :=
      (Finite.injective_iff_surjective.1 hgA_inj)
    have hF_in : ∀ x : Fin F1.n, ∃ y : Fin F2.n,
        f.fn (finSumFinEquiv (.inr x)) = finSumFinEquiv (.inr y) := by
      intro x
      cases hfx : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr x))) with
      | inr y => exact ⟨y, (Equiv.symm_apply_eq finSumFinEquiv).1 hfx⟩
      | inl b =>
        exfalso
        obtain ⟨a, rfl⟩ := hgA_surj b
        have heq : f.fn (finSumFinEquiv (.inr x)) = f.fn (finSumFinEquiv (.inl a)) := by
          rw [hgA a]; exact (Equiv.symm_apply_eq finSumFinEquiv).1 hfx
        have := finSumFinEquiv.injective (f.inj heq)
        cases this
    let gF : Fin F1.n → Fin F2.n := fun x => Classical.choose (hF_in x)
    have hgF : ∀ x, f.fn (finSumFinEquiv (.inr x)) = finSumFinEquiv (.inr (gF x)) :=
      fun x => Classical.choose_spec (hF_in x)
    exact ⟨⟨gF,
      fun x1 x2 heq => Sum.inr_injective (finSumFinEquiv.injective (f.inj (by rw [hgF x1, hgF x2, heq]))),
      fun x1 x2 hle => by
        have h := f.map_le1 (finSumFinEquiv (.inr x1)) (finSumFinEquiv (.inr x2))
          (by simp [M2F.dsum2, hle])
        rw [hgF x1, hgF x2] at h; simpa [M2F.dsum2] using h,
      fun x1 x2 hle => by
        have h := f.map_le2 (finSumFinEquiv (.inr x1)) (finSumFinEquiv (.inr x2))
          (by simp [M2F.dsum2, hle])
        rw [hgF x1, hgF x2] at h; simpa [M2F.dsum2] using h,
      fun x => by
        have h := f.map_delta (finSumFinEquiv (.inr x))
        rw [hgF x] at h; simpa [M2F.dsum2] using h⟩⟩
  | inr y0 =>
    -- Case 2: `f` maps `A` into `F2`; redirect any `x ∈ F1` with `f(inr x) = inl a` to `gA a`.
    have hA_in : ∀ a : Fin A.n, ∃ y : Fin F2.n,
        f.fn (finSumFinEquiv (.inl a)) = finSumFinEquiv (.inr y) := by
      intro a
      cases hfa : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inl a))) with
      | inr y => exact ⟨y, (Equiv.symm_apply_eq finSumFinEquiv).1 hfa⟩
      | inl b =>
        exfalso
        have hle := f.map_le1 (finSumFinEquiv (.inl A.root)) (finSumFinEquiv (.inl a))
          (by simp only [M2F.dsum2, Equiv.symm_apply_apply]; exact A.root_le1 a)
        simp only [M2F.dsum2, hr, hfa] at hle
    let gA : Fin A.n → Fin F2.n := fun a => Classical.choose (hA_in a)
    have hgA : ∀ a, f.fn (finSumFinEquiv (.inl a)) = finSumFinEquiv (.inr (gA a)) :=
      fun a => Classical.choose_spec (hA_in a)
    let hfn : Fin F1.n → Fin F2.n := fun x =>
      match finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr x))) with
      | .inr y => y
      | .inl a => gA a
    refine ⟨⟨hfn, ?_, ?_, ?_, ?_⟩⟩
    · intro x1 x2 heq
      dsimp only [hfn] at heq
      cases h1 : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr x1))) with
      | inr y1 =>
        cases h2 : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr x2))) with
        | inr y2 =>
          simp only [h1, h2] at heq; subst heq
          have e1 := (Equiv.symm_apply_eq finSumFinEquiv).1 h1
          have e2 := (Equiv.symm_apply_eq finSumFinEquiv).1 h2
          exact Sum.inr_injective (finSumFinEquiv.injective (f.inj (e1.trans e2.symm)))
        | inl a2 =>
          simp only [h1, h2] at heq; subst heq
          have e1 := (Equiv.symm_apply_eq finSumFinEquiv).1 h1
          have := finSumFinEquiv.injective (f.inj (e1.trans (hgA a2).symm))
          cases this
      | inl a1 =>
        cases h2 : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr x2))) with
        | inr y2 =>
          simp only [h1, h2] at heq; subst heq
          have e2 := (Equiv.symm_apply_eq finSumFinEquiv).1 h2
          have := finSumFinEquiv.injective (f.inj ((hgA a1).trans e2.symm))
          cases this
        | inl a2 =>
          simp only [h1, h2] at heq
          have ha : a1 = a2 :=
            Sum.inl_injective (finSumFinEquiv.injective (f.inj (by rw [hgA a1, hgA a2, heq])))
          subst ha
          have e1 := (Equiv.symm_apply_eq finSumFinEquiv).1 h1
          have e2 := (Equiv.symm_apply_eq finSumFinEquiv).1 h2
          exact Sum.inr_injective (finSumFinEquiv.injective (f.inj (e1.trans e2.symm)))
    · intro x1 x2 hle
      have h := f.map_le1 (finSumFinEquiv (.inr x1)) (finSumFinEquiv (.inr x2))
        (by simp only [M2F.dsum2, Equiv.symm_apply_apply]; exact hle)
      dsimp only [hfn]
      cases h1 : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr x1))) with
      | inr y1 =>
        cases h2 : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr x2))) with
        | inr y2 => simp only [M2F.dsum2, h1, h2] at h; exact h
        | inl a2 => simp only [M2F.dsum2, h1, h2] at h
      | inl a1 =>
        cases h2 : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr x2))) with
        | inr y2 => simp only [M2F.dsum2, h1, h2] at h
        | inl a2 =>
          have hA : A.le1 a1 a2 := by simp only [M2F.dsum2, h1, h2] at h; exact h
          have h' := f.map_le1 (finSumFinEquiv (.inl a1)) (finSumFinEquiv (.inl a2))
            (by simp only [M2F.dsum2, Equiv.symm_apply_apply]; exact hA)
          rw [hgA a1, hgA a2] at h'; simpa [M2F.dsum2] using h'
    · intro x1 x2 hle
      have h := f.map_le2 (finSumFinEquiv (.inr x1)) (finSumFinEquiv (.inr x2))
        (by simp only [M2F.dsum2, Equiv.symm_apply_apply]; exact hle)
      dsimp only [hfn]
      cases h1 : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr x1))) with
      | inr y1 =>
        cases h2 : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr x2))) with
        | inr y2 => simp only [M2F.dsum2, h1, h2] at h; exact h
        | inl a2 => simp only [M2F.dsum2, h1, h2] at h
      | inl a1 =>
        cases h2 : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr x2))) with
        | inr y2 => simp only [M2F.dsum2, h1, h2] at h
        | inl a2 =>
          have hA : A.le2 a1 a2 := by simp only [M2F.dsum2, h1, h2] at h; exact h
          have h' := f.map_le2 (finSumFinEquiv (.inl a1)) (finSumFinEquiv (.inl a2))
            (by simp only [M2F.dsum2, Equiv.symm_apply_apply]; exact hA)
          rw [hgA a1, hgA a2] at h'; simpa [M2F.dsum2] using h'
    · intro x
      have h := f.map_delta (finSumFinEquiv (.inr x))
      dsimp only [hfn]
      cases h1 : finSumFinEquiv.symm (f.fn (finSumFinEquiv (.inr x))) with
      | inr y => simp only [M2F.dsum2, Equiv.symm_apply_apply, h1] at h; exact h
      | inl a =>
        have hA : F1.delta x ≤ A.delta a := by
          simp only [M2F.dsum2, Equiv.symm_apply_apply, h1] at h; exact h
        have h' := f.map_delta (finSumFinEquiv (.inl a))
        rw [hgA a] at h'
        have hA2 : A.delta a ≤ F2.delta (gA a) := by
          simp only [M2F.dsum2, Equiv.symm_apply_apply] at h'; exact h'
        exact le_trans hA hA2

/-- First differing index of `TLT bs as`. -/
theorem TLT_first_diff {bs as : Term} (h : TLT bs as) :
    ∃ (k : ℕ) (hkb : k ≤ bs.length) (hka : k < as.length),
      (∀ j : ℕ, (hj : j < k) → bs[j]'(lt_of_lt_of_le hj hkb) = as[j]'(lt_trans hj hka)) ∧
      (k = bs.length ∨ ∃ hk : k < bs.length, PLT (bs[k]'hk) (as[k]'hka)) := by
  induction bs generalizing as with
  | nil =>
    cases as with
    | nil => exact False.elim (TLT_irrefl [] h)
    | cons a as' =>
      exact ⟨0, le_rfl, Nat.zero_lt_succ _, fun _ hj => by omega, Or.inl rfl⟩
  | cons b bs' ih =>
    cases as with
    | nil => simp [TLT, Term.lt] at h
    | cons a as' =>
      rw [TLT_cons_cons] at h
      rcases h with hlt | ⟨rfl, htail⟩
      · exact ⟨0, Nat.zero_le _, Nat.zero_lt_succ _, fun _ hj => by omega,
          Or.inr ⟨Nat.zero_lt_succ _, hlt⟩⟩
      · obtain ⟨k, hkb, hka, heq, hdiff⟩ := ih htail
        refine ⟨k + 1, Nat.succ_le_succ hkb, Nat.succ_lt_succ hka, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => rfl
          | succ j' => exact heq j' (Nat.lt_of_succ_lt_succ hj)
        · rcases hdiff with rfl | ⟨hk, hplt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨Nat.succ_lt_succ hk, hplt⟩

/-- Descending index monotonicity for `IsOT`: `i ≤ j → PLE as[j] as[i]`. -/
theorem isOT_getElem_antitone {as : Term} (h : IsOT as) {i j : ℕ}
    (hij : i ≤ j) (hj : j < as.length) : PLE (as[j]'hj) (as[i]'(by omega)) := by
  have hpw := isOT_pairwise h
  rw [List.pairwise_iff_getElem] at hpw
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact PLE_refl _
  · exact hpw i j (by omega) hj hlt

/-- **Carlson (2017) §3 descending-sequence observation**:
for descending `as, bs ∈ OT` and `p : Fin as.length → Fin bs.length` with `as[i] ≼ bs[p i]`
and `i ≠ j ∧ p i = p j → as[i] ≺ bs[p i]`, we have `as ≼ bs`. -/
theorem descending_list_le {as bs : Term} (has : IsOT as) (hbs : IsOT bs)
    (p : Fin as.length → Fin bs.length)
    (hle : ∀ i, PLE as[i] bs[p i])
    (hstrict : ∀ i j, i ≠ j → p i = p j → PLT as[i] bs[p i]) :
    TLE as bs := by
  classical
  by_contra hnot
  have hlt : TLT bs as := by
    rcases TLT_trichotomy as bs with h1 | h2 | h3
    · exact False.elim (hnot (Or.inl h1))
    · exact False.elim (hnot (Or.inr h2))
    · exact h3
  obtain ⟨k, hkb, hka, heq, hdiff⟩ := TLT_first_diff hlt
  -- Every `i ≤ k` maps to `p i < k`.
  have hp_lt : ∀ i : Fin as.length, i.val ≤ k → (p i).val < k := by
    intro i hi
    by_contra hge
    have hge' : k ≤ (p i).val := Nat.le_of_not_lt hge
    have hklt : k < bs.length := lt_of_le_of_lt hge' (p i).isLt
    rcases hdiff with rfl | ⟨_, hplt⟩
    · omega
    · have h1 : PLE (as[k]'hka) as[i] := isOT_getElem_antitone has hi hka
      have h2 : PLE as[i] bs[p i] := hle i
      have h3 : PLE bs[p i] (bs[k]'hklt) := isOT_getElem_antitone hbs hge' (p i).isLt
      have h4 : PLT (bs[k]'hklt) (as[k]'hka) := hplt
      exact PLT_irrefl _ (PLT_of_PLE_of_PLT (PLE_trans h1 (PLE_trans h2 h3)) h4)
  let S : Finset (Fin as.length) := Finset.univ.filter (fun i => i.val ≤ k)
  let T : Finset (Fin bs.length) := Finset.univ.filter (fun j => j.val < k)
  have hScard : S.card = k + 1 := by
    have hbij : S = (Finset.range (k + 1)).attach.image (fun ⟨m, hm⟩ =>
        ⟨m, lt_of_lt_of_le (Finset.mem_range.1 hm) (Nat.succ_le_of_lt hka)⟩) := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi; exact ⟨i.val, Nat.lt_succ_of_le hi, rfl⟩
      · rintro ⟨m, hm, hmi⟩; cases hmi; exact Nat.lt_succ_iff.1 hm
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  have hTcard : T.card = k := by
    have hbij : T = (Finset.range k).attach.image (fun ⟨m, hm⟩ =>
        ⟨m, lt_of_lt_of_le (Finset.mem_range.1 hm) hkb⟩) := by
      ext j
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hj; exact ⟨j.val, hj, rfl⟩
      · rintro ⟨m, hm, hmj⟩; cases hmj; exact hm
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  have hmaps : Set.MapsTo p S T := fun i hi => by
    simp only [S, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hp_lt i hi
  obtain ⟨i1, hi1, i2, hi2, hne, hpeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by omega) hmaps
  let D : Finset (Fin as.length) := S.filter (fun i => PLT as[i] bs[p i])
  have hDne : D.Nonempty := ⟨i1, Finset.mem_filter.2 ⟨hi1, hstrict i1 i2 hne hpeq⟩⟩
  -- Pick `i0 ∈ D` maximizing `bs[p i0]` under `PLE`.
  have hex_max : ∀ (U : Finset (Fin as.length)), U.Nonempty →
      ∃ i0 ∈ U, ∀ i ∈ U, PLE bs[p i] bs[p i0] := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
    | insert a s ha ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨a, Finset.mem_singleton_self a, fun i hi => by
          rw [Finset.mem_singleton.1 hi]; exact PLE_refl _⟩
      · obtain ⟨m, hm, hmax⟩ := ih hs
        rcases PLT_trichotomy bs[p a] bs[p m] with h1 | h2 | h3
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun i hi => ?_⟩
          rcases Finset.mem_insert.1 hi with rfl | his
          · exact Or.inl h1
          · exact hmax i his
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun i hi => ?_⟩
          rcases Finset.mem_insert.1 hi with rfl | his
          · exact Or.inr h2
          · exact hmax i his
        · refine ⟨a, Finset.mem_insert_self a s, fun i hi => ?_⟩
          rcases Finset.mem_insert.1 hi with rfl | his
          · exact PLE_refl _
          · exact PLE_trans (hmax i his) (Or.inl h3)
  obtain ⟨i0, hi0D, hi0max⟩ := hex_max D hDne
  have hi0S : i0 ∈ S := (Finset.mem_filter.1 hi0D).1
  have hi0plt : PLT as[i0] bs[p i0] := (Finset.mem_filter.1 hi0D).2
  let w : PTerm := bs[p i0]
  let Ea : Finset (Fin as.length) := S.filter (fun i => PLE w as[i])
  let Eb : Finset (Fin bs.length) := T.filter (fun j => PLE w bs[j])
  -- `Eb.card ≤ Ea.card` via `j ↦ ⟨j.val, _⟩` since `bs[j] = as[j]` for `j < k`.
  have hEb_le_Ea : Eb.card ≤ Ea.card := by
    let emb : Fin bs.length → Fin as.length := fun j =>
      if hj : j.val < k then ⟨j.val, lt_trans hj hka⟩ else ⟨0, lt_of_le_of_lt (Nat.zero_le k) hka⟩
    refine Finset.card_le_card_of_injOn emb ?_ ?_
    · intro j hj
      have hjT : j ∈ T := (Finset.mem_filter.1 hj).1
      have hjw : PLE w bs[j] := (Finset.mem_filter.1 hj).2
      have hjk : j.val < k := (Finset.mem_filter.1 hjT).2
      simp only [emb, dif_pos hjk, Finset.mem_coe, Ea, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨Nat.le_of_lt hjk, ?_⟩
      have hjeq := heq j.val hjk
      exact hjeq ▸ hjw
    · intro j1 hj1 j2 hj2 hemb
      have h1 : j1.val < k := (Finset.mem_filter.1 (Finset.mem_filter.1 hj1).1).2
      have h2 : j2.val < k := (Finset.mem_filter.1 (Finset.mem_filter.1 hj2).1).2
      simp only [emb, dif_pos h1, dif_pos h2] at hemb
      exact Fin.ext (by simpa using congrArg Fin.val hemb)
  -- `p` injects `Ea` into `Eb.erase (p i0)`.
  have hp_maps : Set.MapsTo p Ea (Eb.erase (p i0)) := by
    intro i hi
    have hiS : i ∈ S := (Finset.mem_filter.1 hi).1
    have hiw : PLE w as[i] := (Finset.mem_filter.1 hi).2
    have hnot_plt : ¬ PLT as[i] bs[p i] := fun hplt => by
      have hiD : i ∈ D := Finset.mem_filter.2 ⟨hiS, hplt⟩
      have hmax := hi0max i hiD
      exact PLT_irrefl _ (PLT_of_PLT_of_PLE (PLT_of_PLE_of_PLT hiw hplt) hmax)
    have hne_pi0 : p i ≠ p i0 := by
      intro hpeq'
      have hne_i : i ≠ i0 := by
        intro rfl; exact hnot_plt hi0plt
      exact hnot_plt (hstrict i i0 hne_i hpeq')
    simp only [Finset.mem_coe, Finset.mem_erase, Eb, T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hne_pi0, hp_lt i (Finset.mem_filter.1 hiS).2, PLE_trans hiw (hle i)⟩
  have hp_inj : Set.InjOn p Ea := by
    intro i1 hi1 i2 hi2 hpeq'
    by_contra hne'
    have hplt1 : PLT as[i1] bs[p i1] := hstrict i1 i2 hne' hpeq'
    have hi1S : i1 ∈ S := (Finset.mem_filter.1 hi1).1
    have hi1w : PLE w as[i1] := (Finset.mem_filter.1 hi1).2
    have hmax := hi0max i1 (Finset.mem_filter.2 ⟨hi1S, hplt1⟩)
    exact PLT_irrefl _ (PLT_of_PLT_of_PLE (PLT_of_PLE_of_PLT hi1w hplt1) hmax)
  have hEa_le : Ea.card ≤ (Eb.erase (p i0)).card :=
    Finset.card_le_card_of_injOn p hp_maps hp_inj
  have hpi0_Eb : p i0 ∈ Eb := by
    simp only [Eb, T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp_lt i0 (Finset.mem_filter.1 hi0S).2, PLE_refl _⟩
  have hcard_erase : (Eb.erase (p i0)).card + 1 = Eb.card :=
    Finset.card_erase_add_one hpi0_Eb
  omega

def M2FCov.comp {F G H : M2F} (f : M2FCov F G) (g : M2FCov G H) : M2FCov F H where
  fn := fun x => g.fn (f.fn x)
  inj := fun _ _ h => f.inj (g.inj h)
  map_le1 := fun _ _ h => g.map_le1 _ _ (f.map_le1 _ _ h)
  map_le2 := fun _ _ h => g.map_le2 _ _ (f.map_le2 _ _ h)
  map_delta := fun x => (f.map_delta x).trans (g.map_delta (f.fn x))

theorem TLT_append_right_cons {xs : Term} {y : PTerm} {ys : Term} :
    TLT xs (xs ++ y :: ys) := by
  induction xs with
  | nil => exact TLT_nil_cons y ys
  | cons x xs ih => simp only [List.cons_append, TLT_cons_cons]; exact Or.inr ⟨trivial, ih⟩

theorem TLT_append_congr_right (xs : Term) {ys zs : Term} (h : TLT ys zs) :
    TLT (xs ++ ys) (xs ++ zs) := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => simp only [List.cons_append, TLT_cons_cons]; exact Or.inr ⟨trivial, ih⟩

theorem dsumTreeIn_eq_of_val {L : List M2T} {k1 k2 : Fin L.length}
    {x1 : Fin L[k1].n} {x2 : Fin L[k2].n} (hk : k1 = k2) (hx : x1.val = x2.val) :
    (M2T.dsumTreeIn L k1).fn x1 = (M2T.dsumTreeIn L k2).fn x2 := by
  subst hk; congr 1; exact Fin.ext hx

theorem toM2T_congr {a b : PTerm} {ha : IsOTPBelow .omega a} {hb : IsOTPBelow .omega b}
    (h : a = b) : toM2T a ha = toM2T b hb := by
  subst h; rfl

/-- Covering between disjoint sums of `termTrees` implies `TLE as bs` given pointwise IH. -/
theorem dsum_termTrees_le {as bs : Term} (has : IsOTBelow .omega as) (hbs : IsOTBelow .omega bs)
    (hIH : ∀ (i : Fin as.length) (j : Fin bs.length),
      Covers ((termTrees as has)[i.val]'(by rw [termTrees_length]; exact i.isLt)).toM2F
             ((termTrees bs hbs)[j.val]'(by rw [termTrees_length]; exact j.isLt)).toM2F →
      PLE as[i] bs[j])
    (hcov : Covers (M2F.dsum ((termTrees as has).map M2T.toM2F))
                   (M2F.dsum ((termTrees bs hbs).map M2T.toM2F))) :
    TLE as bs := by
  classical
  rcases hcov with ⟨f⟩
  let La := termTrees as has
  let Lb := termTrees bs hbs
  have hLa : La.length = as.length := termTrees_length as has
  have hLb : Lb.length = bs.length := termTrees_length bs hbs
  have hmap : ∀ i : Fin as.length, ∃ (j : Fin bs.length)
      (g : M2FCov (La[i.val]'(by omega)).toM2F (Lb[j.val]'(by omega)).toM2F),
      ∀ a, f.fn ((M2T.dsumTreeIn La ⟨i.val, by omega⟩).fn a) =
           (M2T.dsumTreeIn Lb ⟨j.val, by omega⟩).fn (g.fn a) := by
    intro i
    let i' : Fin La.length := ⟨i.val, by omega⟩
    let comp : M2FCov La[i'].toM2F (M2F.dsum (Lb.map M2T.toM2F)) :=
      (M2T.dsumTreeIn La i').comp f
    let rImg := comp.fn La[i'].root
    let dec := M2T.dsumTreeDecomp Lb rImg
    let j' : Fin Lb.length := dec.1
    let j : Fin bs.length := ⟨j'.val, by omega⟩
    have hcomp_in : ∀ a : Fin La[i'].n, ∃ b : Fin Lb[j'].n,
        comp.fn a = (M2T.dsumTreeIn Lb j').fn b := fun a => by
      have hrec_r : (M2T.dsumTreeIn Lb j').fn dec.2 = rImg := M2T.dsumTreeIn_decomp Lb rImg
      have hrec_a := M2T.dsumTreeIn_decomp Lb (comp.fn a)
      rcases hdec_a : M2T.dsumTreeDecomp Lb (comp.fn a) with ⟨j2, b2⟩
      rw [hdec_a] at hrec_a
      have hle1 : (M2F.dsum (Lb.map M2T.toM2F)).le1 rImg (comp.fn a) :=
        comp.map_le1 La[i'].root a (La[i'].root_le1 a)
      rw [← hrec_r, ← hrec_a] at hle1
      have hjeq : j' = j2 := M2T.dsumTree_le1_in_idx hle1
      subst hjeq
      exact ⟨b2, hrec_a.symm⟩
    let gfn : Fin La[i'].n → Fin Lb[j'].n := fun a => Classical.choose (hcomp_in a)
    have hgfn : ∀ a, comp.fn a = (M2T.dsumTreeIn Lb j').fn (gfn a) :=
      fun a => Classical.choose_spec (hcomp_in a)
    let g : M2FCov La[i'].toM2F Lb[j'].toM2F :=
      { fn := gfn
        inj := fun a1 a2 heq => comp.inj (by rw [hgfn a1, hgfn a2, heq])
        map_le1 := fun a1 a2 hle => by
          have h := comp.map_le1 a1 a2 hle
          rw [hgfn a1, hgfn a2] at h
          exact (M2T.dsumTree_le1_in_same j' _ _).1 h
        map_le2 := fun a1 a2 hle => by
          have h := comp.map_le2 a1 a2 hle
          rw [hgfn a1, hgfn a2] at h
          exact (M2T.dsumTree_le2_in_same j' _ _).1 h
        map_delta := fun a => by
          have h := comp.map_delta a
          rw [hgfn a, M2T.dsumTree_delta_in] at h; exact h }
    exact ⟨j, g, fun a => hgfn a⟩
  let p : Fin as.length → Fin bs.length := fun i => Classical.choose (hmap i)
  have hp_spec : ∀ i, ∃ g : M2FCov (La[i.val]'(by omega)).toM2F (Lb[(p i).val]'(by omega)).toM2F,
      ∀ a, f.fn ((M2T.dsumTreeIn La ⟨i.val, by omega⟩).fn a) =
           (M2T.dsumTreeIn Lb ⟨(p i).val, by omega⟩).fn (g.fn a) :=
    fun i => Classical.choose_spec (hmap i)
  refine descending_list_le has.1 hbs.1 p ?_ ?_
  · intro i
    obtain ⟨g, _⟩ := hp_spec i
    exact hIH i (p i) ⟨g⟩
  · intro i1 i2 hne hpeq
    obtain ⟨g1, hg1⟩ := hp_spec i1
    obtain ⟨g2, hg2⟩ := hp_spec i2
    have hle1 : PLE as[i1] bs[p i1] := hIH i1 (p i1) ⟨g1⟩
    rcases hle1 with hlt | heq
    · exact hlt
    · exfalso
      have hpeq_val : (p i1).val = (p i2).val := congrArg Fin.val hpeq
      have hnb_eq : (Lb[(p i2).val]'(by omega)).n = (Lb[(p i1).val]'(by omega)).n := by
        simp [hpeq_val]
      let S1 : Finset (Fin (Lb[(p i1).val]'(by omega)).n) := Finset.univ.image g1.fn
      let S2 : Finset (Fin (Lb[(p i1).val]'(by omega)).n) :=
        Finset.univ.image (fun a => Fin.cast hnb_eq (g2.fn a))
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.1 hy1 with ⟨a1, _, rfl⟩
        rcases Finset.mem_image.1 hy2 with ⟨a2, _, ha2⟩
        have h1 := hg1 a1
        have h2 := hg2 a2
        have hEqIn : (M2T.dsumTreeIn Lb ⟨(p i1).val, by omega⟩).fn (g1.fn a1) =
            (M2T.dsumTreeIn Lb ⟨(p i2).val, by omega⟩).fn (g2.fn a2) :=
          dsumTreeIn_eq_of_val (Fin.ext hpeq_val) (by simpa using congrArg Fin.val ha2.symm)
        have hfEq : f.fn ((M2T.dsumTreeIn La ⟨i1.val, by omega⟩).fn a1) =
            f.fn ((M2T.dsumTreeIn La ⟨i2.val, by omega⟩).fn a2) :=
          h1.trans (hEqIn.trans h2.symm)
        have hInEq := f.inj hfEq
        have hle_eq : (M2F.dsum (La.map M2T.toM2F)).le1
            ((M2T.dsumTreeIn La ⟨i1.val, by omega⟩).fn a1)
            ((M2T.dsumTreeIn La ⟨i2.val, by omega⟩).fn a2) := by
          rw [← hInEq]
          exact (M2T.dsumTreeIn La ⟨i1.val, by omega⟩).map_le1 a1 a1 ((La[i1.val]'(by omega)).le1_refl a1)
        have hIdx : (⟨i1.val, by omega⟩ : Fin La.length) = ⟨i2.val, by omega⟩ :=
          M2T.dsumTree_le1_in_idx hle_eq
        exact hne (Fin.ext (by simpa using congrArg Fin.val hIdx))
      have hcard1 : S1.card = (La[i1.val]'(by omega)).n := by
        rw [Finset.card_image_of_injective _ g1.inj]; simp
      have hcard2 : S2.card = (La[i2.val]'(by omega)).n := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro x y hxy
          exact g2.inj (Fin.ext (by simpa using congrArg Fin.val hxy))
      have hsum_le : S1.card + S2.card ≤ (Lb[(p i1).val]'(by omega)).n := by
        calc S1.card + S2.card = (S1 ∪ S2).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (Finset.univ : Finset (Fin (Lb[(p i1).val]'(by omega)).n)).card := Finset.card_le_univ _
          _ = (Lb[(p i1).val]'(by omega)).n := by simp
      have hpos2 : 0 < (La[i2.val]'(by omega)).n := (La[i2.val]'(by omega)).n_pos
      have hTreeEq : (La[i1.val]'(by omega)).n = (Lb[(p i1).val]'(by omega)).n := by
        have h1 := termTrees_getElem as has i1.val i1.isLt
        have h2 := termTrees_getElem bs hbs (p i1).val (p i1).isLt
        dsimp only [La, Lb]
        rw [h1, h2]
        exact congrArg (fun T : M2T => T.n) (toM2T_congr heq)
      omega

/-- Order-split comparison helper: if `hi_a ≺ hi_b` where every element of `hi_b` has order `> w`
and every element of `lo_a` has order `≤ w`, then `hi_a ++ lo_a ≺ hi_b ++ lo_b`. -/
theorem TLT_append_of_TLT_hi {w : ℕ} {hi_a lo_a hi_b lo_b : Term}
    (hlo_a : ∀ x ∈ lo_a, pOrdLe w x = true)
    (hhi_b : ∀ y ∈ hi_b, pOrdGt w y = true)
    (hlt : TLT hi_a hi_b) :
    TLT (hi_a ++ lo_a) (hi_b ++ lo_b) := by
  induction hi_a generalizing hi_b with
  | nil =>
    cases hi_b with
    | nil => exact False.elim (TLT_irrefl [] hlt)
    | cons y ys =>
      cases lo_a with
      | nil => exact TLT_nil_cons y (ys ++ lo_b)
      | cons x xs =>
        simp only [List.nil_append, List.cons_append, TLT_cons_cons]
        left
        have hx := hlo_a x List.mem_cons_self
        have hy := hhi_b y List.mem_cons_self
        cases x with | D vx _ => cases y with | D vy _ =>
        cases vx with
        | omega => simp [pOrdLe] at hx
        | fin kx =>
          cases vy with
          | omega => simp [pOrdGt] at hy
          | fin ky =>
            simp [pOrdLe] at hx; simp [pOrdGt] at hy
            exact (PLT_iff _ _ _ _).2 (Or.inl ((OrdIdx.fin_lt_fin kx ky).2 (by omega)))
  | cons a as' ih =>
    cases hi_b with
    | nil => simp [TLT, Term.lt] at hlt
    | cons b bs' =>
      rw [TLT_cons_cons] at hlt
      simp only [List.cons_append, TLT_cons_cons]
      rcases hlt with h1 | ⟨rfl, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨rfl, ih (fun y hy => hhi_b y (List.mem_cons_of_mem _ hy)) h2⟩

/-- Symmetric corollary: if `hi_a ≺ hi_b ++ lo_b` where `hi_a, hi_b` have order `> w`
and `lo_b` has order `≤ w`, then `hi_a ≼ hi_b`. -/
theorem TLE_hi_of_TLT_append {w : ℕ} {hi_a hi_b lo_b : Term}
    (hhi_a : ∀ x ∈ hi_a, pOrdGt w x = true)
    (hlo_b : ∀ y ∈ lo_b, pOrdLe w y = true)
    (hlt : TLT hi_a (hi_b ++ lo_b)) :
    TLE hi_a hi_b := by
  by_contra hnot
  have hgt : TLT hi_b hi_a := by
    rcases TLT_trichotomy hi_a hi_b with h1 | h2 | h3
    · exact False.elim (hnot (Or.inl h1))
    · exact False.elim (hnot (Or.inr h2))
    · exact h3
  have hlt2 : TLT (hi_b ++ lo_b) (hi_a ++ []) := TLT_append_of_TLT_hi hlo_b hhi_a hgt
  rw [List.append_nil] at hlt2
  exact TLT_irrefl _ (TLT_trans hlt hlt2)

/-- **Carlson (2017) Theorem 3.9** (auxiliary form bounded by `T(a).n + T(b).n ≤ N`). -/
theorem natOrd_le_of_not_pOrdGt {a : PTerm} {u : ℕ} (h : a.SubscriptsLt .omega)
    (hf : pOrdGt u a ≠ true) : a.natOrd h ≤ u := by
  cases a with | D w z => cases w with
  | omega => exact False.elim (OrdIdx.not_omega_lt _ h.1)
  | fin t => simp [pOrdGt] at hf; simpa [PTerm.natOrd] using hf

theorem natOrd_le_of_pOrdLe {a : PTerm} {u : ℕ} (h : a.SubscriptsLt .omega)
    (hf : pOrdLe u a = true) : a.natOrd h ≤ u := by
  cases a with | D w z => cases w with
  | omega => exact False.elim (OrdIdx.not_omega_lt _ h.1)
  | fin t => simpa [PTerm.natOrd,pOrdLe] using hf

private theorem isPUSubterm_refl' (u : OrdIdx) (b : PTerm) : IsPUSubterm u b b := by
  cases b
  exact Or.inl rfl

theorem theorem_3_9_aux : ∀ N : ℕ, ∀ (a b : PTerm) (ha : IsOTPBelow .omega a) (hb : IsOTPBelow .omega b),
    (toM2T a ha).n + (toM2T b hb).n ≤ N →
    Covers (toM2T a ha).toM2F (toM2T b hb).toM2F →
    PLE a b := by
  intro N
  induction N with
  | zero =>
    intro a b ha hb hle
    have := (toM2T a ha).n_pos; omega
  | succ N ih =>
    intro a b ha hb hle hcov
    cases a with | D va as =>
    cases b with | D vb bs =>
    cases va with
    | omega => exact False.elim (OrdIdx.not_omega_lt .omega ha.2.1)
    | fin u =>
      cases vb with
      | omega => exact False.elim (OrdIdx.not_omega_lt .omega hb.2.1)
      | fin v =>
        have huv : u ≤ v := by
          have h1 := ord_le_of_covers hcov
          rw [toM2T_ord_fin, toM2T_ord_fin] at h1; exact h1
        rcases lt_or_eq_of_le huv with hlt | rfl
        · exact Or.inl ((PLT_iff _ _ _ _).2 (Or.inl ((OrdIdx.fin_lt_fin u v).2 hlt)))
        · -- Common order `u`: show `TLE as bs`, which gives `PLE (D u as) (D u bs)`.
          suffices htle : TLE as bs by
            rcases htle with h1 | rfl
            · exact Or.inl ((PLT_iff _ _ _ _).2 (Or.inr ⟨rfl, h1⟩))
            · exact PLE_refl _
          have has : IsOTBelow .omega as := ⟨ha.1.1, ha.2.2⟩
          have hbs : IsOTBelow .omega bs := ⟨hb.1.1, hb.2.2⟩
          -- Handle `as = []` immediately.
          cases as with
          | nil =>
            cases bs with
            | nil => exact Or.inr rfl
            | cons y ys => exact Or.inl (TLT_nil_cons y ys)
          | cons a0 as' =>
            let as := a0 :: as'
            -- Handle `bs = []`: impossible since `T(D_u [])` has 1 vertex while `T(D_u (a0 :: as'))` has > 1.
            cases bs with
            | nil =>
              exfalso
              have hcard : (toM2T (.D (.fin u) as) ha).n ≤ (toM2T (.D (.fin u) []) hb).n :=
                hcov.card_le
              have hb1 : (toM2T (.D (.fin u) []) hb).n = 1 := by
                rw [toM2T_eq_expu_hi_nil hb (by simp), M2T.expu_n]; simp [termTrees]
              have ha_gt1 : 1 < (toM2T (.D (.fin u) as) ha).n := by
                by_cases hhi : as.filter (pOrdGt u) = []
                · rw [toM2T_eq_expu_hi_nil ha hhi, M2T.expu_n]
                  have hpos : 0 < (toM2T a0 ⟨ha.1.1.1, ha.2.2.1⟩).n := (toM2T _ _).n_pos
                  simp [termTrees, List.attach_cons]; omega
                · by_cases hlo : as.filter (pOrdLe u) = []
                  · by_cases hhi1 : as.filter (pOrdGt (u + 1)) = []
                    · rw [toM2T_eq_coll_hi_nil ha (List.cons_ne_nil a0 as') hlo hhi1, M2T.coll_n]
                      have hpos : 0 < (toM2T a0 ⟨ha.1.1.1, ha.2.2.1⟩).n := (toM2T _ _).n_pos
                      simp [termTrees, List.attach_cons]; omega
                    · rw [toM2T_eq_coll_hi_cons ha hlo hhi1, M2T.coll_n]
                      simp only [List.map_cons, List.sum_cons]
                      exact Nat.lt_add_of_pos_right (Nat.add_pos_left (M2T.n_pos _) _)
                  · rw [toM2T_eq_expu_hi_cons ha hhi hlo, M2T.expu_n]
                    simp only [List.map_cons, List.sum_cons]
                    exact Nat.lt_add_of_pos_right (Nat.add_pos_left (M2T.n_pos _) _)
              omega
            | cons b0 bs' =>
              let bs := b0 :: bs'
              -- Split on `lo_a = []` and `lo_b = []` (the 4 cases of Carlson's Theorem 3.9).
              by_cases hlo_a : as.filter (pOrdLe u) = [] <;> by_cases hlo_b : bs.filter (pOrdLe u) = []
              · -- CASE 1: `lo_a = []` and `lo_b = []` (both are `coll_u`).
                let hi1_a := as.filter (pOrdGt (u + 1))
                let eq1_a := as.filter (pOrdEq (u + 1))
                let hi1_b := bs.filter (pOrdGt (u + 1))
                let eq1_b := bs.filter (pOrdEq (u + 1))
                have hsp_a : as = hi1_a ++ eq1_a := by
                  have h1 := filter_split_term (u + 1) as has
                  have heq_a : as.filter (pOrdLe (u + 1)) = eq1_a := by
                    apply List.filter_congr; intro x hx
                    have hnotle : pOrdLe u x ≠ true := fun h => by
                      have := List.mem_filter.2 ⟨hx, h⟩; rw [hlo_a] at this; simp at this
                    cases x with | D vx _ => cases vx with
                    | omega => simp [pOrdLe, pOrdEq]
                    | fin kx => simp [pOrdLe] at hnotle ⊢; simp [pOrdEq]; omega
                  rw [heq_a] at h1; exact h1
                have hsp_b : bs = hi1_b ++ eq1_b := by
                  have h1 := filter_split_term (u + 1) bs hbs
                  have heq_b : bs.filter (pOrdLe (u + 1)) = eq1_b := by
                    apply List.filter_congr; intro x hx
                    have hnotle : pOrdLe u x ≠ true := fun h => by
                      have := List.mem_filter.2 ⟨hx, h⟩; rw [hlo_b] at this; simp at this
                    cases x with | D vx _ => cases vx with
                    | omega => simp [pOrdLe, pOrdEq]
                    | fin kx => simp [pOrdLe] at hnotle ⊢; simp [pOrdEq]; omega
                  rw [heq_b] at h1; exact h1
                -- Helper for Subcases 1.1 & 1.2 (when `lemma_2_8` sends `T(a)` into a subtree `L2[j]_x` of order `u`):
                have handle_subT : ∀ (d : PTerm) (hd : IsOTPBelow .omega d),
                    (toM2T d hd).n < (toM2T (.D (.fin u) bs) hb).n →
                    (∀ c, c.ord = .fin u → IsPUSubterm (.fin u) c d → IsPUSubtermList (.fin u) c bs) →
                    ∀ (x : Fin (toM2T d hd).n), (toM2T d hd).delta x = u →
                    Covers (toM2T (.D (.fin u) as) ha).toM2F ((toM2T d hd).toM2F.subT x).toM2F →
                    TLE as bs := by
                  intro d hd hdlt hsub_d x hxu hcovx
                  obtain ⟨c, hc, hcd, hcord, hcovc, hcn⟩ := lemma_3_8 d hd u x hxu
                  have hple : PLE (.D (.fin u) as) c :=
                    ih (.D (.fin u) as) c ha hc (by dsimp only [as, bs] at *; omega) (hcovx.trans hcovc)
                  have hplt_cb : PLT c (.D (.fin u) bs) :=
                    lemma_3_4_strict hb.1 (hsub_d c hcord hcd) hcord
                  have hplt_ab : PLT (.D (.fin u) as) (.D (.fin u) bs) :=
                    PLT_of_PLE_of_PLT hple hplt_cb
                  rw [PLT_iff] at hplt_ab
                  rcases hplt_ab with hord | ⟨_, htl⟩
                  · exact False.elim (OrdIdx.lt_irrefl _ hord)
                  · exact Or.inl htl
                -- Subcase split on `hi1_a = []` and `hi1_b = []`
                by_cases hha1 : hi1_a = [] <;> by_cases hhb1 : hi1_b = []
                · -- Both `hi1_a = []`, `hi1_b = []`
                  have heqA := toM2T_eq_coll_hi_nil ha (List.cons_ne_nil a0 as') hlo_a hha1
                  have heqB := toM2T_eq_coll_hi_nil hb (List.cons_ne_nil b0 bs') hlo_b hhb1
                  rw [heqA, heqB] at hcov
                  rcases lemma_2_8 _ _ hcov with hds | ⟨j, x, hxu, hcovx⟩
                  · refine dsum_termTrees_le has hbs (fun i j hcovij => ?_) hds
                    have hi_lt : ((termTrees as has)[i.val]'(by rw [termTrees_length]; exact i.isLt)).n <
                        (toM2T (.D (.fin u) as) ha).n := by
                      rw [heqA]; exact M2T.mem_n_lt_coll (List.getElem_mem _)
                    have hj_lt : ((termTrees bs hbs)[j.val]'(by rw [termTrees_length]; exact j.isLt)).n <
                        (toM2T (.D (.fin u) bs) hb).n := by
                      rw [heqB]; exact M2T.mem_n_lt_coll (List.getElem_mem _)
                    rw [termTrees_getElem (a0 :: as') has i.val i.isLt] at hcovij hi_lt
                    rw [termTrees_getElem (b0 :: bs') hbs j.val j.isLt] at hcovij hj_lt
                    exact ih ((a0 :: as')[i.val]'i.isLt) ((b0 :: bs')[j.val]'j.isLt) _ _ (by dsimp only [as, bs] at *; omega) hcovij
                  · have hj : j.val < (b0 :: bs').length := by simpa [termTrees_length] using j.isLt
                    have hLj : (termTrees (b0 :: bs') hbs)[j] =
                        toM2T ((b0 :: bs')[j.val]'hj) ⟨isOTP_of_mem_isOT hb.1.1 (List.getElem_mem hj),
                          Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)⟩ :=
                      termTrees_getElem (b0 :: bs') hbs j.val hj
                    have hltj : (toM2T ((b0 :: bs')[j.val]'hj) ⟨isOTP_of_mem_isOT hb.1.1 (List.getElem_mem hj),
                        Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)⟩).n < (toM2T (.D (.fin u) (b0 :: bs')) hb).n := by
                      rw [← hLj, heqB]; exact M2T.mem_n_lt_coll (List.getElem_mem _)
                    rw [← heqA] at hcovx
                    rw [M2T.eq_subT hLj x] at hcovx
                    exact handle_subT _ _ hltj
                      (fun c _ hc => isPUSubtermList_of_mem (List.getElem_mem hj) hc)
                      (hLj ▸ x) ((M2T.eq_delta hLj x).trans hxu) hcovx
                · -- `hi1_a = []`, `hi1_b ≠ []`: `a0.ord = u + 1 < b0.ord`!
                  have ha0_eq : pOrdEq (u + 1) a0 = true := by
                    have hmem : a0 ∈ hi1_a ++ eq1_a := hsp_a ▸ List.mem_cons_self
                    rw [hha1, List.nil_append] at hmem
                    exact (List.mem_filter.1 hmem).2
                  have hb0_gt : pOrdGt (u + 1) b0 = true := by
                    cases hhb1_eq : hi1_b with
                    | nil => exact False.elim (hhb1 hhb1_eq)
                    | cons y ys =>
                      have : b0 = y := by
                        have h := hsp_b; rw [hhb1_eq, List.cons_append] at h
                        exact (List.cons.inj h).1
                      subst this
                      have hmem : b0 ∈ hi1_b := by rw [hhb1_eq]; exact List.mem_cons_self
                      exact (List.mem_filter.1 hmem).2
                  left
                  simp only [TLT_cons_cons]
                  left
                  cases a0 with | D va0 _ => cases b0 with | D vb0 _ =>
                  cases va0 with
                  | omega => simp [pOrdEq] at ha0_eq
                  | fin ka =>
                    cases vb0 with
                    | omega => simp [pOrdGt] at hb0_gt
                    | fin kb =>
                      simp [pOrdEq] at ha0_eq; simp [pOrdGt] at hb0_gt
                      exact (PLT_iff _ _ _ _).2 (Or.inl ((OrdIdx.fin_lt_fin ka kb).2 (by omega)))
                · -- `hi1_a ≠ []`, `hi1_b = []`: impossible by `lemma_2_8` + `ord_le` or `handle_subT`!
                  have heqA := toM2T_eq_coll_hi_cons ha hlo_a hha1
                  have heqB := toM2T_eq_coll_hi_nil hb (List.cons_ne_nil b0 bs') hlo_b hhb1
                  rw [heqA, heqB] at hcov
                  rcases lemma_2_8 _ _ hcov with hds | ⟨j, x, hxu, hcovx⟩
                  · -- `T(D_{u+1} hi1_a)` embeds into some `T(bs[j])` with `bs[j] = D_{u+1} cs`!
                    have hha1_ot : IsOTPBelow .omega (.D (.fin (u + 1)) hi1_a) := by
                      have ha1 : IsOTPBelow .omega (.D (.fin (u + 1)) as) :=
                        ⟨lemma_3_1 ha.1 (Or.inl ((OrdIdx.fin_lt_fin u (u + 1)).2 (Nat.lt_succ_self u))),
                         OrdIdx.fin_lt_omega (u + 1), ha.2.2⟩
                      exact isOTPBelow_prefix (hsp_a ▸ ha1)
                    rcases hds with ⟨fds⟩
                    let comp := (M2T.dsumTreeIn (toM2T (.D (.fin (u + 1)) hi1_a) hha1_ot ::
                      termTrees eq1_a ⟨isOT_filter _ ha.1.1, subscriptsLt_filter _ ha.2.2⟩) ⟨0, Nat.zero_lt_succ _⟩).comp fds
                    obtain ⟨j, gcovj, _⟩ := cov_tree_dsum comp
                    have hj : j.val < (b0 :: bs').length := by simpa [termTrees_length,List.length_map] using j.isLt
                    have hLj : (termTrees (b0 :: bs') hbs)[j.val]'(by rw [termTrees_length]; exact hj) =
                        toM2T ((b0 :: bs')[j.val]'hj) ⟨isOTP_of_mem_isOT hb.1.1 (List.getElem_mem hj),
                          Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)⟩ :=
                      termTrees_getElem (b0 :: bs') hbs j.val hj
                    have hltA : (toM2T (.D (.fin (u + 1)) hi1_a) hha1_ot).n < (toM2T (.D (.fin u) (a0 :: as')) ha).n := by
                      rw [heqA]; exact M2T.mem_n_lt_coll List.mem_cons_self
                    have hltB : (toM2T ((b0 :: bs')[j.val]'hj) ⟨isOTP_of_mem_isOT hb.1.1 (List.getElem_mem hj),
                        Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)⟩).n <
                        (toM2T (.D (.fin u) (b0 :: bs')) hb).n := by
                      rw [← hLj, heqB]; exact M2T.mem_n_lt_coll (List.getElem_mem _)
                    have hcovj' : Covers (toM2T (.D (.fin (u + 1)) hi1_a) hha1_ot).toM2F
                        (toM2T ((b0 :: bs')[j.val]'hj) ⟨isOTP_of_mem_isOT hb.1.1 (List.getElem_mem hj),
                          Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)⟩).toM2F := by
                      rw [← hLj]
                      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_map] at gcovj
                      exact ⟨gcovj⟩
                    have hple : PLE (.D (.fin (u + 1)) hi1_a) (bs[j.val]'hj) :=
                      ih _ _ _ _ (by dsimp only [bs] at *; omega) hcovj'
                    -- `bs[j]` has order `u + 1`, so `bs[j] = D_{u+1} cs` with `cs ∈ G_u bs`, so `hi1_a ≼ cs ≺ bs`!
                    have hbj_eq : pOrdEq (u + 1) (bs[j.val]'hj) = true := by
                      have hmem : bs[j.val]'hj ∈ hi1_b ++ eq1_b := hsp_b ▸ List.getElem_mem hj
                      rw [hhb1, List.nil_append] at hmem
                      exact (List.mem_filter.1 hmem).2
                    cases hbj : bs[j.val]'hj with | D vj cs =>
                    cases vj with
                    | omega => simp [hbj, pOrdEq] at hbj_eq
                    | fin kj =>
                      simp [hbj, pOrdEq] at hbj_eq; subst hbj_eq
                      rw [hbj] at hple
                      have hle_cs : TLE hi1_a cs := by
                        rcases hple with hlt | heq
                        · rw [PLT_iff] at hlt
                          rcases hlt with ho | ⟨_, htl⟩
                          · exact False.elim (OrdIdx.lt_irrefl _ ho)
                          · exact Or.inl htl
                        · injection heq with _ h'; exact Or.inr h'
                      have hcs_G : cs ∈ Term.G (.fin u) bs := by
                        have hmem_cs : PTerm.D (.fin (u + 1)) cs ∈ bs := hbj ▸ List.getElem_mem hj
                        have hsub : IsPUSubtermList (.fin u) (.D (.fin (u + 1)) cs) bs :=
                          isPUSubtermList_of_mem hmem_cs (by simp [IsPUSubterm])
                        exact (isPUSubterm_mem_G_aux (Term.wt bs)).2 bs le_rfl (.fin u) (.fin (u + 1)) cs hsub
                          (by intro h; have := (OrdIdx.fin_lt_fin (u + 1) u).1 h; omega)
                      have hcs_lt : TLT cs bs := hb.1.2 cs hcs_G
                      have hhi1_lt : TLT hi1_a bs := by
                        rcases hle_cs with h1 | rfl
                        · exact TLT_trans h1 hcs_lt
                        · exact hcs_lt
                      -- Since `hi1_a ≠ []` has head of order `> u + 1` while `b0` has order `u + 1`, `TLT bs hi1_a`!
                      have hnot_lt : TLT bs hi1_a := by
                        cases hhi1_eq : hi1_a with
                        | nil => exact False.elim (hha1 hhi1_eq)
                        | cons y ys =>
                          have hy_gt : pOrdGt (u + 1) y = true :=
                            (List.mem_filter.1 (hhi1_eq ▸ List.mem_cons_self)).2
                          have hb0_eq : pOrdEq (u + 1) b0 = true := by
                            have hmem : b0 ∈ hi1_b ++ eq1_b := hsp_b ▸ List.mem_cons_self
                            rw [hhb1, List.nil_append] at hmem
                            exact (List.mem_filter.1 hmem).2
                          simp only [bs, TLT_cons_cons]
                          left
                          cases b0 with | D vb0 _ => cases y with | D vy _ =>
                          cases vb0 with
                          | omega => simp [pOrdEq] at hb0_eq
                          | fin kb =>
                            cases vy with
                            | omega => simp [pOrdGt] at hy_gt
                            | fin ky =>
                              simp [pOrdEq] at hb0_eq; simp [pOrdGt] at hy_gt
                              exact (PLT_iff _ _ _ _).2 (Or.inl ((OrdIdx.fin_lt_fin kb ky).2 (by omega)))
                      exact False.elim (TLT_irrefl _ (TLT_trans hhi1_lt hnot_lt))
                  · have hj : j.val < (b0 :: bs').length := by simpa [termTrees_length] using j.isLt
                    have hLj : (termTrees (b0 :: bs') hbs)[j] =
                        toM2T ((b0 :: bs')[j.val]'hj) ⟨isOTP_of_mem_isOT hb.1.1 (List.getElem_mem hj),
                          Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)⟩ :=
                      termTrees_getElem (b0 :: bs') hbs j.val hj
                    have hltj : (toM2T ((b0 :: bs')[j.val]'hj) ⟨isOTP_of_mem_isOT hb.1.1 (List.getElem_mem hj),
                        Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)⟩).n < (toM2T (.D (.fin u) (b0 :: bs')) hb).n := by
                      rw [← hLj, heqB]; exact M2T.mem_n_lt_coll (List.getElem_mem _)
                    rw [← heqA] at hcovx
                    rw [M2T.eq_subT hLj x] at hcovx
                    exact handle_subT _ _ hltj
                      (fun c _ hc => isPUSubtermList_of_mem (List.getElem_mem hj) hc)
                      (hLj ▸ x) ((M2T.eq_delta hLj x).trans hxu) hcovx
                · -- Both `hi1_a ≠ []`, `hi1_b ≠ []`!
                  have heqA := toM2T_eq_coll_hi_cons ha hlo_a hha1
                  have heqB := toM2T_eq_coll_hi_cons hb hlo_b hhb1
                  have hha1_ot : IsOTPBelow .omega (.D (.fin (u + 1)) hi1_a) := by
                    have ha1 : IsOTPBelow .omega (.D (.fin (u + 1)) as) :=
                      ⟨lemma_3_1 ha.1 (Or.inl ((OrdIdx.fin_lt_fin u (u + 1)).2 (Nat.lt_succ_self u))),
                       OrdIdx.fin_lt_omega (u + 1), ha.2.2⟩
                    exact isOTPBelow_prefix (hsp_a ▸ ha1)
                  have hhb1_ot : IsOTPBelow .omega (.D (.fin (u + 1)) hi1_b) := by
                    have hb1 : IsOTPBelow .omega (.D (.fin (u + 1)) bs) :=
                      ⟨lemma_3_1 hb.1 (Or.inl ((OrdIdx.fin_lt_fin u (u + 1)).2 (Nat.lt_succ_self u))),
                       OrdIdx.fin_lt_omega (u + 1), hb.2.2⟩
                    exact isOTPBelow_prefix (hsp_b ▸ hb1)
                  have heq1_a_ot : IsOTBelow .omega eq1_a := ⟨isOT_filter _ ha.1.1, subscriptsLt_filter _ ha.2.2⟩
                  have heq1_b_ot : IsOTBelow .omega eq1_b := ⟨isOT_filter _ hb.1.1, subscriptsLt_filter _ hb.2.2⟩
                  rw [heqA, heqB] at hcov
                  rcases lemma_2_8 _ _ hcov with hds | ⟨j, x, hxu, hcovx⟩
                  · -- Subcase 1.3: `⊕(A :: termTrees eq1_a) ≼_c ⊕(B :: termTrees eq1_b)`.
                    -- First check if `hi1_a ≺ hi1_b`: if so, `as ≺ bs` immediately!
                    by_cases hhi_lt : TLT hi1_a hi1_b
                    · left; change TLT as bs; rw [hsp_a, hsp_b]
                      exact TLT_append_of_TLT_hi (w := u + 1)
                        (fun x hx => by
                          have h := (List.mem_filter.1 hx).2
                          cases x with | D vx _ => cases vx with
                          | omega => simp [pOrdEq] at h
                          | fin k => simp [pOrdEq] at h; simp [pOrdLe]; omega)
                        (fun y hy => (List.mem_filter.1 hy).2) hhi_lt
                    · -- Otherwise `hi1_b ≼ hi1_a`; show `hi1_a ≼ hi1_b` (so `hi1_a = hi1_b`), then cancel head!
                      have hhi_le : TLE hi1_a hi1_b := by
                        rcases hds with ⟨fds⟩
                        let La := toM2T (.D (.fin (u + 1)) hi1_a) hha1_ot :: termTrees eq1_a heq1_a_ot
                        let Lb := toM2T (.D (.fin (u + 1)) hi1_b) hhb1_ot :: termTrees eq1_b heq1_b_ot
                        let comp := (M2T.dsumTreeIn La ⟨0, Nat.zero_lt_succ _⟩).comp fds
                        obtain ⟨j, gcovj, _⟩ := cov_tree_dsum comp
                        have hltA : (toM2T (.D (.fin (u + 1)) hi1_a) hha1_ot).n < (toM2T (.D (.fin u) (a0 :: as')) ha).n := by
                          rw [heqA]; exact M2T.mem_n_lt_coll List.mem_cons_self
                        rcases j with ⟨k, hk⟩
                        cases k with
                        | zero =>
                          have hltB : (toM2T (.D (.fin (u + 1)) hi1_b) hhb1_ot).n < (toM2T (.D (.fin u) (b0 :: bs')) hb).n := by
                            rw [heqB]; exact M2T.mem_n_lt_coll List.mem_cons_self
                          have hple : PLE (.D (.fin (u + 1)) hi1_a) (.D (.fin (u + 1)) hi1_b) :=
                            ih _ _ _ _ (by omega) ⟨gcovj⟩
                          rcases hple with hlt | heq
                          · rw [PLT_iff] at hlt
                            rcases hlt with ho | ⟨_, htl⟩
                            · exact False.elim (OrdIdx.lt_irrefl _ ho)
                            · exact Or.inl htl
                          · injection heq with _ h'; exact Or.inr h'
                        | succ k =>
                          have hk' : k < eq1_b.length := by
                            simpa [Lb, termTrees_length] using Nat.lt_of_succ_lt_succ hk
                          have hLk : (termTrees eq1_b heq1_b_ot)[k]'(by rw [termTrees_length]; exact hk') =
                              toM2T (eq1_b[k]'hk') ⟨isOTP_of_mem_isOT heq1_b_ot.1 (List.getElem_mem hk'),
                                Term.subscriptsLt_mem heq1_b_ot.2 (List.getElem_mem hk')⟩ :=
                            termTrees_getElem eq1_b heq1_b_ot k hk'
                          have hltB : (toM2T (eq1_b[k]'hk') ⟨isOTP_of_mem_isOT heq1_b_ot.1 (List.getElem_mem hk'),
                              Term.subscriptsLt_mem heq1_b_ot.2 (List.getElem_mem hk')⟩).n <
                              (toM2T (.D (.fin u) bs) hb).n := by
                            rw [← hLk, heqB]; exact M2T.mem_n_lt_coll (List.mem_cons_of_mem _ (List.getElem_mem _))
                          have hcovk' : Covers (toM2T (.D (.fin (u + 1)) hi1_a) hha1_ot).toM2F
                              (toM2T (eq1_b[k]'hk') ⟨isOTP_of_mem_isOT heq1_b_ot.1 (List.getElem_mem hk'),
                                Term.subscriptsLt_mem heq1_b_ot.2 (List.getElem_mem hk')⟩).toM2F := by
                            rw [← hLk]
                            simp only [La, Fin.getElem_fin, List.getElem_cons_zero, List.getElem_map, List.getElem_cons_succ] at gcovj
                            exact ⟨gcovj⟩
                          have hple : PLE (.D (.fin (u + 1)) hi1_a) (eq1_b[k]'hk') :=
                            ih _ _ _ _ (by dsimp only [as, bs] at *; omega) hcovk'
                          have hbk_eq : pOrdEq (u + 1) (eq1_b[k]'hk') = true :=
                            (List.mem_filter.1 (List.getElem_mem hk')).2
                          cases hbk : eq1_b[k]'hk' with | D vk cs =>
                          cases vk with
                          | omega => simp [hbk, pOrdEq] at hbk_eq
                          | fin kk =>
                            simp [hbk, pOrdEq] at hbk_eq; subst hbk_eq
                            rw [hbk] at hple
                            have hle_cs : TLE hi1_a cs := by
                              rcases hple with hlt | heq
                              · rw [PLT_iff] at hlt
                                rcases hlt with ho | ⟨_, htl⟩
                                · exact False.elim (OrdIdx.lt_irrefl _ ho)
                                · exact Or.inl htl
                              · injection heq with _ h'; exact Or.inr h'
                            have hmem_bs : PTerm.D (.fin (u + 1)) cs ∈ bs :=
                              (List.mem_filter.1 (hbk ▸ List.getElem_mem hk')).1
                            have hcs_G : cs ∈ Term.G (.fin u) bs :=
                              (isPUSubterm_mem_G_aux (Term.wt bs)).2 bs le_rfl (.fin u) (.fin (u + 1)) cs
                                (isPUSubtermList_of_mem hmem_bs (by simp [IsPUSubterm]))
                                (by intro h; have := (OrdIdx.fin_lt_fin (u + 1) u).1 h; omega)
                            have hhi1_lt : TLT hi1_a (hi1_b ++ eq1_b) := by
                              rw [← hsp_b]
                              rcases hle_cs with h1 | rfl
                              · exact TLT_trans h1 (hb.1.2 cs hcs_G)
                              · exact hb.1.2 _ hcs_G
                            exact TLE_hi_of_TLT_append (w := u + 1)
                              (fun x hx => (List.mem_filter.1 hx).2)
                              (fun y hy => by
                                have h := (List.mem_filter.1 hy).2
                                cases y with | D vy _ => cases vy with
                                | omega => simp [pOrdEq] at h
                                | fin ky => simp [pOrdEq] at h; simp [pOrdLe]; omega)
                              hhi1_lt
                      have hhi_eq : hi1_a = hi1_b := by
                        rcases hhi_le with hlt | heq
                        · exact False.elim (hhi_lt hlt)
                        · exact heq
                      -- Cancel equal head `T(D_{u+1} hi1_a) = T(D_{u+1} hi1_b)`!
                      have hHeadEq : toM2T (.D (.fin (u + 1)) hi1_a) hha1_ot =
                          toM2T (.D (.fin (u + 1)) hi1_b) hhb1_ot := by
                        congr 1; congr 1
                      have hds_tail : Covers (M2F.dsum ((termTrees eq1_a heq1_a_ot).map M2T.toM2F))
                          (M2F.dsum ((termTrees eq1_b heq1_b_ot).map M2T.toM2F)) := by
                        have hds1 : Covers (M2F.dsum2 (toM2T (.D (.fin (u + 1)) hi1_a) hha1_ot).toM2F
                              (M2F.dsum ((termTrees eq1_a heq1_a_ot).map M2T.toM2F)))
                            (M2F.dsum2 (toM2T (.D (.fin (u + 1)) hi1_b) hhb1_ot).toM2F
                              (M2F.dsum ((termTrees eq1_b heq1_b_ot).map M2T.toM2F))) := hds
                        rw [hHeadEq] at hds1
                        exact dsum_cancel_head hds1
                      have htail_le : TLE eq1_a eq1_b := by
                        refine dsum_termTrees_le heq1_a_ot heq1_b_ot (fun i j hcovij => ?_) hds_tail
                        have hi_lt : ((termTrees eq1_a heq1_a_ot)[i.val]'(by rw [termTrees_length]; exact i.isLt)).n <
                            (toM2T (.D (.fin u) as) ha).n := by
                          rw [heqA]; exact M2T.mem_n_lt_coll (List.mem_cons_of_mem _ (List.getElem_mem _))
                        have hj_lt : ((termTrees eq1_b heq1_b_ot)[j.val]'(by rw [termTrees_length]; exact j.isLt)).n <
                            (toM2T (.D (.fin u) bs) hb).n := by
                          rw [heqB]; exact M2T.mem_n_lt_coll (List.mem_cons_of_mem _ (List.getElem_mem _))
                        rw [termTrees_getElem eq1_a heq1_a_ot i.val i.isLt] at hcovij hi_lt
                        rw [termTrees_getElem eq1_b heq1_b_ot j.val j.isLt] at hcovij hj_lt
                        exact ih (eq1_a[i.val]'i.isLt) (eq1_b[j.val]'j.isLt) _ _ (by dsimp only [as, bs] at *; omega) hcovij
                      change TLE as bs; rw [hsp_a, hsp_b, hhi_eq]
                      rcases htail_le with h1 | h2
                      · exact Or.inl (TLT_append_congr_right hi1_b h1)
                      · rw [h2]; exact Or.inr rfl
                  · -- `lemma_2_8` outcome 2: `T(a)` into a subtree of `B` or `T(eq1_b[k])`
                    rw [← heqA] at hcovx
                    rcases j with ⟨k, hk⟩
                    cases k with
                    | zero =>
                      have hltB : (toM2T (.D (.fin (u + 1)) hi1_b) hhb1_ot).n < (toM2T (.D (.fin u) bs) hb).n := by
                        rw [heqB]; exact M2T.mem_n_lt_coll List.mem_cons_self
                      exact handle_subT (.D (.fin (u + 1)) hi1_b) hhb1_ot hltB
                        (fun c hcord hc => by
                          rcases hc with rfl | ⟨_, hsub⟩
                          · simp [PTerm.ord] at hcord
                          · exact isPUSubtermList_of_filter hsub)
                        x hxu hcovx
                    | succ k =>
                      have hk' : k < eq1_b.length := by
                        simpa [termTrees_length] using Nat.lt_of_succ_lt_succ hk
                      have hmem_bs : eq1_b[k]'hk' ∈ bs := (List.mem_filter.1 (List.getElem_mem hk')).1
                      have hLk : (termTrees eq1_b heq1_b_ot)[k]'(by rw [termTrees_length]; exact hk') =
                          toM2T (eq1_b[k]'hk') ⟨isOTP_of_mem_isOT heq1_b_ot.1 (List.getElem_mem hk'),
                            Term.subscriptsLt_mem heq1_b_ot.2 (List.getElem_mem hk')⟩ :=
                        termTrees_getElem eq1_b heq1_b_ot k hk'
                      have hltB : (toM2T (eq1_b[k]'hk') ⟨isOTP_of_mem_isOT heq1_b_ot.1 (List.getElem_mem hk'), Term.subscriptsLt_mem heq1_b_ot.2 (List.getElem_mem hk')⟩).n < (toM2T (.D (.fin u) bs) hb).n := by
                        rw [← hLk, heqB]; exact M2T.mem_n_lt_coll (List.mem_cons_of_mem _ (List.getElem_mem _))
                      change Covers (toM2T (.D (.fin u) as) ha).toM2F
                        (((termTrees eq1_b heq1_b_ot)[k]'(by rw [termTrees_length]; exact hk')).subT x).toM2F at hcovx
                      rw [M2T.eq_subT hLk x] at hcovx
                      exact handle_subT _ _ hltB
                        (fun c _ hc => isPUSubtermList_of_mem hmem_bs hc)
                        (hLk ▸ x) ((M2T.eq_delta hLk x).trans hxu) hcovx
              · -- CASE 3: `lo_a = []`, `lo_b ≠ []` (`T(a) = coll_u`, `T(b) = exp_u`).
                -- By `M2T.coll_cov_expu`, `T(a)` embeds into a child of `T(b)`!
                have hA_coll : ∃ (La : List M2T) (hLa : ∀ T ∈ La, T.ord = u + 1),
                    La ≠ [] ∧ toM2T (.D (.fin u) as) ha = M2T.coll u La hLa := by
                  by_cases hhi1 : as.filter (pOrdGt (u + 1)) = []
                  · refine ⟨termTrees as has, _, ?_, toM2T_eq_coll_hi_nil ha (List.cons_ne_nil a0 as') hlo_a hhi1⟩
                    intro h; have := congrArg List.length h; rw [termTrees_length] at this; simp [as] at this
                  · exact ⟨_, _, List.cons_ne_nil _ _, toM2T_eq_coll_hi_cons ha hlo_a hhi1⟩
                rcases hA_coll with ⟨La, hLa, hLa_ne, heqA⟩
                by_cases hhi_b : bs.filter (pOrdGt u) = []
                · have heqB := toM2T_eq_expu_hi_nil hb hhi_b
                  rw [heqA, heqB] at hcov
                  obtain ⟨j, hcovj⟩ := M2T.coll_cov_expu hLa _ hLa_ne hcov
                  have hj : j.val < (b0 :: bs').length := by simpa [termTrees_length,List.length_map] using j.isLt
                  have hLj : (termTrees (b0 :: bs') hbs)[j.val]'j.isLt =
                      toM2T ((b0 :: bs')[j.val]'hj) ⟨isOTP_of_mem_isOT hb.1.1 (List.getElem_mem hj),
                        Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)⟩ :=
                    termTrees_getElem (b0 :: bs') hbs j.val hj
                  have hltB : (toM2T ((b0 :: bs')[j.val]'hj) ⟨isOTP_of_mem_isOT hbs.1 (List.getElem_mem hj), Term.subscriptsLt_mem hbs.2 (List.getElem_mem hj)⟩).n < (toM2T (.D (.fin u) (b0 :: bs')) hb).n := by
                    rw [← hLj, heqB]; exact M2T.mem_n_lt_expu (List.getElem_mem _)
                  rw [← heqA] at hcovj
                  change Covers (toM2T (.D (.fin u) as) ha).toM2F
                    ((termTrees (b0 :: bs') hbs)[j.val]'j.isLt).toM2F at hcovj
                  rw [hLj] at hcovj
                  have hple : PLE (.D (.fin u) as) (bs[j.val]'hj) :=
                    ih _ _ _ _ (by dsimp only [as, bs] at *; omega) hcovj
                  have hord_le : (bs[j.val]'hj).natOrd (Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)) ≤ u := by
                    have hnot : pOrdGt u (bs[j.val]'hj) ≠ true := fun h => by
                      have hm : bs[j.val]'hj ∈ bs.filter (pOrdGt u) := List.mem_filter.2
                        ⟨show bs[j.val]'hj ∈ bs from List.getElem_mem hj, h⟩
                      have hempty : bs[j.val]'hj ∈ ([] : Term) := hhi_b ▸ hm
                      exact List.not_mem_nil hempty
                    exact natOrd_le_of_not_pOrdGt _ hnot
                  have hord_ge : u ≤ (bs[j.val]'hj).natOrd (Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)) := by
                    have h1 := PTerm.natOrd_le_of_PLE (ha := ha.2) (hb := Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)) hple
                    simpa [PTerm.natOrd] using h1
                  have hord_eq : (bs[j.val]'hj).ord = .fin u := by
                    rw [PTerm.ord_eq_fin_natOrd _ (Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj))]
                    congr 1; dsimp only [as, bs] at *; omega
                  have hplt_cb : PLT (bs[j.val]'hj) (.D (.fin u) bs) :=
                    lemma_3_4_strict hb.1 (isPUSubtermList_of_mem (List.getElem_mem hj) (isPUSubterm_refl' _ _)) hord_eq
                  have hplt_ab := PLT_of_PLE_of_PLT hple hplt_cb
                  rw [PLT_iff] at hplt_ab
                  rcases hplt_ab with ho | ⟨_, htl⟩
                  · exact False.elim (OrdIdx.lt_irrefl _ ho)
                  · exact Or.inl htl
                · have heqB := toM2T_eq_expu_hi_cons hb hhi_b hlo_b
                  let hi_b := bs.filter (pOrdGt u)
                  let lo_b := bs.filter (pOrdLe u)
                  have hhb_ot : IsOTPBelow .omega (.D (.fin u) hi_b) :=
                    isOTPBelow_prefix (filter_split_term u (b0 :: bs') hbs ▸ hb)
                  have hlo_b_ot : IsOTBelow .omega lo_b := ⟨isOT_filter _ hb.1.1, subscriptsLt_filter _ hb.2.2⟩
                  rw [heqA, heqB] at hcov
                  obtain ⟨j, hcovj⟩ := M2T.coll_cov_expu hLa _ hLa_ne hcov
                  rw [← heqA] at hcovj
                  rcases j with ⟨k, hk⟩
                  cases k with
                  | zero =>
                    have hltB : (toM2T (.D (.fin u) hi_b) hhb_ot).n < (toM2T (.D (.fin u) bs) hb).n := by
                      rw [heqB]; exact M2T.mem_n_lt_expu List.mem_cons_self
                    have hple : PLE (.D (.fin u) as) (.D (.fin u) hi_b) :=
                      ih _ _ _ _ (by dsimp only [as, bs] at *; omega) hcovj
                    have htle_hi : TLE as hi_b := by
                      rcases hple with hlt | heq
                      · rw [PLT_iff] at hlt
                        rcases hlt with ho | ⟨_, htl⟩
                        · exact False.elim (OrdIdx.lt_irrefl _ ho)
                        · exact Or.inl htl
                      · injection heq with _ h'; exact Or.inr h'
                    have hpre : TLE hi_b bs := by
                      rw [filter_split_term u bs hbs]
                      cases hlo_eq : List.filter (pOrdLe u) bs with
                      | nil => rw [List.append_nil]; exact Or.inr rfl
                      | cons y ys => exact Or.inl TLT_append_right_cons
                    exact TLE_trans htle_hi hpre
                  | succ k =>
                    have hk' : k < lo_b.length := by
                      simpa [termTrees_length] using Nat.lt_of_succ_lt_succ hk
                    have hmem_bs : lo_b[k]'hk' ∈ bs := (List.mem_filter.1 (List.getElem_mem hk')).1
                    have hLk : (termTrees lo_b hlo_b_ot)[k]'(by rw [termTrees_length]; exact hk') =
                        toM2T (lo_b[k]'hk') ⟨isOTP_of_mem_isOT hlo_b_ot.1 (List.getElem_mem hk'),
                          Term.subscriptsLt_mem hlo_b_ot.2 (List.getElem_mem hk')⟩ :=
                      termTrees_getElem lo_b hlo_b_ot k hk'
                    have hltB : (toM2T (lo_b[k]'hk') ⟨isOTP_of_mem_isOT hlo_b_ot.1 (List.getElem_mem hk'), Term.subscriptsLt_mem hlo_b_ot.2 (List.getElem_mem hk')⟩).n < (toM2T (.D (.fin u) bs) hb).n := by
                      rw [← hLk, heqB]; exact M2T.mem_n_lt_expu (List.mem_cons_of_mem _ (List.getElem_mem _))
                    change Covers (toM2T (.D (.fin u) as) ha).toM2F
                      ((termTrees lo_b hlo_b_ot)[k]'(by rw [termTrees_length]; exact hk')).toM2F at hcovj
                    rw [hLk] at hcovj
                    have hple : PLE (.D (.fin u) as) (lo_b[k]'hk') := ih _ _ _ _ (by dsimp only [as, bs] at *; omega) hcovj
                    have hord_le : (lo_b[k]'hk').natOrd (Term.subscriptsLt_mem hb.2.2 hmem_bs) ≤ u := by
                      exact natOrd_le_of_pOrdLe _ ((List.mem_filter.1 (List.getElem_mem hk')).2)
                    have hord_ge : u ≤ (lo_b[k]'hk').natOrd (Term.subscriptsLt_mem hb.2.2 hmem_bs) := by
                      have h1 := PTerm.natOrd_le_of_PLE (ha := ha.2) (hb := Term.subscriptsLt_mem hb.2.2 hmem_bs) hple
                      simpa [PTerm.natOrd] using h1
                    have hord_eq : (lo_b[k]'hk').ord = .fin u := by
                      rw [PTerm.ord_eq_fin_natOrd _ (Term.subscriptsLt_mem hb.2.2 hmem_bs)]
                      congr 1; omega
                    have hplt_cb := lemma_3_4_strict hb.1 (isPUSubtermList_of_mem hmem_bs (isPUSubterm_refl' _ _)) hord_eq
                    have hplt_ab := PLT_of_PLE_of_PLT hple hplt_cb
                    rw [PLT_iff] at hplt_ab
                    rcases hplt_ab with ho | ⟨_, htl⟩
                    · exact False.elim (OrdIdx.lt_irrefl _ ho)
                    · exact Or.inl htl
              · -- CASE 2: `lo_a ≠ []`, `lo_b = []` (`T(a) = exp_u`, `T(b) = coll_u`).
                by_cases hhi_a : as.filter (pOrdGt u) = []
                · -- `a0.ord ≤ u < b0.ord`, so `a0 ≺ b0`!
                  have ha0_le : pOrdLe u a0 = true := by
                    have h := filter_split_term u as has
                    rw [hhi_a, List.nil_append] at h
                    exact (List.mem_filter.1 (h ▸ (show a0 ∈ as from List.mem_cons_self))).2
                  have hb0_gt : pOrdGt u b0 = true := by
                    have h := filter_split_term u bs hbs
                    rw [hlo_b, List.append_nil] at h
                    exact (List.mem_filter.1 (h ▸ (show b0 ∈ bs from List.mem_cons_self))).2
                  left; simp only [TLT_cons_cons]; left
                  cases a0 with | D va0 _ => cases b0 with | D vb0 _ =>
                  cases va0 with
                  | omega => simp [pOrdLe] at ha0_le
                  | fin ka =>
                    cases vb0 with
                    | omega => simp [pOrdGt] at hb0_gt
                    | fin kb =>
                      simp [pOrdLe] at ha0_le; simp [pOrdGt] at hb0_gt
                      exact (PLT_iff _ _ _ _).2 (Or.inl ((OrdIdx.fin_lt_fin ka kb).2 (by omega)))
                · -- `hi_a ≠ []` and `lo_a ≠ []`: `T(D_u hi_a)` is a proper child of `T(a)`, so `T(D_u hi_a) ≼_c T(b)`!
                  let hi_a := as.filter (pOrdGt u)
                  let lo_a := as.filter (pOrdLe u)
                  have hha_ot : IsOTPBelow .omega (.D (.fin u) hi_a) :=
                    isOTPBelow_prefix (filter_split_term u (a0 :: as') has ▸ ha)
                  have heqA := toM2T_eq_expu_hi_cons ha hhi_a hlo_a
                  have hcov_child : Covers (toM2T (.D (.fin u) hi_a) hha_ot).toM2F (toM2T (.D (.fin u) as) ha).toM2F := by
                    rw [heqA]
                    exact ⟨M2T.expuChildCov u (toM2T (.D (.fin u) hi_a) hha_ot ::
                      termTrees lo_a ⟨isOT_filter _ ha.1.1, subscriptsLt_filter _ ha.2.2⟩) _ ⟨0, Nat.zero_lt_succ _⟩⟩
                  have hltA : (toM2T (.D (.fin u) hi_a) hha_ot).n < (toM2T (.D (.fin u) as) ha).n := by
                    rw [heqA]; exact M2T.mem_n_lt_expu List.mem_cons_self
                  have hple : PLE (.D (.fin u) hi_a) (.D (.fin u) bs) :=
                    ih _ _ _ _ (by dsimp only [as, bs] at *; omega) (hcov_child.trans hcov)
                  have hne_hi : hi_a ≠ bs := by
                    intro heq_hi
                    have hcard_le : (toM2T (.D (.fin u) as) ha).n ≤ (toM2T (.D (.fin u) bs) hb).n :=
                      hcov.card_le
                    have hcard_eq : (toM2T (.D (.fin u) hi_a) hha_ot).n = (toM2T (.D (.fin u) bs) hb).n :=
                      congrArg (fun T : M2T => T.n) (toM2T_congr (congrArg (PTerm.D (.fin u)) heq_hi))
                    omega
                  have hlt_hi : TLT hi_a bs := by
                    rcases hple with hlt | heq
                    · rw [PLT_iff] at hlt
                      rcases hlt with ho | ⟨_, htl⟩
                      · exact False.elim (OrdIdx.lt_irrefl _ ho)
                      · exact htl
                    · injection heq with _ h'; exact False.elim (hne_hi h')
                  left
                  change TLT as bs
                  rw [filter_split_term u as has]
                  have hbs_gt : ∀ y ∈ bs, pOrdGt u y = true := fun y hy => by
                    have h := filter_split_term u bs hbs
                    rw [hlo_b, List.append_nil] at h
                    exact (List.mem_filter.1 (h ▸ hy)).2
                  simpa [List.append_nil] using TLT_append_of_TLT_hi (w := u) (lo_b := [])
                    (fun x hx => (List.mem_filter.1 hx).2) hbs_gt hlt_hi
              · -- CASE 4: `lo_a ≠ []`, `lo_b ≠ []` (both are `exp_u`).
                let hi_a := as.filter (pOrdGt u)
                let lo_a := as.filter (pOrdLe u)
                let hi_b := bs.filter (pOrdGt u)
                let lo_b := bs.filter (pOrdLe u)
                by_cases hha : hi_a = [] <;> by_cases hhb : hi_b = []
                · -- Both `hi_a = []`, `hi_b = []`
                  have heqA := toM2T_eq_expu_hi_nil ha hha
                  have heqB := toM2T_eq_expu_hi_nil hb hhb
                  rw [heqA, heqB] at hcov
                  have hds := M2T.expu_cov_dsum _ _ hcov
                  refine dsum_termTrees_le has hbs (fun i j hcovij => ?_) hds
                  have hi_lt : ((termTrees (a0 :: as') has)[i.val]'(by rw [termTrees_length]; exact i.isLt)).n <
                      (toM2T (.D (.fin u) (a0 :: as')) ha).n := by
                    rw [heqA]; exact M2T.mem_n_lt_expu (List.getElem_mem _)
                  have hj_lt : ((termTrees (b0 :: bs') hbs)[j.val]'(by rw [termTrees_length]; exact j.isLt)).n <
                      (toM2T (.D (.fin u) (b0 :: bs')) hb).n := by
                    rw [heqB]; exact M2T.mem_n_lt_expu (List.getElem_mem _)
                  rw [termTrees_getElem (a0 :: as') has i.val i.isLt] at hcovij hi_lt
                  rw [termTrees_getElem (b0 :: bs') hbs j.val j.isLt] at hcovij hj_lt
                  exact ih ((a0 :: as')[i.val]'i.isLt) ((b0 :: bs')[j.val]'j.isLt) _ _ (by omega) hcovij
                · -- `hi_a = []`, `hi_b ≠ []`: `a0.ord ≤ u < b0.ord`!
                  have ha0_le : pOrdLe u a0 = true := by
                    have h := filter_split_term u as has
                    rw [show List.filter (pOrdGt u) as = [] from hha, List.nil_append] at h
                    exact (List.mem_filter.1 (h ▸ (show a0 ∈ as from List.mem_cons_self))).2
                  have hb0_gt : pOrdGt u b0 = true := by
                    cases hhb_eq : hi_b with
                    | nil => exact False.elim (hhb hhb_eq)
                    | cons y ys =>
                      have : b0 = y := by
                        have h := filter_split_term u bs hbs
                        rw [show List.filter (pOrdGt u) bs = y :: ys from hhb_eq, List.cons_append] at h
                        exact (List.cons.inj h).1
                      subst this
                      exact (List.mem_filter.1 (hhb_eq ▸ List.mem_cons_self)).2
                  left; simp only [TLT_cons_cons]; left
                  cases a0 with | D va0 _ => cases b0 with | D vb0 _ =>
                  cases va0 with
                  | omega => simp [pOrdLe] at ha0_le
                  | fin ka =>
                    cases vb0 with
                    | omega => simp [pOrdGt] at hb0_gt
                    | fin kb =>
                      simp [pOrdLe] at ha0_le; simp [pOrdGt] at hb0_gt
                      exact (PLT_iff _ _ _ _).2 (Or.inl ((OrdIdx.fin_lt_fin ka kb).2 (by omega)))
                · -- `hi_a ≠ []`, `hi_b = []`: `T(D_u hi_a)` embeds into some `T(bs[j])` with `ord(bs[j]) ≤ u`, contradiction!
                  have heqA := toM2T_eq_expu_hi_cons ha hha hlo_a
                  have heqB := toM2T_eq_expu_hi_nil hb hhb
                  have hha_ot : IsOTPBelow .omega (.D (.fin u) hi_a) :=
                    isOTPBelow_prefix (filter_split_term u (a0 :: as') has ▸ ha)
                  rw [heqA, heqB] at hcov
                  have hds := M2T.expu_cov_dsum _ _ hcov
                  rcases hds with ⟨fds⟩
                  let comp := (M2T.dsumTreeIn (toM2T (.D (.fin u) hi_a) hha_ot ::
                    termTrees lo_a ⟨isOT_filter _ ha.1.1, subscriptsLt_filter _ ha.2.2⟩) ⟨0, Nat.zero_lt_succ _⟩).comp fds
                  obtain ⟨j, gcovj, _⟩ := cov_tree_dsum comp
                  have hj : j.val < (b0 :: bs').length := by simpa [termTrees_length,List.length_map] using j.isLt
                  have hLj : (termTrees (b0 :: bs') hbs)[j.val]'(by rw [termTrees_length]; exact hj) =
                      toM2T ((b0 :: bs')[j.val]'hj) ⟨isOTP_of_mem_isOT hb.1.1 (List.getElem_mem hj),
                        Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)⟩ :=
                    termTrees_getElem (b0 :: bs') hbs j.val hj
                  have hltA : (toM2T (.D (.fin u) hi_a) hha_ot).n < (toM2T (.D (.fin u) (a0 :: as')) ha).n := by
                    rw [heqA]; exact M2T.mem_n_lt_expu List.mem_cons_self
                  have hltB : (toM2T ((b0 :: bs')[j.val]'hj) ⟨isOTP_of_mem_isOT hbs.1 (List.getElem_mem hj), Term.subscriptsLt_mem hbs.2 (List.getElem_mem hj)⟩).n < (toM2T (.D (.fin u) (b0 :: bs')) hb).n := by
                    rw [← hLj, heqB]; exact M2T.mem_n_lt_expu (List.getElem_mem _)
                  have hple : PLE (.D (.fin u) hi_a) ((b0 :: bs')[j.val]'hj) :=
                    ih _ _ _ _ (by omega) (by
                      refine ⟨?_⟩
                      rw [← hLj]
                      change M2FCov (toM2T (.D (.fin u) hi_a) hha_ot).toM2F
                        (((termTrees (b0 :: bs') hbs).map M2T.toM2F)[j.val]'j.isLt) at gcovj
                      rw [List.getElem_map] at gcovj
                      exact gcovj)
                  have hord_le : (bs[j.val]'hj).natOrd (Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)) ≤ u := by
                    have hnot : pOrdGt u (bs[j.val]'hj) ≠ true := fun h => by
                      have hm : bs[j.val]'hj ∈ bs.filter (pOrdGt u) := List.mem_filter.2
                        ⟨show bs[j.val]'hj ∈ bs from List.getElem_mem hj, h⟩
                      have hempty : bs[j.val]'hj ∈ ([] : Term) := hhb ▸ hm
                      exact List.not_mem_nil hempty
                    exact natOrd_le_of_not_pOrdGt _ hnot
                  have hord_ge : u ≤ (bs[j.val]'hj).natOrd (Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)) := by
                    have h1 := PTerm.natOrd_le_of_PLE (ha := hha_ot.2) (hb := Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj)) hple
                    simpa [PTerm.natOrd] using h1
                  have hord_eq : (bs[j.val]'hj).ord = .fin u := by
                    rw [PTerm.ord_eq_fin_natOrd _ (Term.subscriptsLt_mem hb.2.2 (List.getElem_mem hj))]
                    congr 1; dsimp only [as, bs] at *; omega
                  have hplt_cb := lemma_3_4_strict hb.1 (isPUSubtermList_of_mem (List.getElem_mem hj) (isPUSubterm_refl' _ _)) hord_eq
                  have hplt_ab := PLT_of_PLE_of_PLT hple hplt_cb
                  rw [PLT_iff] at hplt_ab
                  rcases hplt_ab with ho | ⟨_, hhi_lt_bs⟩
                  · exact False.elim (OrdIdx.lt_irrefl _ ho)
                  · -- `hi_a ≺ bs`, impossible since `hi_a ≠ []` has head `> u` while `b0 ≤ u`!
                    cases hhi_eq : hi_a with
                    | nil => exact False.elim (hha hhi_eq)
                    | cons y ys =>
                      have hy_gt : pOrdGt u y = true := (List.mem_filter.1 (hhi_eq ▸ List.mem_cons_self)).2
                      have hb0_le : pOrdLe u b0 = true := by
                        have h := filter_split_term u bs hbs
                        rw [show bs.filter (pOrdGt u) = [] from hhb, List.nil_append] at h
                        have hm : b0 ∈ bs := List.mem_cons_self
                        exact (List.mem_filter.1 (h ▸ hm)).2
                      have hnot_lt : TLT bs (y :: ys) := by
                        simp only [bs, TLT_cons_cons]; left
                        cases b0 with | D vb0 _ => cases y with | D vy _ =>
                        cases vb0 with
                        | omega => simp [pOrdLe] at hb0_le
                        | fin kb =>
                          cases vy with
                          | omega => simp [pOrdGt] at hy_gt
                          | fin ky =>
                            simp [pOrdLe] at hb0_le; simp [pOrdGt] at hy_gt
                            exact (PLT_iff _ _ _ _).2 (Or.inl ((OrdIdx.fin_lt_fin kb ky).2 (by omega)))
                      have hs : TLT (y :: ys) bs := by
                        change TLT hi_a bs at hhi_lt_bs
                        rw [← hhi_eq]
                        exact hhi_lt_bs
                      exact False.elim (TLT_irrefl _ (TLT_trans hs hnot_lt))
                · -- Both `hi_a ≠ []`, `hi_b ≠ []`!
                  have heqA := toM2T_eq_expu_hi_cons ha hha hlo_a
                  have heqB := toM2T_eq_expu_hi_cons hb hhb hlo_b
                  have hha_ot : IsOTPBelow .omega (.D (.fin u) hi_a) :=
                    isOTPBelow_prefix (filter_split_term u (a0 :: as') has ▸ ha)
                  have hhb_ot : IsOTPBelow .omega (.D (.fin u) hi_b) :=
                    isOTPBelow_prefix (filter_split_term u (b0 :: bs') hbs ▸ hb)
                  have hlo_a_ot : IsOTBelow .omega lo_a := ⟨isOT_filter _ ha.1.1, subscriptsLt_filter _ ha.2.2⟩
                  have hlo_b_ot : IsOTBelow .omega lo_b := ⟨isOT_filter _ hb.1.1, subscriptsLt_filter _ hb.2.2⟩
                  rw [heqA, heqB] at hcov
                  have hds := M2T.expu_cov_dsum _ _ hcov
                  by_cases hhi_lt : TLT hi_a hi_b
                  · left; change TLT as bs; rw [filter_split_term u as has, filter_split_term u bs hbs]
                    exact TLT_append_of_TLT_hi (w := u)
                      (fun x hx => (List.mem_filter.1 hx).2)
                      (fun y hy => (List.mem_filter.1 hy).2) hhi_lt
                  · have hhi_le : TLE hi_a hi_b := by
                      rcases hds with ⟨fds⟩
                      let La := toM2T (.D (.fin u) hi_a) hha_ot :: termTrees lo_a hlo_a_ot
                      let Lb := toM2T (.D (.fin u) hi_b) hhb_ot :: termTrees lo_b hlo_b_ot
                      let comp := (M2T.dsumTreeIn La ⟨0, Nat.zero_lt_succ _⟩).comp fds
                      obtain ⟨j, gcovj, _⟩ := cov_tree_dsum comp
                      have hltA : (toM2T (.D (.fin u) hi_a) hha_ot).n < (toM2T (.D (.fin u) (a0 :: as')) ha).n := by
                        rw [heqA]; exact M2T.mem_n_lt_expu List.mem_cons_self
                      rcases j with ⟨k, hk⟩
                      cases k with
                      | zero =>
                        have hltB : (toM2T (.D (.fin u) hi_b) hhb_ot).n < (toM2T (.D (.fin u) (b0 :: bs')) hb).n := by
                          rw [heqB]; exact M2T.mem_n_lt_expu List.mem_cons_self
                        have hple : PLE (.D (.fin u) hi_a) (.D (.fin u) hi_b) :=
                          ih _ _ _ _ (by omega) ⟨gcovj⟩
                        rcases hple with hlt | heq
                        · rw [PLT_iff] at hlt
                          rcases hlt with ho | ⟨_, htl⟩
                          · exact False.elim (OrdIdx.lt_irrefl _ ho)
                          · exact Or.inl htl
                        · injection heq with _ h'; exact Or.inr h'
                      | succ k =>
                        have hk' : k < lo_b.length := by
                          simpa [Lb, termTrees_length] using Nat.lt_of_succ_lt_succ hk
                        have hmem_bs : lo_b[k]'hk' ∈ bs := (List.mem_filter.1 (List.getElem_mem hk')).1
                        have hLk : (termTrees lo_b hlo_b_ot)[k]'(by rw [termTrees_length]; exact hk') =
                            toM2T (lo_b[k]'hk') ⟨isOTP_of_mem_isOT hlo_b_ot.1 (List.getElem_mem hk'),
                              Term.subscriptsLt_mem hlo_b_ot.2 (List.getElem_mem hk')⟩ :=
                          termTrees_getElem lo_b hlo_b_ot k hk'
                        have hltB : (toM2T (lo_b[k]'hk') ⟨isOTP_of_mem_isOT hlo_b_ot.1 (List.getElem_mem hk'), Term.subscriptsLt_mem hlo_b_ot.2 (List.getElem_mem hk')⟩).n < (toM2T (.D (.fin u) bs) hb).n := by
                          rw [← hLk, heqB]; exact M2T.mem_n_lt_expu (List.mem_cons_of_mem _ (List.getElem_mem _))
                        have hple : PLE (.D (.fin u) hi_a) (lo_b[k]'hk') :=
                          ih _ _ _ _ (by dsimp only [as, bs] at *; omega) (by
                            refine ⟨?_⟩
                            rw [← hLk]
                            change M2FCov (toM2T (.D (.fin u) hi_a) hha_ot).toM2F
                              ((Lb.map M2T.toM2F)[k+1]'hk) at gcovj
                            rw [List.getElem_map] at gcovj
                            exact gcovj)
                        have hord_le : (lo_b[k]'hk').natOrd (Term.subscriptsLt_mem hb.2.2 hmem_bs) ≤ u := by
                          exact natOrd_le_of_pOrdLe _ ((List.mem_filter.1 (List.getElem_mem hk')).2)
                        have hord_ge : u ≤ (lo_b[k]'hk').natOrd (Term.subscriptsLt_mem hb.2.2 hmem_bs) := by
                          have h1 := PTerm.natOrd_le_of_PLE (ha := hha_ot.2) (hb := Term.subscriptsLt_mem hb.2.2 hmem_bs) hple
                          simpa [PTerm.natOrd] using h1
                        have hord_eq : (lo_b[k]'hk').ord = .fin u := by
                          rw [PTerm.ord_eq_fin_natOrd _ (Term.subscriptsLt_mem hb.2.2 hmem_bs)]
                          congr 1; omega
                        have hplt_cb := lemma_3_4_strict hb.1 (isPUSubtermList_of_mem hmem_bs (isPUSubterm_refl' _ _)) hord_eq
                        have hplt_ab := PLT_of_PLE_of_PLT hple hplt_cb
                        rw [PLT_iff] at hplt_ab
                        rcases hplt_ab with ho | ⟨_, hhi_lt_bs⟩
                        · exact False.elim (OrdIdx.lt_irrefl _ ho)
                        · exact TLE_hi_of_TLT_append (w := u)
                            (fun x hx => (List.mem_filter.1 hx).2)
                            (fun y hy => (List.mem_filter.1 hy).2)
                            (by
                              change TLT hi_a (bs.filter (pOrdGt u) ++ bs.filter (pOrdLe u))
                              exact filter_split_term u bs hbs ▸ hhi_lt_bs)
                    have hhi_eq : hi_a = hi_b := by
                      rcases hhi_le with hlt | heq
                      · exact False.elim (hhi_lt hlt)
                      · exact heq
                    have hHeadEq : toM2T (.D (.fin u) hi_a) hha_ot = toM2T (.D (.fin u) hi_b) hhb_ot := by
                      congr 1; congr 1
                    have hds_tail : Covers (M2F.dsum ((termTrees lo_a hlo_a_ot).map M2T.toM2F))
                        (M2F.dsum ((termTrees lo_b hlo_b_ot).map M2T.toM2F)) := by
                      have hds1 : Covers (M2F.dsum2 (toM2T (.D (.fin u) hi_a) hha_ot).toM2F
                            (M2F.dsum ((termTrees lo_a hlo_a_ot).map M2T.toM2F)))
                          (M2F.dsum2 (toM2T (.D (.fin u) hi_b) hhb_ot).toM2F
                            (M2F.dsum ((termTrees lo_b hlo_b_ot).map M2T.toM2F))) := hds
                      rw [hHeadEq] at hds1
                      exact dsum_cancel_head hds1
                    have htail_le : TLE lo_a lo_b := by
                      refine dsum_termTrees_le hlo_a_ot hlo_b_ot (fun i j hcovij => ?_) hds_tail
                      have hi_lt : ((termTrees lo_a hlo_a_ot)[i.val]'(by rw [termTrees_length]; exact i.isLt)).n <
                          (toM2T (.D (.fin u) as) ha).n := by
                        rw [heqA]; exact M2T.mem_n_lt_expu (List.mem_cons_of_mem _ (List.getElem_mem _))
                      have hj_lt : ((termTrees lo_b hlo_b_ot)[j.val]'(by rw [termTrees_length]; exact j.isLt)).n <
                          (toM2T (.D (.fin u) bs) hb).n := by
                        rw [heqB]; exact M2T.mem_n_lt_expu (List.mem_cons_of_mem _ (List.getElem_mem _))
                      rw [termTrees_getElem lo_a hlo_a_ot i.val i.isLt] at hcovij hi_lt
                      rw [termTrees_getElem lo_b hlo_b_ot j.val j.isLt] at hcovij hj_lt
                      exact ih (lo_a[i.val]'i.isLt) (lo_b[j.val]'j.isLt) _ _ (by dsimp only [as, bs] at *; omega) hcovij
                    change TLE as bs; rw [filter_split_term u as has, filter_split_term u bs hbs]
                    change TLE (hi_a ++ lo_a) (hi_b ++ lo_b); rw [hhi_eq]
                    rcases htail_le with h1 | h2
                    · exact Or.inl (TLT_append_congr_right hi_b h1)
                    · rw [h2]; exact Or.inr rfl

/-- **Carlson (2017) Theorem 3.9**: for principal `a, b ∈ OT(ω)`, `T(a) ≼_c T(b) → a ≼ b`. -/
theorem theorem_3_9 {a b : PTerm} (ha : IsOTPBelow .omega a) (hb : IsOTPBelow .omega b)
    (hcov : Covers (toM2T a ha).toM2F (toM2T b hb).toM2F) : PLE a b :=
  theorem_3_9_aux ((toM2T a ha).n + (toM2T b hb).n) a b ha hb le_rfl hcov

/-- Helper: every tree in `termTrees as has` has order 0 when `Term.ord as = .fin 0`. -/
theorem termTrees_ord_zero {as : Term} (has : IsOTBelow .omega as) (h0 : Term.ord as = .fin 0) :
    ∀ T ∈ termTrees as has, T.ord = 0 := by
  intro T hT
  rw [termTrees, List.mem_map] at hT
  rcases hT with ⟨⟨x, hx⟩, _, rfl⟩
  rw [toM2T_ord]
  cases as with
  | nil => simp at hx
  | cons a0 as' =>
    have ha0 : a0.ord = .fin 0 := h0
    have hle : PLE x a0 := by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact PLE_refl _
      · exact has.1.2.2 x hx'
    have hord_le := ord_le_of_PLE hle
    rw [ha0, PTerm.ord_eq_fin_natOrd x (Term.subscriptsLt_mem has.2 hx)] at hord_le
    rcases hord_le with hlt | heq
    · exact False.elim (Nat.not_lt_zero _ ((OrdIdx.fin_lt_fin _ 0).1 hlt))
    · injection heq

/-- **Carlson (2017) Corollary 3.12**: for `a, b ∈ OT(ω)` of order 0,
`ρ(T(a_1), …, T(a_m)) ≼_c ρ(T(b_1), …, T(b_n)) → a ≼ b`. -/
theorem corollary_3_12 {as bs : Term}
    (has : IsOTBelow .omega as) (hbs : IsOTBelow .omega bs)
    (h0a : Term.ord as = .fin 0) (h0b : Term.ord bs = .fin 0)
    (hcov : Covers (M2T.rho (termTrees as has) (termTrees_ord_zero has h0a)).toM2F
                   (M2T.rho (termTrees bs hbs) (termTrees_ord_zero hbs h0b)).toM2F) :
    TLE as bs := by
  have hds := cov_dsum_of_rho (termTrees_ord_zero has h0a) (termTrees_ord_zero hbs h0b) hcov
  refine dsum_termTrees_le has hbs (fun i j hcovij => ?_) hds
  rw [termTrees_getElem as has i.val i.isLt, termTrees_getElem bs hbs j.val j.isLt] at hcovij
  exact theorem_3_9 _ _ hcovij

end ReducingOT

end LogicUnity.CrossRepo.DotBuchholzReferenceSource

#print axioms LogicUnity.CrossRepo.DotBuchholzReferenceSource.theorem_3_9
#print axioms LogicUnity.CrossRepo.DotBuchholzReferenceSource.corollary_3_12
