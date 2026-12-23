import LogicUnity.CrossRepo.PointerCoverCompare

/-!
# FINITE PROOF: arithmetic of the notations below ε₀ by induction on notations

The proof of L2 uses twenty-odd identities and inequalities for the notations below ε₀. In mathlib they are theorems about the ordinals denoted. Here they are proved for the
notations themselves (`ONote`): the order is the comparison `ONote.cmp`, the normal forms are the recursive predicate `Nf`, and the only induction is on notations.
Part 1 to Part 5 use no ordinal and no well-foundedness. Every statement there has the form "for all notations a, b, c: a decidable property"; the inductions are on one of
the notations, for all values of the others.

Part 6 compares with mathlib: `nf_iff`, `lt_iff`, `le_iff`. That part uses the ordinals of mathlib, because the order of `NONote` is defined through them.
-/

namespace LogicUnity.CrossRepo.RoadFiniteProof.Nota
open ONote (oadd addAux TopBelow NF NFBelow nfBelow_iff_topBelow)

set_option autoImplicit false

/-- comparison of numbers -/
abbrev CMPN (n m : ℕ) : Ordering := _root_.cmp n m

local notation "cmp" => ONote.cmp

theorem num_lt {n m : ℕ} : CMPN n m = .lt ↔ n < m := cmp_eq_lt_iff n m
theorem num_eq {n m : ℕ} : CMPN n m = .eq ↔ n = m := cmp_eq_eq_iff n m
theorem num_gt {n m : ℕ} : CMPN n m = .gt ↔ m < n := cmp_eq_gt_iff n m

/-! ### Part 1: the order -/

/-- a is below b: the comparison answers `lt`. -/
def Lt (a b : ONote) : Prop := cmp a b = .lt
/-- a is at most b: the comparison does not answer `gt`. -/
def Le (a b : ONote) : Prop := cmp a b ≠ .gt

instance (a b : ONote) : Decidable (Lt a b) := inferInstanceAs (Decidable (_ = _))
instance (a b : ONote) : Decidable (Le a b) := inferInstanceAs (Decidable (_ ≠ _))

variable {a b c d e f x y : ONote} {n m k : ℕ+}

theorem cmp_zero (a : ONote) : cmp a 0 = .eq ∧ a = 0 ∨ cmp a 0 = .gt ∧ a ≠ 0 := by
  cases a with
  | zero => exact .inl ⟨rfl, rfl⟩
  | oadd e n a => exact .inr ⟨rfl, by rintro ⟨⟩⟩

theorem zero_lt (e : ONote) (n : ℕ+) (a : ONote) : Lt 0 (oadd e n a) := rfl
theorem zero_le (a : ONote) : Le 0 a := by cases a <;> (intro h; cases h)
theorem not_lt_zero (a : ONote) : ¬ Lt a 0 := by cases a <;> (intro h; cases h)

theorem cmp_oadd (e : ONote) (n : ℕ+) (a f : ONote) (m : ℕ+) (b : ONote) :
    cmp (oadd e n a) (oadd f m b) = (cmp e f).then ((CMPN (n : ℕ) m).then (cmp a b)) := rfl

theorem cmp_refl (a : ONote) : cmp a a = .eq := by
  induction a with
  | zero => rfl
  | oadd e n a h k => rw [cmp_oadd, h, k, num_eq.mpr (Eq.refl (n : ℕ))]; rfl

theorem eq_of (h : cmp a b = .eq) : a = b := by
  induction a generalizing b with
  | zero => cases b with | zero => rfl | oadd => cases h
  | oadd e n a p q =>
    cases b with
    | zero => cases h
    | oadd f m b =>
      rw [cmp_oadd] at h
      cases u : cmp e f <;> rw [u] at h <;> try cases h
      cases v : CMPN (n : ℕ) m <;> rw [v] at h <;> try cases h
      rw [p u, q h, PNat.eq (num_eq.mp v)]

theorem cmp_swap (a b : ONote) : cmp b a = (cmp a b).swap := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | oadd e n a p q =>
    cases b with
    | zero => rfl
    | oadd f m b =>
      have t : CMPN (m : ℕ) n = (CMPN (n : ℕ) m).swap := (_root_.cmp_swap _ _).symm
      rw [cmp_oadd, cmp_oadd, p, q, t]
      cases cmp e f <;> cases CMPN (n : ℕ) m <;> rfl

theorem lt_oadd : Lt (oadd e n a) (oadd f m b) ↔ Lt e f ∨ e = f ∧ (n < m ∨ n = m ∧ Lt a b) := by
  unfold Lt
  rw [cmp_oadd]
  cases u : cmp e f with
  | lt => simp
  | gt => simp only [Ordering.then, reduceCtorEq, false_or, false_iff]; rintro ⟨rfl, -⟩; rw [cmp_refl] at u; cases u
  | eq =>
    have := eq_of u
    subst this
    simp only [Ordering.then, reduceCtorEq, true_and, false_or]
    rcases lt_trichotomy (n : ℕ) m with l | l | l
    · rw [num_lt.mpr l]; simp [PNat.coe_lt_coe _ _ |>.mp l]
    · have := PNat.eq l; subst this
      rw [num_eq.mpr (Eq.refl (n : ℕ))]; simp
    · rw [num_gt.mpr l]
      have l := (PNat.coe_lt_coe _ _).mp l
      simp [not_lt_of_gt l, ne_of_gt l]

theorem tri (a b : ONote) : Lt a b ∨ a = b ∨ Lt b a := by
  unfold Lt
  rw [cmp_swap a b]
  cases h : cmp a b
  · exact .inl rfl
  · exact .inr (.inl (eq_of h))
  · exact .inr (.inr rfl)

theorem lt_irrefl (a : ONote) : ¬ Lt a a := by unfold Lt; rw [cmp_refl]; rintro ⟨⟩

theorem le_iff_lt : Le a b ↔ Lt a b ∨ a = b := by
  unfold Le Lt
  constructor
  · intro h
    cases k : cmp a b
    · exact .inl rfl
    · exact .inr (eq_of k)
    · exact absurd k h
  · rintro (h | rfl)
    · rw [h]; rintro ⟨⟩
    · rw [cmp_refl]; rintro ⟨⟩

theorem lt_trans (h : Lt a b) (k : Lt b c) : Lt a c := by
  induction a generalizing b c with
  | zero => cases c with | zero => exact absurd k (not_lt_zero _) | oadd => rfl
  | oadd e n a p q =>
    cases b with | zero => exact absurd h (not_lt_zero _) | oadd f m b => ?_
    cases c with | zero => exact absurd k (not_lt_zero _) | oadd g l c => ?_
    rw [lt_oadd] at h k ⊢
    rcases h with h | ⟨rfl, h⟩ <;> rcases k with k | ⟨rfl, k⟩
    · exact .inl (p h k)
    · exact .inl h
    · exact .inl k
    · refine .inr ⟨rfl, ?_⟩
      rcases h with h | ⟨rfl, h⟩ <;> rcases k with k | ⟨rfl, k⟩
      exacts [.inl (h.trans k), .inl h, .inl k, .inr ⟨rfl, q h k⟩]

theorem le_refl (a : ONote) : Le a a := le_iff_lt.mpr (.inr rfl)
theorem Lt.le (h : Lt a b) : Le a b := le_iff_lt.mpr (.inl h)
theorem le_trans (h : Le a b) (k : Le b c) : Le a c := by
  rw [le_iff_lt] at h k ⊢
  rcases h with h | rfl
  · rcases k with k | rfl
    exacts [.inl (lt_trans h k), .inl h]
  · exact k
theorem lt_of_lt_of_le (h : Lt a b) (k : Le b c) : Lt a c := by
  rcases le_iff_lt.mp k with k | rfl
  exacts [lt_trans h k, h]
theorem lt_of_le_of_lt (h : Le a b) (k : Lt b c) : Lt a c := by
  rcases le_iff_lt.mp h with h | rfl
  exacts [lt_trans h k, k]
theorem not_le : ¬ Le a b ↔ Lt b a := by
  unfold Le Lt
  rw [cmp_swap a b]
  cases cmp a b <;> simp
theorem le_antisymm (h : Le a b) (k : Le b a) : a = b := by
  rcases le_iff_lt.mp h with h | h
  · exact absurd (lt_of_lt_of_le h k) (lt_irrefl a)
  · exact h
theorem le_total (a b : ONote) : Le a b ∨ Le b a := by
  rcases tri a b with h | rfl | h
  exacts [.inl h.le, .inl (le_refl a), .inr h.le]
theorem pos_iff : Lt 0 a ↔ a ≠ 0 := by
  cases a with
  | zero => exact ⟨fun h => absurd h (not_lt_zero _), fun h => absurd rfl h⟩
  | oadd e n a => exact ⟨fun _ => by rintro ⟨⟩, fun _ => rfl⟩
theorem le_oadd : Le (oadd e n a) (oadd f m b) ↔ Lt e f ∨ e = f ∧ (n < m ∨ n = m ∧ Le a b) := by
  rw [le_iff_lt, lt_oadd]
  constructor
  · rintro ((h | ⟨rfl, h | ⟨rfl, h⟩⟩) | h)
    exacts [.inl h, .inr ⟨rfl, .inl h⟩, .inr ⟨rfl, .inr ⟨rfl, h.le⟩⟩, by cases h; exact .inr ⟨rfl, .inr ⟨rfl, le_refl _⟩⟩]
  · rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨rfl, .inl h⟩)
    · rcases le_iff_lt.mp h with h | rfl
      exacts [.inl (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩), .inr rfl]

/-! ### Part 2: addition, for all notations -/

/-- One leading term added on the left. -/
theorem oadd_add (e : ONote) (n : ℕ+) (a b : ONote) : oadd e n a + b = addAux e n (a + b) := rfl
theorem zero_add (a : ONote) : 0 + a = a := rfl

theorem aux_zero (e : ONote) (n : ℕ+) : addAux e n .zero = oadd e n 0 := rfl
theorem aux_lt (h : Lt e f) : addAux e n (oadd f m b) = oadd f m b := by unfold Lt at h; simp only [addAux, h]
theorem aux_eq (e : ONote) (n m : ℕ+) (b : ONote) : addAux e n (oadd e m b) = oadd e (n + m) b := by simp only [addAux, cmp_refl]
theorem aux_gt (h : Lt f e) : addAux e n (oadd f m b) = oadd e n (oadd f m b) := by
  have : cmp e f = .gt := by rw [cmp_swap f e, h]; rfl
  simp only [addAux, this]

theorem lt_add_num (n m : ℕ+) : n < n + m := PNat.lt_add_right n m
theorem lt_add_num' (n m : ℕ+) : m < n + m := PNat.lt_add_left m n

theorem le_aux (e : ONote) (n : ℕ+) (x : ONote) : Le x (addAux e n x) := by
  cases x with
  | zero => exact zero_le _
  | oadd f m b =>
    rcases tri e f with h | rfl | h
    · rw [aux_lt h]; exact le_refl _
    · rw [aux_eq, le_oadd]; exact .inr ⟨rfl, .inl (lt_add_num' n m)⟩
    · rw [aux_gt h, le_oadd]; exact .inl h

theorem head_le_aux (e : ONote) (n : ℕ+) (x : ONote) : Le (oadd e n 0) (addAux e n x) := by
  cases x with
  | zero => exact le_refl _
  | oadd f m b =>
    rcases tri e f with h | rfl | h
    · rw [aux_lt h, le_oadd]; exact .inl h
    · rw [aux_eq, le_oadd]; exact .inr ⟨rfl, .inl (lt_add_num n m)⟩
    · rw [aux_gt h, le_oadd]; exact .inr ⟨rfl, .inr ⟨rfl, zero_le _⟩⟩

theorem aux_mono (h : Le x y) : Le (addAux e n x) (addAux e n y) := by
  cases x with
  | zero => exact head_le_aux e n y
  | oadd f m b =>
    cases y with
    | zero => rcases le_iff_lt.mp h with h | h; exacts [absurd h (not_lt_zero _), by cases h]
    | oadd g l c =>
      have h' := h
      rw [le_oadd] at h'
      rcases tri e f with k | rfl | k
      · have : Lt e g := by rcases h' with h' | ⟨rfl, -⟩; exacts [lt_trans k h', k]
        rw [aux_lt k, aux_lt this]; exact h
      · rcases h' with h' | ⟨rfl, h'⟩
        · rw [aux_eq, aux_lt h', le_oadd]; exact .inl h'
        · rw [aux_eq, aux_eq, le_oadd]
          rcases h' with h' | ⟨rfl, h'⟩
          exacts [.inr ⟨rfl, .inl (by gcongr)⟩, .inr ⟨rfl, .inr ⟨rfl, h'⟩⟩]
      · rw [aux_gt k]
        rcases tri e g with t | rfl | t
        · rw [aux_lt t, le_oadd]; exact .inl t
        · rw [aux_eq, le_oadd]; exact .inr ⟨rfl, .inl (lt_add_num n l)⟩
        · rw [aux_gt t, le_oadd]; exact .inr ⟨rfl, .inr ⟨rfl, h⟩⟩

theorem aux_num (h : n < m) (x : ONote) : Le (addAux e n x) (addAux e m x) := by
  cases x with
  | zero => rw [aux_zero, aux_zero, le_oadd]; exact .inr ⟨rfl, .inl h⟩
  | oadd f l b =>
    rcases tri e f with k | rfl | k
    · rw [aux_lt k, aux_lt k]; exact le_refl _
    · rw [aux_eq, aux_eq, le_oadd]; exact .inr ⟨rfl, .inl (by gcongr)⟩
    · rw [aux_gt k, aux_gt k, le_oadd]; exact .inr ⟨rfl, .inl h⟩

theorem aux_aux (e : ONote) (n m : ℕ+) (x : ONote) : addAux e n (addAux e m x) = addAux e (n + m) x := by
  cases x with
  | zero => rw [aux_zero, aux_eq, aux_zero]
  | oadd f l b =>
    rcases tri e f with k | rfl | k
    · rw [aux_lt k, aux_lt k, aux_lt k]
    · rw [aux_eq, aux_eq, aux_eq, add_assoc]
    · rw [aux_gt k, aux_gt k, aux_eq]

theorem aux_absorb (h : Lt e f) (n m : ℕ+) (x : ONote) : addAux e n (addAux f m x) = addAux f m x := by
  cases x with
  | zero => rw [aux_zero, aux_lt h]
  | oadd g l b =>
    rcases tri f g with k | rfl | k
    · rw [aux_lt k, aux_lt (lt_trans h k)]
    · rw [aux_eq, aux_lt h]
    · rw [aux_gt k, aux_lt h]

theorem aux_add (e : ONote) (n : ℕ+) (x c : ONote) : addAux e n x + c = addAux e n (x + c) := by
  cases x with
  | zero => rfl
  | oadd f m b =>
    rcases tri e f with k | rfl | k
    · rw [aux_lt k, oadd_add, aux_absorb k]
    · rw [aux_eq, oadd_add, oadd_add, aux_aux]
    · rw [aux_gt k, oadd_add]

/-- **Associativity**, for all notations. -/
theorem add_assoc' (a b c : ONote) : (a + b) + c = a + (b + c) := by
  induction a with
  | zero => rfl
  | oadd e n a _ h => rw [oadd_add, aux_add, h, oadd_add]

theorem le_add_right (a b : ONote) : Le a (a + b) := by
  induction a with
  | zero => exact zero_le _
  | oadd e n a _ h =>
    rw [oadd_add]
    generalize a + b = x at h ⊢
    cases x with
    | zero => rw [aux_zero, le_oadd]; exact .inr ⟨rfl, .inr ⟨rfl, h⟩⟩
    | oadd f m c =>
      rcases tri e f with k | rfl | k
      · rw [aux_lt k, le_oadd]; exact .inl k
      · rw [aux_eq, le_oadd]; exact .inr ⟨rfl, .inl (lt_add_num n m)⟩
      · rw [aux_gt k, le_oadd]; exact .inr ⟨rfl, .inr ⟨rfl, h⟩⟩

theorem le_add_left (a b : ONote) : Le b (a + b) := by
  induction a with
  | zero => exact le_refl _
  | oadd e n a _ h => rw [oadd_add]; exact le_trans h (le_aux _ _ _)

theorem add_le_add_left (h : Le a b) (c : ONote) : Le (c + a) (c + b) := by
  induction c with
  | zero => exact h
  | oadd e n c _ k => rw [oadd_add, oadd_add]; exact aux_mono k

theorem lt_add_of_pos (a : ONote) (h : Lt 0 b) : Lt a (a + b) := by
  induction a with
  | zero => exact h
  | oadd e n a _ k =>
    rw [oadd_add]
    generalize a + b = x at k ⊢
    cases x with
    | zero => exact absurd k (not_lt_zero _)
    | oadd f m c =>
      rcases tri e f with l | rfl | l
      · rw [aux_lt l, lt_oadd]; exact .inl l
      · rw [aux_eq, lt_oadd]; exact .inr ⟨rfl, .inl (lt_add_num n m)⟩
      · rw [aux_gt l, lt_oadd]; exact .inr ⟨rfl, .inr ⟨rfl, k⟩⟩

theorem add_pos_iff : Lt 0 (a + b) ↔ Lt 0 a ∨ Lt 0 b := by
  constructor
  · intro h
    cases a with
    | zero => exact .inr h
    | oadd => exact .inl rfl
  · rintro (h | h)
    exacts [lt_of_lt_of_le h (le_add_right a b), lt_of_lt_of_le h (le_add_left a b)]

/-! ### Part 3: normal forms -/

/-- The exponents decrease, hereditarily: a recursive predicate, decided by the comparison. -/
def Nf : ONote → Prop
  | .zero => True
  | .oadd e _ a => Nf e ∧ Nf a ∧ TopBelow e a

instance decNf : DecidablePred Nf
  | .zero => isTrue trivial
  | .oadd e _ a => haveI := decNf e; haveI := decNf a; inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem aux_top (h : TopBelow e a) (n : ℕ+) : addAux e n a = oadd e n a := by
  cases a with
  | zero => rfl
  | oadd f m b => exact aux_gt h

theorem add_zero (h : Nf a) : a + 0 = a := by
  induction a with
  | zero => rfl
  | oadd e n a _ k => rw [oadd_add, k h.2.1, aux_top h.2.2]

theorem nf_aux (h : Nf e) (n : ℕ+) (k : Nf x) : Nf (addAux e n x) := by
  cases x with
  | zero => exact ⟨h, trivial, trivial⟩
  | oadd f m b =>
    rcases tri e f with l | rfl | l
    · rw [aux_lt l]; exact k
    · rw [aux_eq]; exact ⟨h, k.2.1, k.2.2⟩
    · rw [aux_gt l]; exact ⟨h, k, l⟩

theorem nf_add (h : Nf a) (k : Nf b) : Nf (a + b) := by
  induction a with
  | zero => exact k
  | oadd e n a _ l => exact nf_aux h.1 n (l h.2.1)

/-- A sum whose left part lies below ω^e: it is the right part, or it lies below ω^e too. -/
theorem absorb_or (h : Nf a) (t : TopBelow e a) (c : ONote) : a + c = c ∨ TopBelow e (a + c) := by
  induction a generalizing e with
  | zero => exact .inl rfl
  | oadd f n a _ k =>
    rw [oadd_add]
    rcases k h.2.1 h.2.2 with k | k
    · rw [k]
      cases c with
      | zero => exact .inr t
      | oadd g m c =>
        rcases tri f g with l | rfl | l
        · exact .inl (aux_lt l)
        · rw [aux_eq]; exact .inr t
        · rw [aux_gt l]; exact .inr t
    · rw [aux_top k]; exact .inr t

theorem lt_of_top (t : TopBelow e x) (m : ℕ+) (b : ONote) : Lt x (oadd e m b) := by
  cases x with
  | zero => rfl
  | oadd f n a => exact lt_oadd.mpr (.inl t)

/-- **Addition is monotone on the left**; here a must be in normal form. -/
theorem add_le_add_right (h : Nf a) (l : Le a b) (c : ONote) : Le (a + c) (b + c) := by
  induction a generalizing b with
  | zero => exact le_add_left b c
  | oadd e n a _ k =>
    cases b with
    | zero => rcases le_iff_lt.mp l with l | l; exacts [absurd l (not_lt_zero _), by cases l]
    | oadd f m b =>
      rcases le_oadd.mp l with v | ⟨rfl, v | ⟨rfl, v⟩⟩
      · rcases absorb_or (e := f) h v c with u | u
        · rw [u]; exact le_add_left _ _
        · exact (lt_of_lt_of_le (lt_of_top u m b) (le_add_right _ _)).le
      · rw [oadd_add, oadd_add]
        rcases absorb_or h.2.1 h.2.2 c with u | u
        · rw [u]; exact le_trans (aux_mono (le_add_left b c)) (aux_num v _)
        · rw [aux_top u]
          refine le_trans ?_ (head_le_aux e m (b + c))
          rw [le_oadd]; exact .inr ⟨rfl, .inl v⟩
      · rw [oadd_add, oadd_add]; exact aux_mono (k h.2.1 v)

/-! ### Part 4: the powers of ω -/

/-- ω^e. -/
def pw (e : ONote) : ONote := oadd e 1 0

theorem zero_mul (b : ONote) : 0 * b = 0 := by cases b <;> rfl
theorem mul_zero (a : ONote) : a * 0 = 0 := by cases a <;> rfl

theorem mul_one (a : ONote) : a * pw 0 = a := by
  cases a with
  | zero => rfl
  | oadd e n a => change (if (0 : ONote) = 0 then oadd e (n * 1) a else oadd (e + 0) 1 (oadd e n a * 0)) = _; rw [if_pos rfl, _root_.mul_one]

theorem mul_pw (e : ONote) (n : ℕ+) (a : ONote) (h : f ≠ 0) : oadd e n a * pw f = pw (e + f) := by
  change (if f = 0 then _ else oadd (e + f) 1 (oadd e n a * 0)) = _
  rw [if_neg h, mul_zero]; rfl

theorem add_ne (h : f ≠ 0) (e : ONote) : e + f ≠ 0 := pos_iff.mp (add_pos_iff.mpr (.inr (pos_iff.mpr h)))

/-- ω^(e+f) = ω^e · ω^f. -/
theorem pw_add (h : Nf e) (f : ONote) : pw (e + f) = pw e * pw f := by
  by_cases k : f = 0
  · subst k; rw [mul_one, add_zero h]
  · exact (mul_pw e 1 0 k).symm

/-- (a·ω^e)·ω^f = a·(ω^e·ω^f). -/
theorem mul_pw_assoc (a : ONote) (h : Nf e) (f : ONote) : a * pw e * pw f = a * (pw e * pw f) := by
  rw [← pw_add h]
  cases a with
  | zero => rw [show (.zero : ONote) = 0 from rfl, zero_mul, zero_mul, zero_mul]
  | oadd g n a =>
    by_cases k : e = 0
    · subst k; rw [mul_one, zero_add]
    by_cases l : f = 0
    · subst l; rw [mul_one, add_zero h]
    rw [mul_pw _ _ _ k, mul_pw _ _ _ (add_ne l e), pw, mul_pw _ _ _ l, add_assoc']

theorem one_mul (e : ONote) : pw 0 * pw e = pw e := by
  by_cases k : e = 0
  · subst k; exact mul_one _
  · exact mul_pw 0 1 0 k

theorem mul_pw_pos : Lt 0 (a * pw e) ↔ Lt 0 a := by
  cases a with
  | zero => rw [show (.zero : ONote) = 0 from rfl, zero_mul]
  | oadd g n a =>
    by_cases k : e = 0
    · subst k; rw [mul_one]
    · rw [mul_pw _ _ _ k]; exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem nf_pw (h : Nf e) : Nf (pw e) := ⟨h, trivial, trivial⟩
theorem nf_mul_pw (h : Nf a) (k : Nf e) : Nf (a * pw e) := by
  cases a with
  | zero => rw [show (.zero : ONote) = 0 from rfl, zero_mul]; trivial
  | oadd g n a =>
    by_cases l : e = 0
    · subst l; rw [mul_one]; exact h
    · rw [mul_pw _ _ _ l]; exact nf_pw (nf_add h.1 k)

theorem pw_mono (h : Le e f) : Le (pw e) (pw f) := by
  rcases le_iff_lt.mp h with h | rfl
  · exact (lt_oadd.mpr (.inl h)).le
  · exact le_refl _

theorem le_mul_pw (a e : ONote) : Le a (a * pw e) := by
  cases a with
  | zero => exact zero_le _
  | oadd g n a =>
    by_cases l : e = 0
    · subst l; rw [mul_one]; exact le_refl _
    · rw [mul_pw _ _ _ l]; exact (lt_oadd.mpr (.inl (lt_add_of_pos g (pos_iff.mpr l)))).le

theorem one_le (h : Lt 0 a) : Le (pw 0) a := by
  cases a with
  | zero => exact absurd h (lt_irrefl _)
  | oadd g n a =>
    rw [pw, le_oadd]
    cases g with
    | zero =>
      refine .inr ⟨rfl, ?_⟩
      rcases (show 1 ≤ n from _root_.one_le).lt_or_eq with l | l
      exacts [.inl l, .inr ⟨l, zero_le _⟩]
    | oadd => exact .inl rfl

theorem pw_le_mul_pw (h : Lt 0 a) (e : ONote) : Le (pw e) (a * pw e) := by
  by_cases l : e = 0
  · subst l; rw [mul_one]; exact one_le h
  · cases a with
    | zero => exact absurd h (lt_irrefl _)
    | oadd g n a => rw [mul_pw _ _ _ l]; exact pw_mono (le_add_left g e)

theorem mul_pw_mono (h : Nf a) (l : Le a b) (k : Le e f) : Le (a * pw e) (b * pw f) := by
  have right : Le (b * pw e) (b * pw f) := by
    cases b with
    | zero => rw [show (.zero : ONote) = 0 from rfl, zero_mul]; exact zero_le _
    | oadd g n b =>
      by_cases u : e = 0
      · subst u; rw [mul_one]; exact le_mul_pw _ _
      have v : f ≠ 0 := pos_iff.mp (lt_of_lt_of_le (pos_iff.mpr u) k)
      rw [mul_pw _ _ _ u, mul_pw _ _ _ v]; exact pw_mono (add_le_add_left k g)
  refine le_trans ?_ right
  cases a with
  | zero => rw [show (.zero : ONote) = 0 from rfl, zero_mul]; exact zero_le _
  | oadd g n a =>
    cases b with
    | zero => rcases le_iff_lt.mp l with l | l; exacts [absurd l (not_lt_zero _), by cases l]
    | oadd g' m b =>
      by_cases u : e = 0
      · subst u; rw [mul_one, mul_one]; exact l
      rw [mul_pw _ _ _ u, mul_pw _ _ _ u]
      apply pw_mono
      rcases le_oadd.mp l with l | ⟨rfl, -⟩
      exacts [add_le_add_right h.1 l.le e, le_refl _]

/-- The exponent of the leading term is below the notation, for all notations. -/
theorem exp_lt (e : ONote) (n : ℕ+) (a : ONote) : Lt e (oadd e n a) := by
  induction e generalizing n a with
  | zero => rfl
  | oadd f m b h _ => exact lt_oadd.mpr (.inl (h m b))

/-- a < ω^a, for all notations. -/
theorem lt_pw (a : ONote) : Lt a (pw a) := by
  cases a with
  | zero => rfl
  | oadd e n a => exact lt_oadd.mpr (.inl (exp_lt e n a))

/-! ### Part 5: a normal form is the sum of its terms -/

/-- x + ⋯ + x, k times. -/
def times (x : ONote) : ℕ → ONote
  | 0 => 0
  | k+1 => times x k + x

theorem times_pw (e : ONote) (k : ℕ) (n : ℕ+) (l : (n : ℕ) = k + 1) : times (pw e) (k + 1) = oadd e n 0 := by
  induction k generalizing n with
  | zero =>
    have : n = 1 := PNat.eq l
    subst this; rfl
  | succ k ih =>
    rw [times, ih ⟨k + 1, k.succ_pos⟩ rfl, pw, oadd_add, zero_add, aux_eq]
    congr 1
    exact PNat.eq (by rw [PNat.add_coe, l]; rfl)

theorem oadd_eq (h : Nf (oadd e n a)) : times (pw e) n + a = oadd e n a := by
  have p := n.pos
  obtain ⟨k, l⟩ : ∃ k : ℕ, (n : ℕ) = k + 1 := ⟨n - 1, by omega⟩
  rw [l, times_pw _ k n l, oadd_add, zero_add, aux_top h.2.2]

/-! ### Part 6: the same notions as in mathlib (this part uses ordinals) -/

/-- The recursive normal forms are those of mathlib. -/
theorem nf_iff (a : ONote) : Nf a ↔ a.NF := by
  induction a with
  | zero => exact ⟨fun _ => NF.zero, fun _ => trivial⟩
  | oadd e n a p q =>
    constructor
    · rintro ⟨h, k, t⟩
      haveI := p.mp h
      exact NF.oadd (p.mp h) n (nfBelow_iff_topBelow.mpr ⟨q.mp k, t⟩)
    · intro h
      haveI := h.fst
      exact ⟨p.mpr h.fst, q.mpr h.snd, (nfBelow_iff_topBelow.mp h.snd').2⟩

/-- The order of `NONote` is the order given by the comparison. -/
theorem lt_iff (a b : NONote) : a < b ↔ Lt a.val b.val := (NONote.cmp_compares a b).eq_lt.symm
theorem le_iff (a b : NONote) : a ≤ b ↔ Le a.val b.val := by
  rw [← not_lt, lt_iff, ← not_le, not_not]

/-- The operations of `NONote` are those of the notations. -/
theorem add_val (a b : NONote) : (a + b).val = a.val + b.val := rfl
theorem mul_val (a b : NONote) : (a * b).val = a.val * b.val := rfl
theorem pow_val (a : NONote) : (PointerCover.Stack.pow a).val = pw a.val := rfl
theorem one_val : (NONote.ofNat 1).val = pw 0 := rfl

/-! ### Part 7: the laws in the form in which L1, L2 and (S2) use them

Each is one of the laws of Part 1 to Part 5, moved along `lt_iff` and `le_iff`. Products occur in the chain only with a power of ω on the right. -/

section Laws
open PointerCover.Stack (pow)

theorem nf_val (a : NONote) : Nf a.val := (nf_iff _).mpr a.property

theorem laws_add (a b c : NONote) : a + 0 = a ∧ 0 + a = a ∧ (a + b) + c = a + (b + c) ∧ (0 : NONote) ≤ a ∧ a ≤ a + b ∧ b ≤ a + b ∧ ((0 : NONote) < b → a < a + b) ∧
    (a ≤ b → c + a ≤ c + b) ∧ (a ≤ b → a + c ≤ b + c) ∧ ((0 : NONote) < a + b ↔ (0 : NONote) < a ∨ (0 : NONote) < b) ∧ (¬ (0 : NONote) < a → a = 0) := by
  simp only [lt_iff, le_iff]
  exact ⟨Subtype.ext (add_zero (nf_val a)), Subtype.ext (zero_add _), Subtype.ext (add_assoc' _ _ _), zero_le _, le_add_right _ _, le_add_left _ _, lt_add_of_pos _,
    fun h => add_le_add_left h _, fun h => add_le_add_right (nf_val a) h _, add_pos_iff, fun h => Subtype.ext (by by_contra k; exact h (pos_iff.mpr k))⟩

theorem laws_pow (a b c d : NONote) : a * pow 0 = a ∧ pow 0 = NONote.ofNat 1 ∧ 0 * a = 0 ∧ NONote.ofNat 1 * pow a = pow a ∧ pow (a + b) = pow a * pow b ∧
    a * pow b * pow c = a * (pow b * pow c) ∧ (0 : NONote) < pow a ∧ ((0 : NONote) < a * pow b ↔ (0 : NONote) < a) ∧ a < pow a ∧ (a ≤ b → pow a ≤ pow b) ∧
    a ≤ a * pow b ∧ ((0 : NONote) < a → pow b ≤ a * pow b) ∧ (a ≤ b → c ≤ d → a * pow c ≤ b * pow d) := by
  simp only [lt_iff, le_iff]
  exact ⟨Subtype.ext (mul_one _), rfl, Subtype.ext (zero_mul _), Subtype.ext (one_mul _), Subtype.ext (pw_add (nf_val a) _), Subtype.ext (mul_pw_assoc _ (nf_val b) _), rfl,
    mul_pw_pos, lt_pw _, pw_mono, le_mul_pw _ _, fun h => pw_le_mul_pw h _, fun h k => mul_pw_mono (nf_val a) h k⟩
end Laws

end LogicUnity.CrossRepo.RoadFiniteProof.Nota
