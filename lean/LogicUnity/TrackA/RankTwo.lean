import LogicUnity.TrackA.TransferLimit

/-!
# LogicUnity.TrackA.RankTwo

Theorem J at level two (notes A-R19): on the terms `U2` — unit forests with the generator
constructor — the operational rules (successor, transient step `M2`, fundamental sequence
`E2`) are defined on terms, and Qi's rank recursion over these rules assigns to every term
its valuation `t2`.

* Part 1: the iteration hierarchy `Hier g` over an inflationary step `g` (the lemmas that
  `IterJ` has for `J`), and the operator `H` as a function of its third argument.
* Part 2: the rules on `U2`.  New against `UnitForest`: a generator row as last row is
  transient, `gen i p nil ↦ child i (unit p i)` (the limit row gets a unit whose limit
  forest is a copy of the forest to its left); a leaf below a limit row that carries a
  generator row is of limit type, with terms `gen (… (gen i p q) …) p q`.
* Part 3: `theorem_J2 : HasRankU2 x (t2 x)`, uniqueness, `hasRankU2_iff`.

That Qi's operations on the corresponding patterns are these rules is checked by
execution (`code/level2_terms.py`), not in Lean.
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-! ### Part 1: hierarchies over an inflationary step -/

section hier

variable {g : Ordinal.{0} → Ordinal.{0}} (hg : ∀ x, x < g x)

include hg

theorem lt_Hier (c : Ordinal.{0}) : ∀ a : Ordinal.{0}, a < Hier g c a := by
  induction c using Ordinal.limitRecOn with
  | zero => intro a; rw [Hier_zero]; exact hg a
  | add_one c ih =>
    intro a
    rw [Hier_add_one]
    exact lt_of_lt_of_le (ih a) (Ordinal.le_iSup (fun n : ℕ => (Hier g c)^[n] a) 1)
  | limit c hl _ =>
    intro a
    rw [Hier_limit g hl]
    have h0 : (0 : Ordinal.{0}) < c := pos_iff_ne_zero.2 hl.ne_bot
    have := Ordinal.le_iSup (fun μ : Set.Iio c => Hier g μ.1 a) ⟨0, h0⟩
    refine lt_of_lt_of_le ?_ this
    show a < Hier g 0 a
    rw [Hier_zero]; exact hg a

theorem Hier_iter_lt (c a : Ordinal.{0}) (n : ℕ) : (Hier g c)^[n] a < Hier g (c + 1) a := by
  rw [Hier_add_one]
  have h1 : (Hier g c)^[n] a < (Hier g c)^[n + 1] a := by
    rw [Function.iterate_succ_apply']; exact lt_Hier hg c _
  exact lt_of_lt_of_le h1 (Ordinal.le_iSup (fun n : ℕ => (Hier g c)^[n] a) (n + 1))

theorem Hier_le_add_one (c a : Ordinal.{0}) : Hier g c a ≤ Hier g (c + 1) a := by
  have := (Hier_iter_lt hg c a 1).le
  simpa using this

theorem Hier_idx_mono (a : Ordinal.{0}) : ∀ {μ c : Ordinal.{0}}, μ ≤ c → Hier g μ a ≤ Hier g c a := by
  intro μ c
  induction c using Ordinal.limitRecOn with
  | zero => intro h; rw [nonpos_iff_eq_zero.1 h]
  | add_one c ih =>
    intro h
    rcases h.lt_or_eq with h | h
    · exact (ih (Order.lt_add_one_iff.1 h)).trans (Hier_le_add_one hg c a)
    · rw [h]
  | limit c hl _ =>
    intro h
    rcases h.lt_or_eq with h | h
    · rw [Hier_limit g hl]
      exact Ordinal.le_iSup (fun ν : Set.Iio c => Hier g ν.1 a) ⟨μ, h⟩
    · rw [h]

theorem Hier_strict (a : Ordinal.{0}) {μ c : Ordinal.{0}} (h : μ < c) : Hier g μ a < Hier g c a := by
  have h1 : Hier g μ a < Hier g (μ + 1) a := by
    have := Hier_iter_lt hg μ a 1
    simpa using this
  exact lt_of_lt_of_le h1 (Hier_idx_mono hg a (Order.add_one_le_of_lt h))

end hier

/-- For an inflationary `F`: every iterate is below the supremum of the iterates, and the
supremum along `2 ^ (m + 1)` is the same. -/
theorem iter_facts {F : Ordinal.{0} → Ordinal.{0}} (hF : ∀ x, x < F x) (l : Ordinal.{0}) :
    (∀ n : ℕ, F^[n] l < ⨆ k : ℕ, F^[k] l) ∧ ⨆ m : ℕ, F^[2 ^ (m + 1)] l = ⨆ k : ℕ, F^[k] l := by
  have hmono : Monotone fun n : ℕ => F^[n] l := monotone_nat_of_le_succ fun n => by
    show F^[n] l ≤ F^[n + 1] l
    rw [Function.iterate_succ_apply']; exact (hF _).le
  refine ⟨fun n => ?_, le_antisymm ?_ ?_⟩
  · have h1 : F^[n] l < F^[n + 1] l := by rw [Function.iterate_succ_apply']; exact hF _
    exact lt_of_lt_of_le h1 (Ordinal.le_iSup (fun k : ℕ => F^[k] l) (n + 1))
  · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun k : ℕ => F^[k] l) (2 ^ (m + 1))
  · apply Ordinal.iSup_le
    intro n
    have hn : n ≤ 2 ^ (n + 1) :=
      (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    exact (hmono hn).trans (Ordinal.le_iSup (fun m : ℕ => F^[2 ^ (m + 1)] l) n)

theorem one_add_le_add_one (x : Ordinal.{0}) : 1 + x ≤ x + 1 := by
  rcases lt_or_ge x ω with h | h
  · obtain ⟨n, rfl⟩ := lt_omega0.1 h
    have : (1 : Ordinal.{0}) + (n : Ordinal.{0}) = (n : Ordinal.{0}) + 1 := by
      have h1 : ((1 + n : ℕ) : Ordinal.{0}) = ((n + 1 : ℕ) : Ordinal.{0}) := by rw [Nat.add_comm]
      push_cast at h1
      exact h1
    rw [this]
  · rw [one_add_of_omega0_le h]; exact le_self_add

/-! #### The operator `H` in its third argument -/

theorem lt_pairStepA (a x : Ordinal.{0}) : x < pairStepA a x := by
  have h1 : x < gseq x a 1 := by
    show x < x + ω ^ J x a
    exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  exact lt_of_lt_of_le h1 (Ordinal.le_iSup (gseq x a) 1)

theorem H_zero (l a : Ordinal.{0}) : H l a 0 = l + ω ^ J l a := by
  unfold H; rw [if_pos rfl]

theorem H_pos (l a : Ordinal.{0}) {τ : Ordinal.{0}} (h : τ ≠ 0) :
    H l a τ = Hier (pairStepA a) (τ - 1) l := by
  unfold H; rw [if_neg h]

theorem gseq_eq_iter (l a : Ordinal.{0}) : ∀ j : ℕ, gseq l a j = (fun x => H x a 0)^[j] l
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', ← gseq_eq_iter l a j, H_zero]; rfl

theorem lt_H (l a τ : Ordinal.{0}) : l < H l a τ := by
  by_cases h : τ = 0
  · rw [h, H_zero]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  · rw [H_pos l a h]; exact lt_Hier (lt_pairStepA a) _ _

theorem sub_one_add_one {τ : Ordinal.{0}} (h : τ ≠ 0) : τ + 1 - 1 = τ - 1 + 1 := by
  have h1 : (1 : Ordinal.{0}) ≤ τ := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h)
  have h2 : τ + 1 = 1 + (τ - 1 + 1) := by
    rw [← add_assoc, Ordinal.add_sub_cancel_of_le h1]
  rw [h2, Ordinal.add_sub_cancel]

/-- One more row below: the supremum of the iterates. -/
theorem H_succ (l a τ : Ordinal.{0}) :
    H l a (τ + 1) = ⨆ n : ℕ, (fun x => H x a τ)^[n] l := by
  have hne : τ + 1 ≠ 0 := by
    intro h0
    have : (1 : Ordinal.{0}) ≤ 0 := h0 ▸ (le_add_self : (1 : Ordinal.{0}) ≤ τ + 1)
    exact absurd this (by norm_num)
  by_cases h : τ = 0
  · subst h
    rw [H_pos l a hne, zero_add, Ordinal.sub_self, Hier_zero]
    show ⨆ j, gseq l a j = _
    exact iSup_congr fun j => gseq_eq_iter l a j
  · rw [H_pos l a hne, sub_one_add_one h, Hier_add_one]
    have : (fun x => H x a τ) = Hier (pairStepA a) (τ - 1) := funext fun x => H_pos x a h
    rw [this]

theorem sub_one_lt {τ₁ τ₂ : Ordinal.{0}} (h1 : τ₁ ≠ 0) (h : τ₁ < τ₂) : τ₁ - 1 < τ₂ - 1 := by
  have e1 : 1 + (τ₁ - 1) = τ₁ :=
    Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h1))
  have e2 : 1 + (τ₂ - 1) = τ₂ :=
    Ordinal.add_sub_cancel_of_le
      (Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le h))
  rw [← e1, ← e2] at h
  exact (add_lt_add_iff_left 1).1 h

theorem H_strict (l a : Ordinal.{0}) {τ₁ τ₂ : Ordinal.{0}} (h : τ₁ < τ₂) :
    H l a τ₁ < H l a τ₂ := by
  have h2 : τ₂ ≠ 0 := (pos_iff_ne_zero.1 (lt_of_le_of_lt zero_le h))
  rw [H_pos l a h2]
  by_cases h1 : τ₁ = 0
  · subst h1
    rw [H_zero]
    have hlt : l + ω ^ J l a < pairStepA a l := by
      have ha : gseq l a 1 < gseq l a 2 := by
        show gseq l a 1 < gseq l a 1 + ω ^ J (gseq l a 1) a
        exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
      exact lt_of_lt_of_le ha (Ordinal.le_iSup (gseq l a) 2)
    refine lt_of_lt_of_le hlt ?_
    have := Hier_idx_mono (lt_pairStepA a) l (zero_le : (0 : Ordinal.{0}) ≤ τ₂ - 1)
    rwa [Hier_zero] at this
  · rw [H_pos l a h1]
    exact Hier_strict (lt_pairStepA a) l (sub_one_lt h1 h)

/-- Continuity in the third argument along a sequence from below. -/
theorem H_iSup (l a : Ordinal.{0}) {τ : Ordinal.{0}} (f : ℕ → Ordinal.{0}) (hf : ∀ m, f m < τ)
    (hsup : ⨆ m, f m = τ) : ⨆ m, H l a (f m) = H l a τ := by
  have hlim : IsSuccLimit τ := by
    rcases zero_or_succ_or_isSuccLimit τ with h | ⟨b, hb⟩ | h
    · exact absurd (hf 0) (by rw [h]; exact not_lt.2 zero_le)
    · exfalso
      have hle : ⨆ m, f m ≤ b := Ordinal.iSup_le fun m => by
        have := hf m
        rw [← hb] at this
        exact Order.lt_succ_iff.1 this
      rw [hsup, ← hb] at hle
      exact absurd hle (not_le.2 (Order.lt_succ b))
    · exact h
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => (H_strict l a (hf m)).le
  · have hτ : τ - 1 = τ := by
      have h1 : 1 + τ = τ := one_add_of_omega0_le (omega0_le_of_isSuccLimit hlim)
      calc τ - 1 = 1 + τ - 1 := by rw [h1]
        _ = τ := Ordinal.add_sub_cancel 1 τ
    rw [H_pos l a hlim.ne_bot, hτ, Hier_limit _ hlim]
    apply Ordinal.iSup_le
    intro μ
    -- pick m with μ + 1 < f m
    have hμ1 : μ.1 + 1 < ⨆ m, f m := by rw [hsup]; exact hlim.add_one_lt μ.2
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hμ1
    have hfm : f m ≠ 0 := pos_iff_ne_zero.1 (lt_of_le_of_lt zero_le hm)
    have e : 1 + (f m - 1) = f m :=
      Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hfm))
    have hle : μ.1 ≤ f m - 1 := by
      by_contra hcon
      have hlt : f m - 1 < μ.1 := not_le.1 hcon
      have h1 : f m - 1 + 1 ≤ μ.1 := Order.add_one_le_of_lt hlt
      have h2 : f m ≤ μ.1 := by
        calc f m = 1 + (f m - 1) := e.symm
          _ ≤ f m - 1 + 1 := one_add_le_add_one _
          _ ≤ μ.1 := h1
      exact absurd (hm.trans_le h2) (not_lt.2 le_self_add)
    have hH : Hier (pairStepA a) μ.1 l ≤ H l a (f m) := by
      rw [H_pos l a hfm]; exact Hier_idx_mono (lt_pairStepA a) l hle
    exact hH.trans (Ordinal.le_iSup (fun m => H l a (f m)) m)

/-! ### Part 2: the rules on `U2` -/

namespace U2

/-- `i` followed by `n` children with items `c`. -/
def rep2 : ℕ → U2 → U2 → U2
  | 0, i, _ => i
  | n + 1, i, c => child (rep2 n i c) c

/-- `i` followed by `n` units with limit forest `l`. -/
def repUnit2 : ℕ → U2 → U2 → U2
  | 0, i, _ => i
  | n + 1, i, l => unit (repUnit2 n i l) l

/-- `n` limit rows in a row, each with items `p`, a generator row, and `q` below. -/
def genRep : ℕ → U2 → U2 → U2 → U2
  | 0, i, _, _ => i
  | n + 1, i, p, q => gen (genRep n i p q) p q

/-- Number of transient steps before the pattern stops being transient. -/
def steps2 : U2 → ℕ
  | nil => 0
  | child _ k => steps2 k
  | unit i l =>
    match l with
    | nil => steps2 i + 1
    | child _ _ => steps2 l
    | unit _ _ => steps2 l
    | gen _ _ _ => steps2 l
  | gen i p q =>
    match q with
    | nil =>
      (match i with
        | nil => steps2 p + 1
        | child _ _ => steps2 i
        | unit _ _ => steps2 i
        | gen _ _ _ => steps2 i) + 1
    | child _ _ => steps2 q
    | unit _ _ => steps2 q
    | gen _ _ _ => steps2 q

/-- The transient step.  New: a generator row as last row gives its limit row a unit whose
limit forest is a copy of the forest to the left. -/
def M2 : U2 → U2
  | nil => nil
  | child i k => child i (M2 k)
  | unit i l =>
    match l with
    | nil => child i i
    | child _ _ => unit i (M2 l)
    | unit _ _ => unit i (M2 l)
    | gen _ _ _ => unit i (M2 l)
  | gen i p q =>
    match q with
    | nil => child i (unit p i)
    | child _ _ => gen i p (M2 q)
    | unit _ _ => gen i p (M2 q)
    | gen _ _ _ => gen i p (M2 q)

/-- The fundamental sequence.  New: a leaf below a limit row with a generator row repeats
that limit row, generator row included. -/
def E2 (m : ℕ) : U2 → U2
  | nil => nil
  | child i k =>
    match k with
    | nil => i
    | child c' d =>
      match d with
      | nil => rep2 (2 ^ m) i c'
      | child _ _ => child i (E2 m k)
      | unit _ _ => child i (E2 m k)
      | gen _ _ _ => child i (E2 m k)
    | unit _ _ => child i (E2 m k)
    | gen _ _ _ => child i (E2 m k)
  | unit i l =>
    match l with
    | nil => unit i nil
    | child l' d =>
      match d with
      | nil => repUnit2 (2 ^ m) i l'
      | child _ _ => unit i (E2 m l)
      | unit _ _ => unit i (E2 m l)
      | gen _ _ _ => unit i (E2 m l)
    | unit _ _ => unit i (E2 m l)
    | gen _ _ _ => unit i (E2 m l)
  | gen i p q =>
    match q with
    | nil => gen i p nil
    | child q' d =>
      match d with
      | nil => genRep (2 ^ m) i p q'
      | child _ _ => gen i p (E2 m q)
      | unit _ _ => gen i p (E2 m q)
      | gen _ _ _ => gen i p (E2 m q)
    | unit _ _ => gen i p (E2 m q)
    | gen _ _ _ => gen i p (E2 m q)

/-- Limit type. -/
def Lim2 : U2 → Prop
  | nil => False
  | child _ k => k ≠ nil ∧ steps2 k = 0
  | unit _ l => l ≠ nil ∧ steps2 l = 0
  | gen _ _ q => q ≠ nil ∧ steps2 q = 0

theorem steps2_unit_of_ne {i l : U2} (h : l ≠ nil) : steps2 (unit i l) = steps2 l := by
  cases l with
  | nil => exact absurd rfl h
  | child _ _ => rfl
  | unit _ _ => rfl
  | gen _ _ _ => rfl

theorem steps2_gen_of_ne {i p q : U2} (h : q ≠ nil) : steps2 (gen i p q) = steps2 q := by
  cases q with
  | nil => exact absurd rfl h
  | child _ _ => rfl
  | unit _ _ => rfl
  | gen _ _ _ => rfl

theorem steps2_gen_nil (i p : U2) : steps2 (gen i p nil) = steps2 (unit p i) + 1 := by
  cases i <;> rfl

theorem Lim2.steps_eq {x : U2} (h : Lim2 x) : steps2 x = 0 := by
  cases x with
  | nil => exact h.elim
  | child _ k => exact h.2
  | unit _ l => rw [steps2_unit_of_ne h.1]; exact h.2
  | gen _ _ q => rw [steps2_gen_of_ne h.1]; exact h.2

theorem leaf_or_lim2 {k : U2} (hk : k ≠ nil) (hs : steps2 k = 0) :
    (∃ c', k = child c' nil) ∨ Lim2 k := by
  cases k with
  | nil => exact absurd rfl hk
  | child c' d =>
    by_cases hd : d = nil
    · exact Or.inl ⟨c', by rw [hd]⟩
    · exact Or.inr ⟨hd, hs⟩
  | unit c' l =>
    by_cases hl : l = nil
    · subst hl; simp [steps2] at hs
    · exact Or.inr ⟨hl, by rwa [steps2_unit_of_ne hl] at hs⟩
  | gen i p q =>
    by_cases hq : q = nil
    · subst hq; rw [steps2_gen_nil] at hs; exact absurd hs (Nat.succ_ne_zero _)
    · exact Or.inr ⟨hq, by rwa [steps2_gen_of_ne hq] at hs⟩

theorem E2_child_of_lim (m : ℕ) (i : U2) {k : U2} (hk : Lim2 k) :
    E2 m (child i k) = child i (E2 m k) := by
  cases k with
  | nil => exact hk.elim
  | child c' d =>
    cases d with
    | nil => exact absurd rfl hk.1
    | child _ _ => rfl
    | unit _ _ => rfl
    | gen _ _ _ => rfl
  | unit _ _ => rfl
  | gen _ _ _ => rfl

theorem E2_unit_of_lim (m : ℕ) (i : U2) {l : U2} (hl : Lim2 l) :
    E2 m (unit i l) = unit i (E2 m l) := by
  cases l with
  | nil => exact hl.elim
  | child l' d =>
    cases d with
    | nil => exact absurd rfl hl.1
    | child _ _ => rfl
    | unit _ _ => rfl
    | gen _ _ _ => rfl
  | unit _ _ => rfl
  | gen _ _ _ => rfl

theorem E2_gen_of_lim (m : ℕ) (i p : U2) {q : U2} (hq : Lim2 q) :
    E2 m (gen i p q) = gen i p (E2 m q) := by
  cases q with
  | nil => exact hq.elim
  | child q' d =>
    cases d with
    | nil => exact absurd rfl hq.1
    | child _ _ => rfl
    | unit _ _ => rfl
    | gen _ _ _ => rfl
  | unit _ _ => rfl
  | gen _ _ _ => rfl

theorem t2_rep2 (n : ℕ) (i c : U2) : t2 (rep2 n i c) = t2 i + ω ^ t2 c * n := by
  induction n with
  | zero => simp [rep2]
  | succ n ih => simp only [rep2, t2, ih, Nat.cast_succ, mul_add_one, add_assoc]

theorem t2_repUnit2 (n : ℕ) (i l : U2) : t2 (repUnit2 n i l) = (J (t2 l))^[n] (t2 i) := by
  induction n with
  | zero => simp [repUnit2]
  | succ n ih => rw [Function.iterate_succ_apply']; simp only [repUnit2, t2, ih]

theorem t2_genRep (n : ℕ) (i p q : U2) :
    t2 (genRep n i p q) = (fun x => H x (t2 p) (t2 q))^[n] (t2 i) := by
  induction n with
  | zero => simp [genRep]
  | succ n ih => rw [Function.iterate_succ_apply']; simp only [genRep, t2, ih]

/-- Along the fundamental sequence the valuation is smaller, and its supremum over
`m ≥ 1` is the valuation of the pattern. -/
theorem E2_facts (x : U2) : Lim2 x →
    (∀ m, t2 (E2 m x) < t2 x) ∧ ⨆ m : ℕ, t2 (E2 (m + 1) x) = t2 x := by
  induction x with
  | nil => intro h; exact h.elim
  | child i k _ ihk =>
    intro h
    rcases leaf_or_lim2 h.1 h.2 with ⟨c', rfl⟩ | hk
    · have e : ∀ m, t2 (E2 m (child i (child c' nil))) =
          t2 i + ω ^ t2 c' * ((2 ^ m : ℕ) : Ordinal) := fun m => t2_rep2 _ _ _
      have ho : t2 (child i (child c' nil)) = t2 i + ω ^ (t2 c' + 1) := by simp [t2]
      obtain ⟨f1, f2⟩ := U.rep_facts (t2 i) (t2 c')
      refine ⟨fun m => by rw [e, ho]; exact f1 _, ?_⟩
      simp only [e]
      rw [ho]; exact f2
    · obtain ⟨h1, h2⟩ := ihk hk
      have e : ∀ m, t2 (E2 m (child i k)) = t2 i + ω ^ t2 (E2 m k) := fun m => by
        rw [E2_child_of_lim m i hk]; rfl
      refine ⟨fun m => ?_, ?_⟩
      · rw [e]
        exact (add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right one_lt_omega0).2 (h1 m))
      · simp only [e]
        show _ = t2 i + ω ^ t2 k
        rw [← h2, (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
          (isNormal_add_right (t2 i)).map_iSup Ordinal.bddAbove_of_small]
  | unit i l _ ihl =>
    intro h
    rcases leaf_or_lim2 h.1 h.2 with ⟨l', rfl⟩ | hl
    · have e : ∀ m, t2 (E2 m (unit i (child l' nil))) = (J (t2 l'))^[2 ^ m] (t2 i) :=
        fun m => t2_repUnit2 _ _ _
      have ho : t2 (unit i (child l' nil)) = J (t2 l' + 1) (t2 i) := by simp [t2]
      refine ⟨fun m => by rw [e, ho]; exact J_iter_lt _ _ _, ?_⟩
      simp only [e]
      rw [ho]; exact J_add_one_pow _ _
    · obtain ⟨h1, h2⟩ := ihl hl
      have e : ∀ m, t2 (E2 m (unit i l)) = J (t2 (E2 m l)) (t2 i) := fun m => by
        rw [E2_unit_of_lim m i hl]; rfl
      refine ⟨fun m => by rw [e]; exact J_strict _ (h1 m), ?_⟩
      simp only [e]
      exact J_iSup (t2 i) (fun m => t2 (E2 (m + 1) l)) (fun m => h1 _) h2
  | gen i p q _ _ ihq =>
    intro h
    rcases leaf_or_lim2 h.1 h.2 with ⟨q', rfl⟩ | hq
    · -- the pair limit and its iterates
      have e : ∀ m, t2 (E2 m (gen i p (child q' nil))) =
          (fun x => H x (t2 p) (t2 q'))^[2 ^ m] (t2 i) := fun m => t2_genRep _ _ _ _
      have ho : t2 (gen i p (child q' nil)) = H (t2 i) (t2 p) (t2 q' + 1) := by simp [t2]
      obtain ⟨f1, f2⟩ := iter_facts (fun x => lt_H x (t2 p) (t2 q')) (t2 i)
      refine ⟨fun m => by rw [e, ho, H_succ]; exact f1 _, ?_⟩
      simp only [e]
      rw [ho, H_succ]; exact f2
    · obtain ⟨h1, h2⟩ := ihq hq
      have e : ∀ m, t2 (E2 m (gen i p q)) = H (t2 i) (t2 p) (t2 (E2 m q)) := fun m => by
        rw [E2_gen_of_lim m i p hq]; rfl
      refine ⟨fun m => by rw [e]; exact H_strict _ _ (h1 m), ?_⟩
      simp only [e]
      exact H_iSup (t2 i) (t2 p) (fun m => t2 (E2 (m + 1) q)) (fun m => h1 _) h2

theorem t2_M2 (x : U2) : steps2 x ≠ 0 → t2 (M2 x) = t2 x := by
  induction x with
  | nil => intro h; exact absurd rfl h
  | child i k _ ihk =>
    intro h
    show t2 i + ω ^ t2 (M2 k) = t2 i + ω ^ t2 k
    rw [ihk h]
  | unit i l _ ihl =>
    intro h
    cases l with
    | nil =>
      show t2 i + ω ^ t2 i = J (t2 nil) (t2 i)
      rw [show t2 nil = 0 from rfl, J_zero]
    | child a b =>
      show J (t2 (M2 (child a b))) (t2 i) = J (t2 (child a b)) (t2 i)
      rw [ihl h]
    | unit a b =>
      show J (t2 (M2 (unit a b))) (t2 i) = J (t2 (unit a b)) (t2 i)
      rw [ihl h]
    | gen a b c =>
      show J (t2 (M2 (gen a b c))) (t2 i) = J (t2 (gen a b c)) (t2 i)
      rw [ihl h]
  | gen i p q _ _ ihq =>
    intro h
    cases q with
    | nil =>
      show t2 i + ω ^ J (t2 i) (t2 p) = H (t2 i) (t2 p) (t2 nil)
      rw [show t2 nil = 0 from rfl, H_zero]
    | child a b =>
      show H (t2 i) (t2 p) (t2 (M2 (child a b))) = H (t2 i) (t2 p) (t2 (child a b))
      rw [ihq h]
    | unit a b =>
      show H (t2 i) (t2 p) (t2 (M2 (unit a b))) = H (t2 i) (t2 p) (t2 (unit a b))
      rw [ihq h]
    | gen a b c =>
      show H (t2 i) (t2 p) (t2 (M2 (gen a b c))) = H (t2 i) (t2 p) (t2 (gen a b c))
      rw [ihq h]

theorem M2_ne_nil_of_ne {x : U2} (h : x ≠ nil) : M2 x ≠ nil := by
  cases x with
  | nil => exact absurd rfl h
  | child _ _ => simp [M2]
  | unit _ l => cases l <;> simp [M2]
  | gen _ _ q => cases q <;> simp [M2]

theorem steps2_M2 (x : U2) : steps2 x ≠ 0 → steps2 (M2 x) + 1 = steps2 x := by
  induction x with
  | nil => intro h; exact absurd rfl h
  | child i k _ ihk => intro h; exact ihk h
  | unit i l _ ihl =>
    intro h
    cases l with
    | nil => rfl
    | child a b =>
      show steps2 (unit i (M2 (child a b))) + 1 = steps2 (child a b)
      rw [steps2_unit_of_ne (M2_ne_nil_of_ne (by simp))]; exact ihl h
    | unit a b =>
      show steps2 (unit i (M2 (unit a b))) + 1 = steps2 (unit a b)
      rw [steps2_unit_of_ne (M2_ne_nil_of_ne (by simp))]; exact ihl h
    | gen a b c =>
      show steps2 (unit i (M2 (gen a b c))) + 1 = steps2 (gen a b c)
      rw [steps2_unit_of_ne (M2_ne_nil_of_ne (by simp))]; exact ihl h
  | gen i p q _ _ ihq =>
    intro h
    cases q with
    | nil =>
      show steps2 (unit p i) + 1 = steps2 (gen i p nil)
      rw [steps2_gen_nil]
    | child a b =>
      show steps2 (gen i p (M2 (child a b))) + 1 = steps2 (child a b)
      rw [steps2_gen_of_ne (M2_ne_nil_of_ne (by simp))]; exact ihq h
    | unit a b =>
      show steps2 (gen i p (M2 (unit a b))) + 1 = steps2 (unit a b)
      rw [steps2_gen_of_ne (M2_ne_nil_of_ne (by simp))]; exact ihq h
    | gen a b c =>
      show steps2 (gen i p (M2 (gen a b c))) + 1 = steps2 (gen a b c)
      rw [steps2_gen_of_ne (M2_ne_nil_of_ne (by simp))]; exact ihq h

end U2

open U2

/-! ### Part 3: rank = valuation -/

/-- Qi's rank (Definition 4.10) over the rules on `U2`. -/
inductive HasRankU2 : U2 → Ordinal.{0} → Prop
  | nil : HasRankU2 U2.nil 0
  | succ {i : U2} {α : Ordinal.{0}} : HasRankU2 i α → HasRankU2 (U2.child i U2.nil) (α + 1)
  | trans {x : U2} {α : Ordinal.{0}} : steps2 x ≠ 0 → HasRankU2 (M2 x) α → HasRankU2 x α
  | lim {x : U2} (hx : Lim2 x) (f : ℕ → Ordinal.{0}) :
      (∀ m, HasRankU2 (E2 (m + 1) x) (f m)) → HasRankU2 x (⨆ m, f m)

theorem hasRankU2_t : ∀ (α : Ordinal.{0}) (n : ℕ) (x : U2),
    t2 x = α → steps2 x = n → HasRankU2 x (t2 x) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ihα =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro x hx hn
      by_cases hs : steps2 x = 0
      · have limit_case : Lim2 x → HasRankU2 x (t2 x) := by
          intro hL
          obtain ⟨h1, h2⟩ := E2_facts _ hL
          have key := HasRankU2.lim hL (fun m => t2 (E2 (m + 1) x))
            (fun m => ihα _ (hx ▸ h1 (m + 1)) _ _ rfl rfl)
          rw [h2] at key
          exact key
        cases x with
        | nil => simpa [t2] using HasRankU2.nil
        | child i k =>
          by_cases hk : k = U2.nil
          · subst hk
            have hlt : t2 i < α := by rw [← hx]; simp [t2]
            have := HasRankU2.succ (ihα (t2 i) hlt _ i rfl rfl)
            simpa [t2] using this
          · exact limit_case ⟨hk, hs⟩
        | unit i l =>
          by_cases hl : l = U2.nil
          · subst hl; simp [steps2] at hs
          · exact limit_case ⟨hl, by rwa [steps2_unit_of_ne hl] at hs⟩
        | gen i p q =>
          by_cases hq : q = U2.nil
          · subst hq; rw [steps2_gen_nil] at hs; exact absurd hs (Nat.succ_ne_zero _)
          · exact limit_case ⟨hq, by rwa [steps2_gen_of_ne hq] at hs⟩
      · have h1 := t2_M2 x hs
        have h2 := steps2_M2 x hs
        have := ihn (steps2 (M2 x)) (by omega) (M2 x) (h1.trans hx) rfl
        rw [h1] at this
        exact HasRankU2.trans hs this

/-- **Theorem J at level two**: every term has rank its valuation. -/
theorem theorem_J2 (x : U2) : HasRankU2 x (t2 x) := hasRankU2_t _ _ x rfl rfl

theorem hasRankU2_unique {x : U2} {α β : Ordinal.{0}} (h1 : HasRankU2 x α) (h2 : HasRankU2 x β) :
    α = β := by
  induction h1 generalizing β with
  | nil =>
    cases h2 with
    | nil => rfl
    | trans hs _ => exact absurd rfl hs
    | lim hx _ _ => exact hx.elim
  | succ _ ih =>
    cases h2 with
    | succ h => rw [ih h]
    | trans hs _ => exact absurd rfl hs
    | lim hx _ _ => exact absurd rfl hx.1
  | trans hs _ ih =>
    cases h2 with
    | nil => exact absurd rfl hs
    | succ _ => exact absurd rfl hs
    | trans _ h => exact ih h
    | lim hx _ _ => exact absurd hx.steps_eq hs
  | lim hx f _ ih =>
    cases h2 with
    | nil => exact hx.elim
    | succ _ => exact absurd rfl hx.1
    | trans hs _ => exact absurd hx.steps_eq hs
    | lim _ g hg =>
      have : f = g := funext fun m => ih m (hg m)
      rw [this]

/-- The rank over the level-two rules exists, is unique, and is the valuation. -/
theorem hasRankU2_iff (x : U2) (α : Ordinal.{0}) : HasRankU2 x α ↔ α = t2 x :=
  ⟨fun h => hasRankU2_unique h (theorem_J2 x), fun h => h ▸ theorem_J2 x⟩

/-- The term of Φ₂ has rank `φ(2,0)` over the rules. -/
theorem rank_phi2 : HasRankU2 (wrap phi2Forest) (veblen 2 0) := by
  rw [← t2_phi2]; exact theorem_J2 _

/-- The ranks over the rules are exactly the ordinals below `φ(3,0)`. -/
theorem rank2_range (α : Ordinal.{0}) :
    (∃ x : U2, Placed x ∧ HasRankU2 x α) ↔ α < veblen 3 0 := by
  rw [← t2_range]
  constructor
  · rintro ⟨x, hp, hx⟩; exact ⟨x, hp, ((hasRankU2_iff x α).1 hx).symm⟩
  · rintro ⟨x, hp, hx⟩; exact ⟨x, hp, hx ▸ theorem_J2 x⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.theorem_J2
#print axioms LogicUnity.TrackA.hasRankU2_iff
#print axioms LogicUnity.TrackA.rank2_range
