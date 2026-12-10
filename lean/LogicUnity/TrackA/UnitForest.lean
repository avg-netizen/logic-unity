import LogicUnity.TrackA.IterJ
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Principal

/-!
# LogicUnity.TrackA.UnitForest

Theorem J (LU-A-T7, notes A-R09) as a theorem about a recursion on *unit forests*.

A value of `U` is the list of items of a node (or the list of roots, or the limit forest of
a unit), written from the left: `child init kids` appends a child with items `kids`,
`unit init lam` appends a unit — a continuation row — with limit forest `lam`.

The three kinds of step of A-R09 §3 (not formalized here: that Qi's operations on the
corresponding patterns are these steps, Lemma M of A-R08):

* `child i nil` at the top: successor type, `del` gives `i`;
* the last element, followed inward, is a unit with empty limit forest: transient, and `M`
  replaces `unit c nil` by `child c c` (a copy of the node below itself);
* otherwise limit type: `E m` repeats the node of a last leaf child (`rep`), or the unit of
  a last leaf limit row (`repUnit`), `2 ^ m` times.

`HasRankU` is Qi's Definition 4.10 for these steps.  Main results: `theorem_J` — every unit
forest has rank `t`, the valuation of A-R09 with `J` the iteration hierarchy; uniqueness;
and `rank_pEp` — Qi's pattern `p_ep` has rank `ε₀` (Theorem E).
-/

namespace LogicUnity.TrackA

open Ordinal Order

/-- Unit forests, as item lists. -/
inductive U : Type
  | nil : U
  | child (init kids : U) : U
  | unit (init lam : U) : U

namespace U

/-- The valuation of A-R09 §2. -/
noncomputable def t : U → Ordinal.{0}
  | nil => 0
  | child i k => t i + ω ^ t k
  | unit i l => J (t l) (t i)

/-- `i` followed by `n` children with items `c`. -/
def rep : ℕ → U → U → U
  | 0, i, _ => i
  | n + 1, i, c => child (rep n i c) c

/-- `i` followed by `n` units with limit forest `l`. -/
def repUnit : ℕ → U → U → U
  | 0, i, _ => i
  | n + 1, i, l => unit (repUnit n i l) l

/-- Number of transient steps before the pattern stops being transient. -/
def steps : U → ℕ
  | nil => 0
  | child _ k => steps k
  | unit i l =>
    match l with
    | nil => steps i + 1
    | child _ _ => steps l
    | unit _ _ => steps l

/-- The transient step. -/
def M : U → U
  | nil => nil
  | child i k => child i (M k)
  | unit i l =>
    match l with
    | nil => child i i
    | child _ _ => unit i (M l)
    | unit _ _ => unit i (M l)

/-- The fundamental sequence. -/
def E (m : ℕ) : U → U
  | nil => nil
  | child i k =>
    match k with
    | nil => i
    | child c' d =>
      match d with
      | nil => rep (2 ^ m) i c'
      | child _ _ => child i (E m k)
      | unit _ _ => child i (E m k)
    | unit _ _ => child i (E m k)
  | unit i l =>
    match l with
    | nil => unit i nil
    | child l' d =>
      match d with
      | nil => repUnit (2 ^ m) i l'
      | child _ _ => unit i (E m l)
      | unit _ _ => unit i (E m l)
    | unit _ _ => unit i (E m l)

/-- Limit type. -/
def Lim : U → Prop
  | nil => False
  | child _ k => k ≠ nil ∧ steps k = 0
  | unit _ l => l ≠ nil ∧ steps l = 0

theorem steps_unit_of_ne {i l : U} (h : l ≠ nil) : steps (unit i l) = steps l := by
  cases l with
  | nil => exact absurd rfl h
  | child _ _ => rfl
  | unit _ _ => rfl

theorem Lim.steps_eq {x : U} (h : Lim x) : steps x = 0 := by
  cases x with
  | nil => exact h.elim
  | child _ k => exact h.2
  | unit _ l => rw [steps_unit_of_ne h.1]; exact h.2

/-- A non-empty list without transient steps ends in a leaf child or is of limit type. -/
theorem leaf_or_lim {k : U} (hk : k ≠ nil) (hs : steps k = 0) :
    (∃ c', k = child c' nil) ∨ Lim k := by
  cases k with
  | nil => exact absurd rfl hk
  | child c' d =>
    by_cases hd : d = nil
    · exact Or.inl ⟨c', by rw [hd]⟩
    · exact Or.inr ⟨hd, hs⟩
  | unit c' l =>
    by_cases hl : l = nil
    · subst hl; simp [steps] at hs
    · exact Or.inr ⟨hl, by rwa [steps_unit_of_ne hl] at hs⟩

theorem E_child_of_lim (m : ℕ) (i : U) {k : U} (hk : Lim k) :
    E m (child i k) = child i (E m k) := by
  cases k with
  | nil => exact hk.elim
  | child c' d =>
    cases d with
    | nil => exact absurd rfl hk.1
    | child _ _ => rfl
    | unit _ _ => rfl
  | unit _ _ => rfl

theorem E_unit_of_lim (m : ℕ) (i : U) {l : U} (hl : Lim l) :
    E m (unit i l) = unit i (E m l) := by
  cases l with
  | nil => exact hl.elim
  | child l' d =>
    cases d with
    | nil => exact absurd rfl hl.1
    | child _ _ => rfl
    | unit _ _ => rfl
  | unit _ _ => rfl

theorem t_rep (n : ℕ) (i c : U) : t (rep n i c) = t i + ω ^ t c * n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep, t, ih, Nat.cast_succ, mul_add_one, add_assoc]

theorem t_repUnit (n : ℕ) (i l : U) : t (repUnit n i l) = (J (t l))^[n] (t i) := by
  induction n with
  | zero => simp [repUnit]
  | succ n ih => rw [Function.iterate_succ_apply']; simp only [repUnit, t, ih]

/-- Ordinal fact for the `rep` case. -/
theorem rep_facts (b a : Ordinal.{0}) :
    (∀ n : ℕ, b + ω ^ a * (n : Ordinal) < b + ω ^ (a + 1)) ∧
      ⨆ m : ℕ, (b + ω ^ a * ((2 ^ (m + 1) : ℕ) : Ordinal)) = b + ω ^ (a + 1) := by
  have hlt : ∀ n : ℕ, b + ω ^ a * (n : Ordinal) < b + ω ^ (a + 1) := by
    intro n
    rw [← Order.succ_eq_add_one a, opow_succ]
    exact (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left (natCast_lt_omega0 n) (opow_pos a omega0_pos))
  refine ⟨hlt, le_antisymm (Ordinal.iSup_le fun m => (hlt _).le) ?_⟩
  rw [← Order.succ_eq_add_one a, opow_succ, ← iSup_mul_natCast, Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro n
  have hn : (n : Ordinal.{0}) ≤ ((2 ^ (n + 1) : ℕ) : Ordinal.{0}) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
  exact ((add_le_add_iff_left _).2 (mul_le_mul_right hn _)).trans
    (Ordinal.le_iSup (fun m : ℕ => b + ω ^ a * ((2 ^ (m + 1) : ℕ) : Ordinal)) n)

/-- The two facts behind Theorem J: along the fundamental sequence the valuation is
smaller, and its supremum over `m ≥ 1` is the valuation of the pattern. -/
theorem E_facts (x : U) : Lim x →
    (∀ m, t (E m x) < t x) ∧ ⨆ m : ℕ, t (E (m + 1) x) = t x := by
  induction x with
  | nil => intro h; exact h.elim
  | child i k _ ihk =>
    intro h
    rcases leaf_or_lim h.1 h.2 with ⟨c', rfl⟩ | hk
    · have e : ∀ m, t (E m (child i (child c' nil))) = t i + ω ^ t c' * ((2 ^ m : ℕ) : Ordinal) :=
        fun m => t_rep _ _ _
      have ho : t (child i (child c' nil)) = t i + ω ^ (t c' + 1) := by simp [t]
      obtain ⟨f1, f2⟩ := rep_facts (t i) (t c')
      refine ⟨fun m => by rw [e, ho]; exact f1 _, ?_⟩
      simp only [e]
      rw [ho]; exact f2
    · obtain ⟨h1, h2⟩ := ihk hk
      have e : ∀ m, t (E m (child i k)) = t i + ω ^ t (E m k) := fun m => by
        rw [E_child_of_lim m i hk]; rfl
      refine ⟨fun m => ?_, ?_⟩
      · rw [e]
        exact (add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right one_lt_omega0).2 (h1 m))
      · simp only [e]
        show _ = t i + ω ^ t k
        rw [← h2, (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
          (isNormal_add_right (t i)).map_iSup Ordinal.bddAbove_of_small]
  | unit i l _ ihl =>
    intro h
    rcases leaf_or_lim h.1 h.2 with ⟨l', rfl⟩ | hl
    · have e : ∀ m, t (E m (unit i (child l' nil))) = (J (t l'))^[2 ^ m] (t i) :=
        fun m => t_repUnit _ _ _
      have ho : t (unit i (child l' nil)) = J (t l' + 1) (t i) := by simp [t]
      refine ⟨fun m => by rw [e, ho]; exact J_iter_lt _ _ _, ?_⟩
      simp only [e]
      rw [ho]; exact J_add_one_pow _ _
    · obtain ⟨h1, h2⟩ := ihl hl
      have e : ∀ m, t (E m (unit i l)) = J (t (E m l)) (t i) := fun m => by
        rw [E_unit_of_lim m i hl]; rfl
      refine ⟨fun m => by rw [e]; exact J_strict _ (h1 m), ?_⟩
      simp only [e]
      exact J_iSup (t i) (fun m => t (E (m + 1) l)) (fun m => h1 _) h2

theorem t_M (x : U) : steps x ≠ 0 → t (M x) = t x := by
  induction x with
  | nil => intro h; exact absurd rfl h
  | child i k _ ihk =>
    intro h
    show t i + ω ^ t (M k) = t i + ω ^ t k
    rw [ihk h]
  | unit i l _ ihl =>
    intro h
    cases l with
    | nil =>
      show t i + ω ^ t i = J (t nil) (t i)
      rw [show t nil = 0 from rfl, J_zero]
    | child a b =>
      show J (t (M (child a b))) (t i) = J (t (child a b)) (t i)
      rw [ihl h]
    | unit a b =>
      show J (t (M (unit a b))) (t i) = J (t (unit a b)) (t i)
      rw [ihl h]

theorem steps_M (x : U) : steps x ≠ 0 → steps (M x) + 1 = steps x := by
  induction x with
  | nil => intro h; exact absurd rfl h
  | child i k _ ihk => intro h; exact ihk h
  | unit i l _ ihl =>
    intro h
    cases l with
    | nil => rfl
    | child a b =>
      have hM : M (child a b) ≠ nil := by simp [M]
      show steps (unit i (M (child a b))) + 1 = steps (child a b)
      rw [steps_unit_of_ne hM]; exact ihl h
    | unit a b =>
      have hM : M (unit a b) ≠ nil := by
        cases b <;> simp [M]
      show steps (unit i (M (unit a b))) + 1 = steps (unit a b)
      rw [steps_unit_of_ne hM]; exact ihl h

end U

open U

/-- Qi's rank (Definition 4.10) on unit forests. -/
inductive HasRankU : U → Ordinal.{0} → Prop
  | nil : HasRankU U.nil 0
  | succ {i : U} {α : Ordinal.{0}} : HasRankU i α → HasRankU (U.child i U.nil) (α + 1)
  | trans {x : U} {α : Ordinal.{0}} : steps x ≠ 0 → HasRankU (M x) α → HasRankU x α
  | lim {x : U} (hx : Lim x) (f : ℕ → Ordinal.{0}) :
      (∀ m, HasRankU (E (m + 1) x) (f m)) → HasRankU x (⨆ m, f m)

/-- **Theorem J** (LU-A-T7): every unit forest has rank its valuation. -/
theorem hasRankU_t : ∀ (α : Ordinal.{0}) (n : ℕ) (x : U), t x = α → steps x = n → HasRankU x (t x) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ihα =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro x hx hn
      by_cases hs : steps x = 0
      · cases x with
        | nil => simpa [t] using HasRankU.nil
        | child i k =>
          by_cases hk : k = U.nil
          · subst hk
            have hlt : t i < α := by rw [← hx]; simp [t]
            have := HasRankU.succ (ihα (t i) hlt _ i rfl rfl)
            simpa [t] using this
          · have hL : Lim (U.child i k) := ⟨hk, hs⟩
            obtain ⟨h1, h2⟩ := E_facts _ hL
            have key := HasRankU.lim hL (fun m => t (E (m + 1) (U.child i k)))
              (fun m => ihα _ (hx ▸ h1 (m + 1)) _ _ rfl rfl)
            rw [h2] at key
            exact key
        | unit i l =>
          by_cases hl : l = U.nil
          · subst hl; simp [steps] at hs
          · have hL : Lim (U.unit i l) := ⟨hl, by rwa [steps_unit_of_ne hl] at hs⟩
            obtain ⟨h1, h2⟩ := E_facts _ hL
            have key := HasRankU.lim hL (fun m => t (E (m + 1) (U.unit i l)))
              (fun m => ihα _ (hx ▸ h1 (m + 1)) _ _ rfl rfl)
            rw [h2] at key
            exact key
      · have h1 := t_M x hs
        have h2 := steps_M x hs
        have := ihn (steps (M x)) (by omega) (M x) (h1.trans hx) rfl
        rw [h1] at this
        exact HasRankU.trans hs this

theorem theorem_J (x : U) : HasRankU x (t x) := hasRankU_t _ _ x rfl rfl

/-- The rank of a unit forest is unique. -/
theorem hasRankU_unique {x : U} {α β : Ordinal.{0}} (h1 : HasRankU x α) (h2 : HasRankU x β) :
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

theorem hasRankU_iff (x : U) (α : Ordinal.{0}) : HasRankU x α ↔ α = t x :=
  ⟨fun h => hasRankU_unique h (theorem_J x), fun h => h ▸ theorem_J x⟩

/-! ### Qi's pattern `p_ep` -/

/-- `p_ep = N(0) N(3) C(3,4) N(5)`: a root, its child, a unit at the child with one limit
row. -/
def pEp : U := .child .nil (.child .nil (.unit .nil (.child .nil .nil)))

theorem g_iter_lt_eps : ∀ n : ℕ, (J 0)^[n] 0 < ε₀
  | 0 => epsilon_pos 0
  | n + 1 => by
    rw [Function.iterate_succ_apply', J_zero]
    have h := g_iter_lt_eps n
    have hp : IsPrincipal (· + ·) (ω ^ (ε₀ : Ordinal.{0})) := isPrincipal_add_omega0_opow _
    rw [omega0_opow_epsilon] at hp
    have h2 : ω ^ (J 0)^[n] 0 < ε₀ := by
      have := (opow_lt_opow_iff_right one_lt_omega0).2 h
      rwa [omega0_opow_epsilon] at this
    exact hp h h2

theorem tower_le_g_iter : ∀ n : ℕ, (fun a : Ordinal.{0} => ω ^ a)^[n] 0 ≤ (J 0)^[n] 0
  | 0 => le_refl _
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', J_zero]
    exact (opow_le_opow_right omega0_pos (tower_le_g_iter n)).trans le_add_self

/-- One unit with one limit row at an empty node gives `ε₀`. -/
theorem J_one_zero : J 1 0 = ε₀ := by
  have h : J 1 0 = ⨆ n : ℕ, (J 0)^[n] 0 := by
    have := J_add_one 0 0
    rwa [zero_add] at this
  rw [h]
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => (g_iter_lt_eps n).le
  · apply le_of_forall_lt
    intro o ho
    obtain ⟨n, hn⟩ := lt_epsilon_zero.1 ho
    exact lt_of_lt_of_le hn ((tower_le_g_iter n).trans (Ordinal.le_iSup (fun n : ℕ => (J 0)^[n] 0) n))

theorem t_pEp : t pEp = ε₀ := by
  have : t pEp = ω ^ ω ^ J 1 0 := by simp [pEp, t]
  rw [this, J_one_zero, omega0_opow_epsilon, omega0_opow_epsilon]

/-- **Theorem E** (LU-A-T6): `p_ep` has rank `ε₀`. -/
theorem rank_pEp : HasRankU pEp ε₀ := by
  rw [← t_pEp]; exact theorem_J pEp

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.theorem_J
#print axioms LogicUnity.TrackA.hasRankU_iff
#print axioms LogicUnity.TrackA.rank_pEp
