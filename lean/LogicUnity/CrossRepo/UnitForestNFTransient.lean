import LogicUnity.CrossRepo.UnitForestNF
import LogicUnity.CrossRepo.RnLimitIterationSource

/-!
# LogicUnity.CrossRepo.UnitForestNFTransient

Explicit normal forms of the transient descendants `U.E m (repeated 0 n)`
(Gemini memo 2026-12-15, Proposition 4.2) and the level-1 subgrammar `U1`
(Proposition 4.3).

**Correction.** Memo item 4.2(3) is false: for every `m`,
`evalU (U.E m (repeated 0 0)) = powIter (2 ^ m + 2) nil`, not
`powIter (2 ^ m + 1) nil` (`evalU_E_repeated_zero`,
`memo_4_2_3_false`).  The base `0` needs one extra `ω`-layer (`J 0 0 = 1 = ω ^ 0`),
whereas from `ε_k` the first empty unit only doubles (`J 0 ε_k = ε_k · 2`).
Item 4.2(4) is correct for all `m` (`evalU_E_repeated_succ`); the memo's value
`ω↑↑(2^m+1)` for 4.2(3) is right with the convention `ω↑↑1 = ω`, only its
normal-form exponent is off by one.
-/

namespace LogicUnity.CrossRepo.UnitForestNF

open Ordinal Order
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnLimitRowCode
open LogicUnity.CrossRepo.RnLimitIterationSource
open NF

/-- An `evalU` value is pinned by a normalized form with the right value. -/
theorem evalU_eq_of {u : U} {w : NF} (hw : Norm w) (h : val w = U.t u) : evalU u = w :=
  val_inj (norm_evalU u) hw (by rw [val_evalU, h])

/-- `k` as a normal form. -/
def natNF : ℕ → NF
  | 0 => .nil
  | k + 1 => .pow .nil (natNF k)

theorem natNF_spec : ∀ k : ℕ, Norm (natNF k) ∧ val (natNF k) = k ∧ hv (natNF k) ≤ 1
  | 0 => ⟨trivial, rfl, by simp [natNF, hv]⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := natNF_spec k
    refine ⟨⟨trivial, h1, by simpa [val] using h3, fun _ h => by cases h⟩, ?_, by simp [natNF, hv, val]⟩
    simp only [natNF, val, h2, opow_zero]
    rw [Nat.cast_succ]; exact (Nat.cast_add_one_comm (k : ℕ)).symm

/-- `r` further `ω`-layers. -/
def powIter : ℕ → NF → NF
  | 0, x => x
  | r + 1, x => .pow (powIter r x) .nil

theorem val_powIter_succ (r : ℕ) (x : NF) :
    val (powIter (r + 1) x) = ω ^ val (powIter r x) := by
  simp [powIter, val]

theorem pow_nil_ne_self (x : NF) : NF.pow x .nil ≠ x := by
  intro h
  have := congrArg sizeOf h
  rw [NF.pow.sizeOf_spec] at this
  omega

/-- A normalized exponent with normalized `ω`-power lies strictly below that power. -/
theorem val_lt_opow_val {x : NF} (hx : Norm x) (hp : Norm (.pow x .nil)) :
    val x < ω ^ val x := by
  rcases (right_le_opow (val x) one_lt_omega0).lt_or_eq with h | h
  · exact h
  · exfalso
    apply pow_nil_ne_self x
    exact val_inj hp hx (by show ω ^ val x + 0 = val x; rw [add_zero]; exact h.symm)

/-- Iterating `J 0` on a non-epsilon normal form adds `ω`-layers. -/
theorem iterate_J_zero (x : NF) (hx : Norm x) (hne : ∀ i, x ≠ .eps i .nil) :
    ∀ j : ℕ, (J 0)^[j] (val x) = val (powIter j x) ∧ Norm (powIter j x) ∧
      ∀ i, powIter j x ≠ .eps i .nil
  | 0 => ⟨rfl, hx, hne⟩
  | j + 1 => by
    obtain ⟨h1, h2, h3⟩ := iterate_J_zero x hx hne j
    have hp : Norm (.pow (powIter j x) .nil) := ⟨h2, trivial, by simp [hv], h3⟩
    refine ⟨?_, hp, fun _ h => by cases h⟩
    rw [Function.iterate_succ_apply', h1, J_zero, val_powIter_succ,
      add_omega0_opow (val_lt_opow_val h2 hp)]

theorem t_enclose (u : U) : U.t (enclose u) = ω ^ ω ^ U.t u := by
  simp [enclose, U.t]

theorem t_repUnit_one (k : ℕ) : U.t (U.repUnit (k + 1) .nil (leaves 1)) = ε_ (k : Ordinal) := by
  rw [U.t_repUnit, leaves_value, show U.t U.nil = 0 from rfl]
  simpa using J_one_iter_zero k

/-- `ε_k · 2` in normal form. -/
def epsTwo (k : ℕ) : NF := .eps (natNF k) (.eps (natNF k) .nil)

theorem epsTwo_spec (k : ℕ) : Norm (epsTwo k) ∧ val (epsTwo k) = J 0 (ε_ (k : Ordinal)) ∧
    ∀ i, epsTwo k ≠ .eps i .nil := by
  obtain ⟨h1, h2, _⟩ := natNF_spec k
  refine ⟨⟨h1, ⟨h1, trivial, by simp [hv]⟩, by simp [hv]⟩, ?_, fun i h => by cases h⟩
  simp [epsTwo, val, h2, J_zero]

/-- **Memo 4.2(1)**: `repeated 0 n` has normal form `ε_n`. -/
theorem evalU_repeated (n : ℕ) : evalU (repeated 0 n) = .eps (natNF n) .nil := by
  apply evalU_eq_of (w := .eps (natNF n) .nil) ⟨(natNF_spec n).1, trivial, by simp [hv]⟩
  rw [first_repeated_value]; simp [val, (natNF_spec n).2.1]

/-- **Memo 4.2(2)**: `source 1` has normal form `ε_ω`. -/
theorem evalU_source_one : evalU (source 1) = .eps (.pow one .nil) .nil := by
  apply evalU_eq_of (w := .eps (.pow one .nil) .nil) ⟨⟨norm_one, trivial, by simp [hv], fun _ h => by cases h⟩, trivial,
    by simp [hv]⟩
  rw [first_limitRow_value]; simp [val, val_one]

theorem E_repeated_zero_eq (n m : ℕ) :
    U.E m (repeated 0 n) = enclose (U.repUnit (2 ^ m) (U.repUnit n .nil (leaves 1)) .nil) := rfl

/-- **Memo 4.2(4)** (correct for all `m`). -/
theorem evalU_E_repeated_succ (k m : ℕ) :
    evalU (U.E m (repeated 0 (k + 1))) = powIter (2 ^ m + 1) (epsTwo k) := by
  obtain ⟨e1, e2, e3⟩ := epsTwo_spec k
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ m = j + 1 := ⟨2 ^ m - 1, by have := Nat.two_pow_pos m; omega⟩
  rw [E_repeated_zero_eq, hj]
  apply evalU_eq_of (iterate_J_zero _ e1 e3 (j + 1 + 1)).2.1
  rw [t_enclose, U.t_repUnit, t_repUnit_one, show U.t U.nil = 0 from rfl,
    Function.iterate_succ_apply, ← e2, (iterate_J_zero _ e1 e3 j).1,
    val_powIter_succ, val_powIter_succ]

/-- **Memo 4.2(3), corrected**: the exponent is `2 ^ m + 2`, for every `m`. -/
theorem evalU_E_repeated_zero (m : ℕ) :
    evalU (U.E m (repeated 0 0)) = powIter (2 ^ m + 2) .nil := by
  have hne : ∀ i, NF.nil ≠ .eps i .nil := fun _ h => by cases h
  rw [E_repeated_zero_eq]
  apply evalU_eq_of (iterate_J_zero .nil trivial hne (2 ^ m + 2)).2.1
  have := (iterate_J_zero .nil trivial hne (2 ^ m)).1
  simp only [val] at this
  rw [t_enclose, U.t_repUnit, show U.t (U.repUnit 0 .nil (leaves 1)) = 0 from rfl,
    show U.t U.nil = 0 from rfl, this, val_powIter_succ, val_powIter_succ]

theorem val_powIter_nil_strictMono : StrictMono (fun r => val (powIter r .nil)) := by
  apply strictMono_nat_of_lt_succ
  intro r
  obtain ⟨_, h2, h3⟩ := iterate_J_zero .nil trivial (fun _ h => by cases h) r
  have hp : Norm (.pow (powIter r .nil) .nil) := ⟨h2, trivial, by simp [hv], h3⟩
  show val (powIter r .nil) < val (powIter (r + 1) .nil)
  rw [val_powIter_succ]; exact val_lt_opow_val h2 hp

/-- **Memo 4.2(3) as stated is false**, for every `m` (in particular every `m ≥ 1`). -/
theorem memo_4_2_3_false (m : ℕ) :
    evalU (U.E m (repeated 0 0)) ≠ powIter (2 ^ m + 1) .nil := by
  rw [evalU_E_repeated_zero]
  intro h
  have := congrArg val h
  exact absurd this (val_powIter_nil_strictMono (show 2 ^ m + 1 < 2 ^ m + 2 by omega)).ne'

/-- **Memo 4.2(5)**: transient normalization of `U.E m (repeated 0 n)` keeps the
normal form at every step. -/
theorem evalU_E_repeated_M_iterate (n m j : ℕ) :
    evalU (U.M^[j] (U.E m (repeated 0 n))) = evalU (U.E m (repeated 0 n)) :=
  evalU_M_iterate _ j

/-! ### The level-1 subgrammar -/

/-- Every unit has limit forest `nil` or one leaf. -/
def U1 : U → Prop
  | .nil => True
  | .child i k => U1 i ∧ U1 k
  | .unit i l => U1 i ∧ (l = .nil ∨ l = .child .nil .nil)

theorem U1_rep (i c : U) (hi : U1 i) (hc : U1 c) : ∀ n, U1 (U.rep n i c)
  | 0 => hi
  | n + 1 => ⟨U1_rep i c hi hc n, hc⟩

theorem U1_repUnit (i : U) (hi : U1 i) : ∀ n, U1 (U.repUnit n i .nil)
  | 0 => hi
  | n + 1 => ⟨U1_repUnit i hi n, Or.inl rfl⟩

theorem U1_M : ∀ u : U, U1 u → U1 (U.M u)
  | .nil, _ => trivial
  | .child i k, h => ⟨h.1, U1_M k h.2⟩
  | .unit i .nil, h => ⟨h.1, h.1⟩
  | .unit i (.child a b), h => by
    rcases h.2 with h2 | h2
    · cases h2
    · cases h2; exact h
  | .unit i (.unit a b), h => by rcases h.2 with h2 | h2 <;> cases h2

theorem U1_E (m : ℕ) : ∀ u : U, U1 u → U1 (U.E m u)
  | .nil, _ => trivial
  | .child i .nil, h => h.1
  | .child i (.child c .nil), h => U1_rep i c h.1 h.2.1 _
  | .child i (.child c (.child a b)), h =>
    ⟨h.1, U1_E m (.child c (.child a b)) h.2⟩
  | .child i (.child c (.unit a b)), h =>
    ⟨h.1, U1_E m (.child c (.unit a b)) h.2⟩
  | .child i (.unit a b), h => ⟨h.1, U1_E m (.unit a b) h.2⟩
  | .unit i .nil, h => h
  | .unit i (.child l' d), h => by
    rcases h.2 with h2 | h2
    · cases h2
    · cases h2
      exact U1_repUnit i h.1 _
  | .unit i (.unit a b), h => by rcases h.2 with h2 | h2 <;> cases h2

theorem U1_del {i : U} (h : U1 (.child i .nil)) : U1 i := h.1

theorem U1_repeated (n : ℕ) : U1 (repeated 0 n) := by
  have hb : ∀ j, U1 (U.repUnit j .nil (leaves 1)) := by
    intro j
    induction j with
    | zero => trivial
    | succ j ih => exact ⟨ih, Or.inr rfl⟩
  exact ⟨trivial, trivial, hb (n + 1)⟩

theorem U1_E_source_one (m : ℕ) : U1 (U.E m (source 1)) := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, limitRow_E]; exact U1_repeated _

theorem eps_omega_eq_iSup : ε_ (ω : Ordinal.{0}) = ⨆ n : ℕ, ε_ (n : Ordinal.{0}) := by
  rw [← Ordinal.iSup_natCast]
  exact (isNormal_veblen 1).map_iSup Ordinal.bddAbove_of_small

theorem lt_eps_omega_iff (a : Ordinal.{0}) : a < ε_ ω ↔ ∃ n : ℕ, a < ε_ (n : Ordinal.{0}) := by
  rw [eps_omega_eq_iSup]
  exact Ordinal.lt_iSup_iff

/-- **Memo 4.3**: `U1` stays below `ε_ω`. -/
theorem U1_lt_eps_omega : ∀ u : U, U1 u → U.t u < ε_ (ω : Ordinal.{0})
  | .nil, _ => epsilon_pos _
  | .child i k, h => by
    have hp := isPrincipal_add_omega0_opow (ε_ (ω : Ordinal.{0}))
    rw [omega0_opow_epsilon] at hp
    have hk := (opow_lt_opow_iff_right one_lt_omega0).2 (U1_lt_eps_omega k h.2)
    rw [omega0_opow_epsilon] at hk
    exact hp (U1_lt_eps_omega i h.1) hk
  | .unit i l, h => by
    have hi := U1_lt_eps_omega i h.1
    rcases h.2 with rfl | rfl
    · show J 0 (U.t i) < _
      rw [J_zero]; exact add_opow_lt_eps hi
    · show J (U.t (.child .nil .nil)) (U.t i) < _
      have h1 : U.t (.child .nil .nil) = 1 := by simp [U.t]
      rw [h1, J_one_eq_eps_nextEps]
      obtain ⟨n, hn⟩ := (lt_eps_omega_iff _).1 hi
      have h2 : nextEps (U.t i) ≤ n := (lt_eps_iff_nextEps_le _ _).1 hn
      exact lt_of_le_of_lt (eps_mono h2)
        (veblen_lt_veblen_iff_right.2 (natCast_lt_omega0 n))

end LogicUnity.CrossRepo.UnitForestNF

#print axioms LogicUnity.CrossRepo.UnitForestNF.evalU_E_repeated_succ
#print axioms LogicUnity.CrossRepo.UnitForestNF.evalU_E_repeated_zero
#print axioms LogicUnity.CrossRepo.UnitForestNF.memo_4_2_3_false
#print axioms LogicUnity.CrossRepo.UnitForestNF.U1_E
#print axioms LogicUnity.CrossRepo.UnitForestNF.U1_lt_eps_omega
