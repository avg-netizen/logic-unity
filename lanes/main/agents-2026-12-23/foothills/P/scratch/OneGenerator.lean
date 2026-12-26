import Mathlib.SetTheory.Ordinal.Veblen
import LogicUnity.CrossRepo.RoadFoothillsParts

/-!
# One quantifier over common fixed points, with remainders

`mul_iff_one`: multiplication of natural numbers is defined by an existential statement followed by
a single universal quantifier, which runs through common fixed points only, as soon as the part of
`x` below a given power of `ω` may be used as a function. Compare
`RoadFoothillsCritical.critical`: with sums and the functions `veblen a` alone, any number of such
quantifiers sees only boundedly much.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsOneGenerator

open Ordinal RoadFoothillsParts

/-! ### Sums with finitely many descending exponents -/

/-- `ω ^ f k + … + ω ^ f 1 + ω ^ f 0`. -/
noncomputable def chain (f : ℕ → Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => ω ^ f 0
  | k + 1 => ω ^ f (k + 1) + chain f k

section
variable {f : ℕ → Ordinal.{0}} (hf : StrictMono f)

theorem chain_pos (k : ℕ) : 0 < chain f k := by
  cases k with
  | zero => exact opow_pos _ omega0_pos
  | succ k => exact (opow_pos _ omega0_pos).trans_le (le_add_of_nonneg_right zero_le)

include hf

theorem chain_lt (k : ℕ) : ∀ {e : Ordinal.{0}}, f k < e → chain f k < ω ^ e := by
  induction k with
  | zero => exact fun h => (opow_lt_opow_iff_right one_lt_omega0).2 h
  | succ k ih =>
    intro e h
    exact isPrincipal_add_omega0_opow e ((opow_lt_opow_iff_right one_lt_omega0).2 h)
      (ih ((hf (Nat.lt_succ_self k)).trans h))

theorem log_chain (k : ℕ) : log ω (chain f k) = f k := by
  apply le_antisymm
  · rw [← Order.lt_succ_iff]
    exact (lt_opow_iff_log_lt one_lt_omega0 (chain_pos k).ne').1
      (chain_lt hf k (Order.lt_succ _))
  · refine (opow_le_iff_le_log one_lt_omega0 (chain_pos k).ne').1 ?_
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_add_of_nonneg_right zero_le

theorem chain_mod (i : ℕ) {e : Ordinal.{0}} (h : f i < e) (h' : e ≤ f (i + 1)) :
    ∀ d, chain f (i + d) % ω ^ e = chain f i := by
  intro d
  induction d with
  | zero => exact mod_eq_of_lt (chain_lt hf i h)
  | succ d ih =>
    have h1 : e ≤ f (i + d + 1) := h'.trans (hf.monotone (by omega))
    change (ω ^ f (i + d + 1) + chain f (i + d)) % ω ^ e = _
    have h2 : ω ^ f (i + d + 1) = ω ^ e * ω ^ (f (i + d + 1) - e) := by
      rw [← opow_add, Ordinal.add_sub_cancel_of_le h1]
    rw [h2, mul_add_mod_self, ih]

theorem chain_mod_self (i : ℕ) {e : Ordinal.{0}} (h : f i < e) : chain f i % ω ^ e = chain f i :=
  mod_eq_of_lt (chain_lt hf i h)

end

/-! ### The common fixed points -/

section
variable {m : Ordinal.{0}} (hm : 0 < m)

/-- The first common fixed points. -/
noncomputable def at' (m : Ordinal.{0}) (i : ℕ) : Ordinal.{0} := veblen m i

theorem at_strictMono : StrictMono (at' m) := fun i j h =>
  veblen_right_strictMono m (by exact_mod_cast h)

include hm

theorem atom_iff {w : Ordinal.{0}} : Atom m w ↔ ∃ j, w = veblen m j := by
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨j, hj⟩ := (mem_range_veblen hm.ne').2 h
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨?_, fun a ha => veblen_veblen_of_lt ha j⟩
    obtain ⟨i, hi⟩ := veblen_mem_range_opow m j
    rw [← hi]
    exact (opow_pos _ omega0_pos).ne'

theorem at_atom (i : ℕ) : Atom m (at' m i) := (atom_iff hm).2 ⟨i, rfl⟩

theorem atom_opow_eq {w : Ordinal.{0}} (h : Atom m w) : ω ^ w = w := by
  have := h.2 0 hm
  rwa [veblen_zero_apply] at this

theorem at_zero_le {w : Ordinal.{0}} (h : Atom m w) : at' m 0 ≤ w := by
  obtain ⟨j, rfl⟩ := (atom_iff hm).1 h
  exact (veblen_right_strictMono m).monotone (by simp)

theorem next_le {w : Ordinal.{0}} (h : Atom m w) {i : ℕ} (hi : at' m i < w) :
    at' m (i + 1) ≤ w := by
  obtain ⟨j, rfl⟩ := (atom_iff hm).1 h
  have h1 := (veblen_right_strictMono m).lt_iff_lt.1 hi
  refine (veblen_right_strictMono m).monotone ?_
  push_cast
  exact Order.add_one_le_of_lt h1

theorem add_lt_next {i : ℕ} {x : Ordinal.{0}} (hx : x < at' m (i + 1)) :
    at' m i + x < at' m (i + 1) := by
  have h := atom_opow_eq hm (at_atom hm (i + 1))
  rw [← h] at hx ⊢
  refine isPrincipal_add_omega0_opow _ ?_ hx
  rw [h]
  exact at_strictMono (Nat.lt_succ_self i)

theorem omega_lt_at (i : ℕ) : ω < at' m i := by
  have h := atom_opow_eq hm (at_atom hm i)
  have h0 := (at_atom hm i).1
  have h1 : (1 : Ordinal.{0}) < at' m i := by
    rcases lt_or_ge 1 (at' m i) with g | g
    · exact g
    · have g1 : at' m i = 1 := le_antisymm g (Order.one_le_iff_ne_zero.2 h0)
      rw [g1, opow_one] at h
      exact absurd h one_lt_omega0.ne'
  calc ω = ω ^ (1 : Ordinal.{0}) := (opow_one _).symm
    _ < ω ^ at' m i := (opow_lt_opow_iff_right one_lt_omega0).2 h1
    _ = at' m i := h

theorem tail_eq (i k : ℕ) : (at' m i + (k : Ordinal.{0})) % ω = k := by
  have h : ω ∣ at' m i := by
    have h1 := opow_dvd_opow ω (Order.one_le_iff_ne_zero.2 (at_atom hm i).1)
    rwa [opow_one, atom_opow_eq hm (at_atom hm i)] at h1
  obtain ⟨c, hc⟩ := h
  rw [hc, mul_add_mod_self, mod_eq_of_lt (natCast_lt_omega0 _)]

omit hm in
/-- `x` and `z` hold a row over the common fixed points up to `a`: `z` is the sum of these points,
and the exponents of `x` are `w + c`, where `c` begins with `0` and grows by `n` from one point to
the next. One quantifier, over common fixed points. -/
def Row (m : Ordinal.{0}) (n : ℕ) (a x z : Ordinal.{0}) : Prop :=
  Atom m a ∧ log ω (x % ω ^ (at' m 0 + ω)) = at' m 0 ∧
    ∀ w, Atom m w → w ≤ a →
      log ω (z % ω ^ (w + 1)) = w ∧
      (at' m 0 < w → Atom m (log ω (z % w)) ∧ log ω (z % w) ≤ log ω (x % w) ∧
        log ω (x % w) < log ω (z % w) + ω ∧
        log ω (x % ω ^ (w + ω)) = w + log ω (x % w) % ω + n)

omit hm in
theorem log_mono_mod {z e e' : Ordinal.{0}} (h : e ≤ e') :
    log ω (z % ω ^ e) ≤ log ω (z % ω ^ e') := by
  apply log_mono_right
  have h1 : ω ^ e ∣ ω ^ e' := opow_dvd_opow ω h
  rw [← mod_mod_of_dvd z h1]
  exact mod_le _ _

theorem row_aux {n : ℕ} {a x z : Ordinal.{0}} (h : Row m n a x z) :
    ∀ i : ℕ, at' m i ≤ a → log ω (x % ω ^ (at' m i + ω)) = at' m i + ((i * n : ℕ) : Ordinal.{0}) := by
  obtain ⟨ha, h0, hall⟩ := h
  intro i
  induction i with
  | zero => intro _; rw [h0]; simp
  | succ i ih =>
    intro hi
    have lt := at_strictMono (m := m) (Nat.lt_succ_self i)
    have ih := ih (lt.le.trans hi)
    have hw := at_atom hm (i + 1)
    have he := atom_opow_eq hm hw
    obtain ⟨_, h2⟩ := hall _ hw hi
    obtain ⟨g1, g2, g3, g4⟩ := h2 (lt_of_le_of_lt (at_strictMono.monotone (Nat.zero_le i)) lt)
    -- the first exponent of `z` below the point is the point before
    have hle : at' m i + ω ≤ at' m (i + 1) := (add_lt_next hm (omega_lt_at hm (i + 1))).le
    have e1 : log ω (z % at' m (i + 1)) = at' m i := by
      apply le_antisymm
      · by_contra hc
        have h3 := next_le hm g1 (not_le.1 hc)
        have h4 : z % at' m (i + 1) ≠ 0 := by
          intro h5; rw [h5, log_zero_right] at g1; exact g1.1 rfl
        have h5 := (opow_le_opow_right omega0_pos h3).trans (opow_log_le_self ω h4)
        rw [he] at h5
        exact absurd (mod_lt z hw.1) (not_lt.2 h5)
      · have h3 := (hall _ (at_atom hm i) (lt.le.trans hi)).1
        have h4 : at' m i + 1 ≤ at' m (i + 1) := Order.add_one_le_of_lt lt
        have h5 := log_mono_mod (z := z) h4
        rwa [h3, he] at h5
    rw [e1] at g2 g3
    have h6 : x % at' m (i + 1) = x % ω ^ (at' m i + ω) := by
      have h7 : x % at' m (i + 1) < ω ^ (at' m i + ω) := by
        by_cases h8 : x % at' m (i + 1) = 0
        · rw [h8]; exact opow_pos _ omega0_pos
        · exact (lt_opow_iff_log_lt one_lt_omega0 h8).2 g3
      rw [← mod_eq_of_lt h7]
      refine mod_mod_of_dvd x ?_
      conv_rhs => rw [← he]
      exact opow_dvd_opow ω hle
    rw [g4, h6, ih]
    rw [tail_eq hm, add_assoc, ← Nat.cast_add, Nat.succ_mul]

/-- A row is finite. -/
theorem row_finite {n : ℕ} {a x z : Ordinal.{0}} (h : Row m n a x z) : ∃ L : ℕ, a = at' m L := by
  by_contra hc
  obtain ⟨ha, _, hall⟩ := h
  obtain ⟨j, rfl⟩ := (atom_iff hm).1 ha
  have hj : ω ≤ j := by
    by_contra h1
    obtain ⟨L, rfl⟩ := lt_omega0.1 (not_le.1 h1)
    exact hc ⟨L, rfl⟩
  have hw : Atom m (veblen m ω) := (atom_iff hm).2 ⟨_, rfl⟩
  have he := atom_opow_eq hm hw
  have hlt : ∀ i : ℕ, at' m i < veblen m ω := fun i =>
    veblen_right_strictMono m (natCast_lt_omega0 i)
  have hle : veblen m ω ≤ veblen m j := (veblen_right_strictMono m).monotone hj
  obtain ⟨g1, _⟩ := (hall _ hw hle).2 (hlt 0)
  have h4 : z % veblen m ω ≠ 0 := by
    intro h5; rw [h5, log_zero_right] at g1; exact g1.1 rfl
  obtain ⟨k, hk⟩ := (atom_iff hm).1 g1
  have h5 : veblen m k < veblen m ω := by
    rw [← hk]
    refine (opow_lt_opow_iff_right one_lt_omega0).1 ((opow_log_le_self ω h4).trans_lt ?_)
    rw [he]; exact mod_lt z hw.1
  obtain ⟨i, rfl⟩ := lt_omega0.1 ((veblen_right_strictMono m).lt_iff_lt.1 h5)
  have h6 := (hall _ (at_atom hm (i + 1)) ((hlt _).le.trans hle)).1
  have h7 := log_mono_mod (z := z) (Order.add_one_le_of_lt (hlt (i + 1)))
  rw [h6, he, hk] at h7
  exact absurd (at_strictMono (m := m) (Nat.lt_succ_self i)) (not_lt.2 h7)

theorem exists_row (L : ℕ) : ∃ z, ∀ n : ℕ, ∃ x, Row m n (at' m L) x z := by
  refine ⟨chain (at' m) L, fun n => ?_⟩
  set f : ℕ → Ordinal.{0} := fun i => at' m i + ((i * n : ℕ) : Ordinal.{0}) with hfdef
  have small : ∀ (i : ℕ) (k : ℕ), at' m i + (k : Ordinal.{0}) < at' m i + ω := fun i k =>
    (add_lt_add_iff_left _).2 (natCast_lt_omega0 k)
  have hnext : ∀ i, at' m i + ω ≤ at' m (i + 1) := fun i =>
    (add_lt_next hm (omega_lt_at hm (i + 1))).le
  have hf : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    exact ((small i _).trans_le (hnext i)).trans_le (le_add_of_nonneg_right zero_le)
  have hg : StrictMono (at' m) := at_strictMono
  have hlow : ∀ i, at' m i ≤ f i := fun i => le_add_of_nonneg_right zero_le
  -- the row below a point
  have rx : ∀ i, i ≤ L → chain f L % ω ^ (at' m i + ω) = chain f i := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact chain_mod hf i (small i _) ((hnext i).trans (hlow _)) d
  have rx' : ∀ i, i + 1 ≤ L → chain f L % at' m (i + 1) = chain f i := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le hi)
    have := chain_mod hf i (e := at' m (i + 1)) ((small i _).trans_le (hnext i)) (hlow _) d
    rwa [atom_opow_eq hm (at_atom hm (i + 1))] at this
  have rz : ∀ i, i ≤ L → chain (at' m) L % ω ^ (at' m i + 1) = chain (at' m) i := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact chain_mod hg i (lt_add_one _) (Order.add_one_le_of_lt (hg (Nat.lt_succ_self i))) d
  have rz' : ∀ i, i + 1 ≤ L → chain (at' m) L % at' m (i + 1) = chain (at' m) i := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le hi)
    have := chain_mod hg i (e := at' m (i + 1)) (hg (Nat.lt_succ_self i)) le_rfl d
    rwa [atom_opow_eq hm (at_atom hm (i + 1))] at this
  refine ⟨chain f L, at_atom hm L, ?_, fun w hw hwL => ?_⟩
  · rw [rx 0 (Nat.zero_le _), log_chain hf, hfdef]; simp
  · obtain ⟨j, rfl⟩ := (atom_iff hm).1 hw
    have hj : j ≤ (L : Ordinal.{0}) := (veblen_right_strictMono m).le_iff_le.1 hwL
    obtain ⟨i, rfl⟩ := lt_omega0.1 (hj.trans_lt (natCast_lt_omega0 L))
    have hi : i ≤ L := by exact_mod_cast hj
    change log ω (chain (at' m) L % ω ^ (at' m i + 1)) = at' m i ∧ (at' m 0 < at' m i →
      Atom m (log ω (chain (at' m) L % at' m i)) ∧
        log ω (chain (at' m) L % at' m i) ≤ log ω (chain f L % at' m i) ∧
        log ω (chain f L % at' m i) < log ω (chain (at' m) L % at' m i) + ω ∧
        log ω (chain f L % ω ^ (at' m i + ω)) = at' m i + log ω (chain f L % at' m i) % ω + n)
    refine ⟨by rw [rz i hi, log_chain hg], fun h0 => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := Nat.exists_eq_succ_of_ne_zero (by
      rintro rfl; exact lt_irrefl _ h0)
    rw [rz' i hi, rx' i hi, rx _ hi, log_chain hg, log_chain hf, log_chain hf]
    refine ⟨at_atom hm i, hlow i, small i _, ?_⟩
    have h8 : f i % ω = ((i * n : ℕ) : Ordinal.{0}) := tail_eq hm i _
    rw [h8, add_assoc, ← Nat.cast_add]
    simp only [hfdef, Nat.succ_mul]

/-- **One quantifier over common fixed points defines multiplication**, once the part of a point
below a power of `ω` may be used. Both rows can be said with the same quantifier. -/
theorem mul_iff_one (k n l : ℕ) : k = l * n ↔ ∃ a x x' z, Row m n a x z ∧ Row m 1 a x' z ∧
    log ω (x % ω ^ (a + ω)) = a + k ∧ log ω (x' % ω ^ (a + ω)) = a + l := by
  constructor
  · rintro rfl
    obtain ⟨z, hz⟩ := exists_row hm l
    obtain ⟨x, hx⟩ := hz n
    obtain ⟨x', hx'⟩ := hz 1
    exact ⟨at' m l, x, x', z, hx, hx', row_aux hm hx l le_rfl,
      by rw [row_aux hm hx' l le_rfl, Nat.mul_one]⟩
  · rintro ⟨a, x, x', z, h, h', e, e'⟩
    obtain ⟨L, rfl⟩ := row_finite hm h
    rw [row_aux hm h L le_rfl, add_right_inj] at e
    rw [row_aux hm h' L le_rfl, add_right_inj, Nat.mul_one] at e'
    have e1 : L * n = k := by exact_mod_cast e
    have e2 : L = l := by exact_mod_cast e'
    rw [← e1, e2]

end

end LogicUnity.CrossRepo.RoadFoothillsOneGenerator

#print axioms LogicUnity.CrossRepo.RoadFoothillsOneGenerator.mul_iff_one
