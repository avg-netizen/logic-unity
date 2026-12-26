import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Tactic.Linarith

/-!
# Term maps on ordinals

`T A` replaces `ω ^ e` by `A e` in every Cantor normal form. Two conditions on `A` make it
keep order and sums. Three uses: the unit theorem for sets of ordinals closed under sums, in
both directions, and copies of all nonzero ordinals below `ε₀` in every set closed under sums
and `x ↦ ω ^ x`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsTerms

open Ordinal

/-- `ω ^ e₁ * c₁ + ⋯` goes to `A e₁ * c₁ + ⋯`. -/
noncomputable def T (A : Ordinal.{0} → Ordinal.{0}) (x : Ordinal.{0}) : Ordinal.{0} :=
  (CNF ω x).foldr (fun p r => A p.1 * p.2 + r) 0

/-- Exponents in `E`, coefficients below `N`. -/
def P (E : Set Ordinal.{0}) (N : Ordinal.{0}) (x : Ordinal.{0}) : Prop :=
  ∀ p ∈ CNF ω x, p.1 ∈ E ∧ p.2 < N

theorem form {x : Ordinal.{0}} (hx : x ≠ 0) :
    ∃ (e : Ordinal.{0}) (c : ℕ) (r : Ordinal.{0}), 0 < c ∧ r < ω ^ e ∧ x = ω ^ e * c + r ∧
      e = log ω x := by
  obtain ⟨c, hc⟩ := lt_omega0.1 (div_opow_log_lt x one_lt_omega0)
  have h1 := div_opow_log_pos ω hx
  rw [hc] at h1
  exact ⟨log ω x, c, x % ω ^ log ω x, by exact_mod_cast h1,
    mod_lt _ (opow_ne_zero _ omega0_ne_zero), by rw [← hc, div_add_mod], rfl⟩

theorem cnf_form {e : Ordinal.{0}} {c : ℕ} {r : Ordinal.{0}} (hc : 0 < c) (hr : r < ω ^ e) :
    CNF ω (ω ^ e * c + r) = (e, (c : Ordinal.{0})) :: CNF ω r :=
  CNF.opow_mul_add one_lt_omega0 (by exact_mod_cast hc.ne') (natCast_lt_omega0 c) hr

theorem T_zero (A : Ordinal.{0} → Ordinal.{0}) : T A 0 = 0 := by simp [T]

theorem T_form (A : Ordinal.{0} → Ordinal.{0}) {e : Ordinal.{0}} {c : ℕ} {r : Ordinal.{0}}
    (hc : 0 < c) (hr : r < ω ^ e) : T A (ω ^ e * c + r) = A e * c + T A r := by
  unfold T; rw [cnf_form hc hr]; rfl

theorem P_form {E : Set Ordinal.{0}} {N e : Ordinal.{0}} {c : ℕ} {r : Ordinal.{0}}
    (hc : 0 < c) (hr : r < ω ^ e) :
    P E N (ω ^ e * c + r) ↔ (e ∈ E ∧ (c : Ordinal.{0}) < N) ∧ P E N r := by
  unfold P; rw [cnf_form hc hr]; simp

theorem log_form {e : Ordinal.{0}} {c : ℕ} {r : Ordinal.{0}} (hc : 0 < c) (hr : r < ω ^ e) :
    log ω (ω ^ e * c + r) = e := by
  rw [log_opow_mul_add one_lt_omega0 (by exact_mod_cast hc.ne') hr,
    log_eq_zero (natCast_lt_omega0 c), add_zero]

theorem rest_lt {e : Ordinal.{0}} {c : ℕ} {r : Ordinal.{0}} (hc : 0 < c) (hr : r < ω ^ e) :
    r < ω ^ e * c + r := by
  refine hr.trans_le (le_trans ?_ (le_add_of_nonneg_right zero_le))
  have h : ((1 : ℕ) : Ordinal.{0}) ≤ c := Nat.cast_le.2 hc
  calc ω ^ e = ω ^ e * ((1 : ℕ) : Ordinal.{0}) := by simp
    _ ≤ _ := mul_le_mul_right h _

theorem cast_succ (c : ℕ) : ((c + 1 : ℕ) : Ordinal.{0}) = c + 1 := by push_cast; rfl

section
variable {A : Ordinal.{0} → Ordinal.{0}} {E : Set Ordinal.{0}} {N : Ordinal.{0}}

/-- The first condition: `A a` times an allowed coefficient plus one is at most `A e`. -/
def Steep (A : Ordinal.{0} → Ordinal.{0}) (E : Set Ordinal.{0}) (N : Ordinal.{0}) : Prop :=
  (∀ e ∈ E, 0 < A e) ∧
    ∀ a ∈ E, ∀ e ∈ E, a < e → ∀ n : ℕ, (n : Ordinal.{0}) < N → A a * ((n + 1 : ℕ) : Ordinal.{0}) ≤ A e

theorem T_bound (h : Steep A E N) {e : Ordinal.{0}} (he : e ∈ E) (x : Ordinal.{0})
    (hx : P E N x) (hlt : x < ω ^ e) : T A x < A e := by
  induction x using WellFoundedLT.induction generalizing e with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · rw [T_zero]; exact h.1 e he
    · obtain ⟨a, c, r, hc, hr, hxe, ha⟩ := form h0
      have hae : a < e := by rw [ha]; exact (lt_opow_iff_log_lt one_lt_omega0 h0).1 hlt
      rw [hxe] at hx
      obtain ⟨⟨haE, hcN⟩, hrP⟩ := (P_form hc hr).1 hx
      have h1 := ih r (by rw [hxe]; exact rest_lt hc hr) haE hrP hr
      rw [hxe, T_form A hc hr]
      refine lt_of_lt_of_le ?_ (h.2 a haE e he hae c hcN)
      rw [cast_succ, mul_add, mul_one]
      exact (add_lt_add_iff_left _).2 h1

theorem T_lt_next (h : Steep A E N) {e r : Ordinal.{0}} {c : ℕ} (he : e ∈ E)
    (hr : r < ω ^ e) (hrP : P E N r) : A e * c + T A r < A e * ((c + 1 : ℕ) : Ordinal.{0}) := by
  rw [cast_succ, mul_add, mul_one]
  exact (add_lt_add_iff_left _).2 (T_bound h he r hrP hr)

/-- Order is kept. -/
theorem T_lt (h : Steep A E N) {x y : Ordinal.{0}} (hx : P E N x) (hy : P E N y) (hxy : x < y) :
    T A x < T A y := by
  induction x using WellFoundedLT.induction generalizing y with
  | ind x ih =>
    have hy0 : y ≠ 0 := (lt_of_le_of_lt zero_le hxy).ne'
    obtain ⟨e', c', r', hc', hr', hye, he'⟩ := form hy0
    have hy' := hy
    rw [hye] at hy'
    obtain ⟨⟨heE', hcN'⟩, hrP'⟩ := (P_form hc' hr').1 hy'
    have hge : ∀ n : ℕ, n ≤ c' → A e' * n ≤ T A y := fun n hn => by
      rw [hye, T_form A hc' hr']
      exact (mul_le_mul_right (Nat.cast_le.2 hn) _).trans (le_add_of_nonneg_right zero_le)
    rcases lt_or_ge x (ω ^ e') with h1 | h1
    · have := hge 1 hc'
      rw [Nat.cast_one, mul_one] at this
      exact (T_bound h heE' x hx h1).trans_le this
    · have hx0 : x ≠ 0 := (lt_of_lt_of_le (opow_pos _ omega0_pos) h1).ne'
      obtain ⟨e, c, r, hc, hr, hxe, he⟩ := form hx0
      have hee : e = e' := by
        refine le_antisymm ?_ ?_
        · rw [he, he']; exact log_mono_right _ hxy.le
        · rw [he]; exact le_log_of_opow_le one_lt_omega0 h1
      subst hee
      have hx' := hx
      rw [hxe] at hx'
      obtain ⟨-, hrP⟩ := (P_form hc hr).1 hx'
      have hcc : c ≤ c' := by
        by_contra hcc
        have h2 : y < x := by
          rw [hye, hxe]
          refine lt_of_lt_of_le (b := ω ^ e * ((c' + 1 : ℕ) : Ordinal.{0})) ?_ ?_
          · rw [cast_succ, mul_add, mul_one]; exact (add_lt_add_iff_left _).2 hr'
          · exact (mul_le_mul_right (Nat.cast_le.2 (not_le.1 hcc)) _).trans
              (le_add_of_nonneg_right zero_le)
        exact absurd hxy h2.not_gt
      rcases hcc.lt_or_eq with h2 | rfl
      · rw [hxe, T_form A hc hr]
        exact (T_lt_next h heE' hr hrP).trans_le (hge (c + 1) h2)
      · have h3 : r < r' := by
          rw [hxe, hye] at hxy; exact (add_lt_add_iff_left _).1 hxy
        rw [hxe, hye, T_form A hc hr, T_form A hc hr']
        exact (add_lt_add_iff_left _).2
          (ih r (by rw [hxe]; exact rest_lt hc hr) hrP hrP' h3)

theorem T_absorb {d : Ordinal.{0}} (h : ∀ a ∈ E, a < d → ∀ n : ℕ, A a * n + A d = A d)
    (x : Ordinal.{0}) (hx : P E N x) (hlt : x < ω ^ d) : T A x + A d = A d := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · rw [T_zero, zero_add]
    · obtain ⟨a, c, r, hc, hr, hxe, ha⟩ := form h0
      have had : a < d := by rw [ha]; exact (lt_opow_iff_log_lt one_lt_omega0 h0).1 hlt
      rw [hxe] at hx
      obtain ⟨⟨haE, -⟩, hrP⟩ := (P_form hc hr).1 hx
      have h2 : r < x := by rw [hxe]; exact rest_lt hc hr
      rw [hxe, T_form A hc hr, add_assoc, ih r h2 hrP (h2.trans hlt), h a haE had c]

/-- Sums are kept when `A` of the degree of the second summand absorbs the smaller ones. -/
theorem T_add {x y : Ordinal.{0}} (hy : y ≠ 0) (hx : P E N x)
    (h : ∀ a ∈ E, a < log ω y → ∀ n : ℕ, A a * n + A (log ω y) = A (log ω y)) :
    T A (x + y) = T A x + T A y := by
  obtain ⟨d, c', r', hc', hr', hye, hd⟩ := form hy
  rw [← hd] at h
  have hsplit : T A y = A d + (A d * ((c' - 1 : ℕ) : Ordinal.{0}) + T A r') := by
    obtain ⟨m, rfl⟩ : ∃ m, c' = m + 1 := ⟨c' - 1, by omega⟩
    rw [hye, T_form A hc' hr', ← add_assoc]
    congr 1
    have : ((m + 1 : ℕ) : Ordinal.{0}) = 1 + m := by rw [add_comm m 1]; push_cast; rfl
    rw [this, mul_add, mul_one, Nat.add_sub_cancel]
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · rw [T_zero, zero_add, zero_add]
    · obtain ⟨a, c, r, hc, hr, hxe, ha⟩ := form h0
      have hx' := hx
      rw [hxe] at hx'
      obtain ⟨⟨haE, -⟩, hrP⟩ := (P_form hc hr).1 hx'
      have hle : ω ^ d ≤ y := by rw [hd]; exact opow_log_le_self _ hy
      rcases lt_trichotomy a d with had | had | had
      · have hxd : x < ω ^ d := by
          rw [lt_opow_iff_log_lt one_lt_omega0 h0, ← ha]; exact had
        rw [add_of_omega0_opow_le hxd hle, hsplit, ← add_assoc (T A x) (A d),
          T_absorb h x hx hxd]
      · subst had
        have e1 : x + y = ω ^ a * ((c + c' : ℕ) : Ordinal.{0}) + r' := by
          have hle' : ω ^ a ≤ ω ^ a * c' + r' := hye ▸ hle
          rw [hxe, hye, add_assoc, add_of_omega0_opow_le hr hle', ← add_assoc, ← mul_add,
            ← Nat.cast_add]
        rw [e1, T_form A (by omega) hr', hxe, T_form A hc hr, add_assoc, hsplit,
          ← add_assoc (T A r), T_absorb h r hrP hr, ← hsplit, hye, T_form A hc' hr',
          ← add_assoc, ← mul_add, ← Nat.cast_add]
      · have hya : y < ω ^ a := by
          rw [lt_opow_iff_log_lt one_lt_omega0 hy, ← hd]; exact had
        have hs : r + y < ω ^ a := isPrincipal_add_omega0_opow a hr hya
        have e1 : x + y = ω ^ a * c + (r + y) := by rw [hxe, add_assoc]
        rw [e1, T_form A hc hs, ih r (by rw [hxe]; exact rest_lt hc hr) hrP, hxe,
          T_form A hc hr, add_assoc]

end

/-! ### The unit theorem, first direction -/

theorem finite_mul_absorb {a b : Ordinal.{0}} (ha : a ≠ 0) (h : log ω a < log ω b) (n : ℕ) :
    a * n + b = b := by
  have hb : b ≠ 0 := by rintro rfl; rw [log_zero_right] at h; exact absurd h not_lt_zero
  refine add_of_omega0_opow_le (b := log ω b) ?_ (opow_log_le_self _ hb)
  have h1 : a < ω ^ log ω b := (lt_opow_iff_log_lt one_lt_omega0 ha).2 h
  induction n with
  | zero => simpa using opow_pos _ omega0_pos
  | succ n ih => rw [cast_succ, mul_add, mul_one]; exact isPrincipal_add_omega0_opow _ ih h1

/-- If a set of ordinals closed under sums has nonzero members `t 0, t 1, …, t (k - 1)` of
increasing degrees, it contains a copy of `ω ^ k` with order and sums. -/
theorem unit_up (M : AddSubmonoid Ordinal.{0}) (k : ℕ) (t : ℕ → Ordinal.{0})
    (ht : ∀ i < k, t i ∈ M ∧ t i ≠ 0) (hl : ∀ i j, i < j → j < k → log ω (t i) < log ω (t j)) :
    ∃ f : Ordinal.{0} → Ordinal.{0}, ∀ x < ω ^ (k : Ordinal.{0}), f x ∈ M ∧
      ∀ y < ω ^ (k : Ordinal.{0}), (x < y → f x < f y) ∧ f (x + y) = f x + f y := by
  let A : Ordinal.{0} → Ordinal.{0} := Function.extend (Nat.cast : ℕ → Ordinal.{0}) t 0
  have hA : ∀ i : ℕ, A i = t i := fun i => Nat.cast_injective.extend_apply t 0 i
  let E : Set Ordinal.{0} := {e | ∃ i < k, e = (i : ℕ)}
  have hE : ∀ e < (k : Ordinal.{0}), e ∈ E := fun e he => by
    obtain ⟨i, rfl⟩ := lt_omega0.1 (he.trans (natCast_lt_omega0 k))
    exact ⟨i, by exact_mod_cast he, rfl⟩
  have hP : ∀ x < ω ^ (k : Ordinal.{0}), P E ω x := fun x hx p hp => by
    refine ⟨hE _ ?_, CNF.snd_lt one_lt_omega0 hp⟩
    have h0 : x ≠ 0 := by rintro rfl; simp at hp
    exact (CNF.fst_le_log hp).trans_lt ((lt_opow_iff_log_lt one_lt_omega0 h0).1 hx)
  have habs : ∀ a ∈ E, ∀ e ∈ E, a < e → ∀ n : ℕ, A a * n + A e = A e := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij n
    rw [hA, hA]
    exact finite_mul_absorb (ht i hi).2 (hl i j (by exact_mod_cast hij) hj) n
  have hS : Steep A E ω := by
    constructor
    · rintro _ ⟨i, hi, rfl⟩; rw [hA]; exact pos_iff_ne_zero.2 (ht i hi).2
    · intro a ha e he hae n _
      rw [← habs a ha e he hae (n + 1)]
      exact le_add_of_nonneg_right zero_le
  refine ⟨T A, fun x hx => ⟨?_, fun y hy => ⟨T_lt hS (hP x hx) (hP y hy), ?_⟩⟩⟩
  · have hmul : ∀ a ∈ M, ∀ n : ℕ, a * n ∈ M := fun a ha n => by
      induction n with
      | zero => simp
      | succ n ih => rw [cast_succ, mul_add, mul_one]; exact M.add_mem ih ha
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      rcases eq_or_ne x 0 with rfl | h0
      · rw [T_zero]; exact M.zero_mem
      · obtain ⟨a, c, r, hc, hr, hxe, -⟩ := form h0
        have hx' := hP x hx
        rw [hxe] at hx'
        obtain ⟨⟨⟨i, hi, rfl⟩, -⟩, -⟩ := (P_form hc hr).1 hx'
        have h2 : r < x := by rw [hxe]; exact rest_lt hc hr
        rw [hxe, T_form A hc hr, hA]
        exact M.add_mem (hmul _ (ht i hi).1 c) (ih r h2 (h2.trans hx))
  · rcases eq_or_ne y 0 with rfl | h0
    · rw [T_zero, add_zero, add_zero]
    · have hd : log ω y ∈ E := hE _ ((lt_opow_iff_log_lt one_lt_omega0 h0).1 hy)
      exact T_add h0 (hP x hx) (fun a ha hlt n => habs a ha _ hd hlt n)

/-! ### The unit theorem, second direction -/

theorem nat_bound (S : Finset Ordinal.{0}) (h : ∀ o ∈ S, o < ω) :
    ∃ N : ℕ, ∀ o ∈ S, o < (N : Ordinal.{0}) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S _ ih =>
    obtain ⟨N, hN⟩ := ih fun o ho => h o (Finset.mem_insert_of_mem ho)
    obtain ⟨n, hn⟩ := lt_omega0.1 (h a (Finset.mem_insert_self _ _))
    refine ⟨max N (n + 1), fun o ho => ?_⟩
    rcases Finset.mem_insert.1 ho with rfl | ho
    · rw [hn]; exact Nat.cast_lt.2 (by omega)
    · exact (hN o ho).trans_le (Nat.cast_le.2 (le_max_left _ _))

theorem opow_nat_lt {i j n : ℕ} (h : i < j) :
    (ω : Ordinal.{0}) ^ (i : Ordinal.{0}) * n < ω ^ (j : Ordinal.{0}) :=
  (((mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 n)).trans_eq
    (by rw [← opow_succ, Order.succ_eq_add_one, ← cast_succ])).trans_le
    (opow_le_opow_right omega0_pos (Nat.cast_le.2 h))

/-- Every finite set `F` of ordinals has a map into `ω ^ k` that keeps order and the exact
relation `x + y = z`, where `k` is the number of degrees of nonzero members, `0` always counted. -/
theorem unit_down (F : Finset Ordinal.{0}) :
    ∃ f : Ordinal.{0} → Ordinal.{0},
      (∀ x ∈ F, f x < ω ^ (((((F.image (log ω)).erase 0).card + 1 : ℕ)) : Ordinal.{0})) ∧
      (∀ x ∈ F, ∀ y ∈ F, x < y ↔ f x < f y) ∧
      ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + y = z ↔ f x + f y = f z := by
  classical
  set D : Finset Ordinal.{0} := (F.image (log ω)).erase 0 with hD
  let G : Finset Ordinal.{0} := F ∪ (F ×ˢ F).image fun p => p.1 + p.2
  let L : Finset (Ordinal.{0} × Ordinal.{0}) := G.biUnion fun x => (CNF ω x).toFinset
  let X : Finset Ordinal.{0} := L.image Prod.fst
  obtain ⟨N, hN⟩ := nat_bound (L.image Prod.snd) (by
    intro o ho
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ho
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 hp
    exact CNF.snd_lt one_lt_omega0 (List.mem_toFinset.1 hx))
  have hP : ∀ x ∈ G, P (X : Set Ordinal.{0}) N x := fun x hx p hp => by
    have hpL : p ∈ L := Finset.mem_biUnion.2 ⟨x, hx, List.mem_toFinset.2 hp⟩
    exact ⟨Finset.mem_coe.2 (Finset.mem_image_of_mem _ hpL), hN _ (Finset.mem_image_of_mem _ hpL)⟩
  let s : Ordinal.{0} → ℕ := fun e => (D.filter (· ≤ e)).card
  let q : Ordinal.{0} → ℕ := fun e => (X.filter fun h => h ≤ e ∧ 0 < h ∧ ∀ d ∈ D, d ≤ e → d < h).card
  let A : Ordinal.{0} → Ordinal.{0} := fun e => ω ^ (s e : Ordinal.{0}) * ((N ^ q e : ℕ) : Ordinal.{0})
  have hNpos : ∀ e ∈ X, 0 < N := fun e he => by
    obtain ⟨p, hp, -⟩ := Finset.mem_image.1 he
    have := hN _ (Finset.mem_image_of_mem Prod.snd hp)
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.cast_zero] at this; exact absurd this not_lt_zero
    · exact h
  have hs_lt : ∀ a e, (∃ d ∈ D, a < d ∧ d ≤ e) → a < e → s a < s e := by
    rintro a e ⟨d, hd, h1, h2⟩ hae
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hae.le⟩
    · have := hsub (Finset.mem_filter.2 ⟨hd, h2⟩)
      exact absurd (Finset.mem_filter.1 this).2 (not_le.2 h1)
  have hAmul : ∀ a (n : ℕ), A a * n = ω ^ (s a : Ordinal.{0}) * ((N ^ q a * n : ℕ) : Ordinal.{0}) := by
    intro a n; simp only [A]; rw [mul_assoc, ← Ordinal.natCast_mul]
  have hS : Steep A (X : Set Ordinal.{0}) N := by
    constructor
    · intro e he
      have : 0 < N ^ q e := pow_pos (hNpos e (Finset.mem_coe.1 he)) _
      exact mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast this)
    · intro a ha e he hae n hn
      have hn' : n < N := by exact_mod_cast hn
      rw [hAmul]
      by_cases hd : ∃ d ∈ D, a < d ∧ d ≤ e
      · have h0 : 0 < N ^ q e := pow_pos (hNpos e (Finset.mem_coe.1 he)) _
        refine (opow_nat_lt (hs_lt a e hd hae)).le.trans ?_
        have h1 : ((1 : ℕ) : Ordinal.{0}) ≤ (N ^ q e : ℕ) := Nat.cast_le.2 h0
        calc ω ^ (s e : Ordinal.{0}) = ω ^ (s e : Ordinal.{0}) * ((1 : ℕ) : Ordinal.{0}) := by simp
          _ ≤ _ := mul_le_mul_right h1 _
      · have hd' : ∀ d ∈ D, d ≤ e → d ≤ a := fun d h1 h2 =>
          not_lt.1 fun h3 => hd ⟨d, h1, h3, h2⟩
        have hse : s a = s e := by
          refine congrArg Finset.card (Finset.filter_congr fun d h1 => ?_)
          exact ⟨fun h2 => h2.trans hae.le, hd' d h1⟩
        have hq : q a < q e := by
          refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
          · rw [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, hx.2.1.trans hae.le, hx.2.2.1, fun d h1 h2 => hx.2.2.2 d h1 (hd' d h1 h2)⟩
          · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_coe.1 he, le_rfl,
              lt_of_le_of_lt zero_le hae, fun d h1 h2 => (hd' d h1 h2).trans_lt hae⟩)
            exact absurd (Finset.mem_filter.1 this).2.1 (not_le.2 hae)
        simp only [A]
        rw [hse]
        refine mul_le_mul_right (Nat.cast_le.2 ?_) _
        calc N ^ q a * (n + 1) ≤ N ^ q a * N := Nat.mul_le_mul le_rfl hn'
          _ = N ^ (q a + 1) := (pow_succ _ _).symm
          _ ≤ N ^ q e := Nat.pow_le_pow_right (by omega) hq
  have habs : ∀ y ∈ F, y ≠ 0 → ∀ a ∈ (X : Set Ordinal.{0}), a < log ω y →
      ∀ n : ℕ, A a * n + A (log ω y) = A (log ω y) := by
    intro y hy _ a _ hay n
    have hd : log ω y ∈ D := by
      rw [hD, Finset.mem_erase]
      exact ⟨(lt_of_le_of_lt zero_le hay).ne', Finset.mem_image_of_mem _ hy⟩
    have hq : q (log ω y) = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun h _ hh => ?_)
      exact absurd (hh.2.2 _ hd le_rfl) (not_lt.2 hh.1)
    have hAd : A (log ω y) = ω ^ (s (log ω y) : Ordinal.{0}) := by simp [A, hq]
    rw [hAd, hAmul]
    exact add_omega0_opow (opow_nat_lt (hs_lt _ _ ⟨_, hd, hay, le_rfl⟩ hay))
  have hFG : ∀ x ∈ F, x ∈ G := fun x hx => Finset.mem_union_left _ hx
  have hadd : ∀ x ∈ F, ∀ y ∈ F, T A (x + y) = T A x + T A y := by
    intro x hx y hy
    rcases eq_or_ne y 0 with rfl | h0
    · rw [T_zero, add_zero, add_zero]
    · exact T_add h0 (hP x (hFG x hx)) (habs y hy h0)
  have hiff : ∀ x ∈ G, ∀ y ∈ G, x < y ↔ T A x < T A y := by
    intro x hx y hy
    refine ⟨T_lt hS (hP x hx) (hP y hy), fun h => ?_⟩
    rcases lt_trichotomy x y with h1 | rfl | h1
    · exact h1
    · exact absurd h (lt_irrefl _)
    · exact absurd h (T_lt hS (hP y hy) (hP x hx) h1).not_gt
  refine ⟨T A, fun x hx => ?_, fun x hx y hy => hiff x (hFG x hx) y (hFG y hy), ?_⟩
  · rcases eq_or_ne x 0 with rfl | h0
    · rw [T_zero]; exact opow_pos _ omega0_pos
    · obtain ⟨a, c, r, hc, hr, hxe, -⟩ := form h0
      have hx' := hP x (hFG x hx)
      rw [hxe] at hx'
      obtain ⟨⟨haE, -⟩, hrP⟩ := (P_form hc hr).1 hx'
      rw [hxe, T_form A hc hr]
      refine (T_lt_next hS haE hr hrP).trans ?_
      rw [hAmul]
      exact opow_nat_lt (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _)))
  · intro x hx y hy z hz
    rw [← hadd x hx y hy]
    have hxy : x + y ∈ G :=
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, y), Finset.mem_product.2 ⟨hx, hy⟩, rfl⟩)
    have h1 := hiff _ hxy z (hFG z hz)
    have h2 := hiff z (hFG z hz) _ hxy
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt, h1, h2]

/-! ### Closed under `x ↦ ω ^ x`: a copy of everything nonzero below `ε₀` -/

theorem log_lt {x : Ordinal.{0}} (h0 : x ≠ 0) (h : x < ε₀) : log ω x < x := by
  rw [← lt_opow_iff_log_lt one_lt_omega0 h0]
  by_contra hc
  exact absurd (epsilon_zero_le_of_omega0_opow_le (not_lt.1 hc)) (not_le.2 h)

open Classical in
/-- Write `g` for every exponent `0`, at every depth. -/
noncomputable def S (g : Ordinal.{0}) (x : Ordinal.{0}) : Ordinal.{0} :=
  if _h : x ≠ 0 ∧ x < ε₀ then
    ω ^ (if log ω x = 0 then g else S g (log ω x)) * (x / ω ^ log ω x) + S g (x % ω ^ log ω x)
  else 0
termination_by x
decreasing_by
  · exact log_lt _h.1 _h.2
  · exact mod_opow_log_lt_self ω _h.1

open Classical in
/-- The new exponents. -/
noncomputable def H (g e : Ordinal.{0}) : Ordinal.{0} := if e = 0 then g else S g e

theorem S_eq (g : Ordinal.{0}) (x : Ordinal.{0}) (hx : x < ε₀) :
    S g x = T (fun e => ω ^ H g e) x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · rw [T_zero, S, dif_neg (by simp)]
    · have h1 : x % ω ^ log ω x < x := mod_opow_log_lt_self ω h0
      rw [S, dif_pos ⟨h0, hx⟩, ih _ h1 (h1.trans hx)]
      conv_rhs => unfold T
      rw [CNF.ne_zero h0]
      rfl

theorem steep_of {h : Ordinal.{0} → Ordinal.{0}} {E : Set Ordinal.{0}}
    (hh : ∀ a ∈ E, ∀ e ∈ E, a < e → h a < h e) : Steep (fun e => ω ^ h e) E ω := by
  refine ⟨fun e _ => opow_pos _ omega0_pos, fun a ha e he hae n _ => ?_⟩
  calc ω ^ h a * ((n + 1 : ℕ) : Ordinal.{0}) ≤ ω ^ h a * ω :=
        mul_le_mul_right (natCast_lt_omega0 _).le _
    _ = ω ^ (Order.succ (h a)) := (opow_succ _ _).symm
    _ ≤ _ := opow_le_opow_right omega0_pos (Order.succ_le_of_lt (hh a ha e he hae))

theorem P_all {E : Set Ordinal.{0}} {x : Ordinal.{0}} (h : ∀ e ≤ log ω x, e ∈ E) : P E ω x :=
  fun _ hp => ⟨h _ (CNF.fst_le_log hp), CNF.snd_lt one_lt_omega0 hp⟩

theorem S_one (g : Ordinal.{0}) : S g 1 = ω ^ g := by
  have h1 : (1 : Ordinal.{0}) < ε₀ := by exact_mod_cast natCast_lt_epsilon 1 0
  rw [S, dif_pos ⟨one_ne_zero, h1⟩]
  simp [S]

theorem S_lt {g : Ordinal.{0}} (hg : g < ω ^ g) (y : Ordinal.{0}) (hy : y < ε₀) :
    ∀ x < y, S g x < S g y := by
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro x hxy
    have hy0 : y ≠ 0 := (lt_of_le_of_lt zero_le hxy).ne'
    have hly := log_lt hy0 hy
    have hH : ∀ a ∈ Set.Iic (log ω y), ∀ e ∈ Set.Iic (log ω y), a < e → H g a < H g e := by
      intro a _ e he hae
      have hey : e < y := lt_of_le_of_lt he hly
      have he0 : e ≠ 0 := (lt_of_le_of_lt zero_le hae).ne'
      have hIe := ih e hey (hey.trans hy)
      unfold H
      rw [if_neg he0]
      split_ifs with ha
      · refine hg.trans_le ?_
        rw [← S_one]
        rcases (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 he0)).lt_or_eq with h | h
        · exact (hIe 1 h).le
        · rw [h]
      · exact hIe a hae
    rw [S_eq g x (hxy.trans hy), S_eq g y hy]
    refine T_lt (steep_of hH) (P_all fun e he => ?_) (P_all fun e he => he) hxy
    exact he.trans (log_mono_right _ hxy.le)

theorem H_lt {g : Ordinal.{0}} (hg : g < ω ^ g) {a e : Ordinal.{0}} (h : a < e) (he : e < ε₀) :
    H g a < H g e := by
  have he0 : e ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  unfold H
  rw [if_neg he0]
  split_ifs with ha
  · refine hg.trans_le ?_
    rw [← S_one]
    rcases (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 he0)).lt_or_eq with h | h
    · exact (S_lt hg e he 1 h).le
    · rw [h]
  · exact S_lt hg e he a h

/-- Every nonempty set of ordinals closed under sums and `x ↦ ω ^ x` contains a copy of all
nonzero ordinals below `ε₀`, with order, sums and the graph of `x ↦ ω ^ x`. -/
theorem self_copy (M : Set Ordinal.{0}) (hne : M.Nonempty) (hadd : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M)
    (hexp : ∀ x ∈ M, ω ^ x ∈ M) :
    ∃ f : Ordinal.{0} → Ordinal.{0}, ∀ x < ε₀, x ≠ 0 → f x ∈ M ∧ f (ω ^ x) = ω ^ f x ∧
      ∀ y < ε₀, y ≠ 0 → (x < y → f x < f y) ∧ f (x + y) = f x + f y := by
  obtain ⟨g₀, hg₀⟩ := hne
  have h1 := hexp g₀ hg₀
  have hpos : 0 < ω ^ g₀ := opow_pos _ omega0_pos
  obtain ⟨g, hgM, hg⟩ : ∃ g ∈ M, g < ω ^ g := by
    refine ⟨ω ^ g₀ + ω ^ g₀, hadd _ h1 _ h1, lt_of_le_of_ne (right_le_opow _ one_lt_omega0) ?_⟩
    intro h
    have h2 : ω ^ g₀ < ω ^ g₀ + ω ^ g₀ := lt_add_of_pos_right _ hpos
    have h3 := isPrincipal_add_omega0_opow (ω ^ g₀ + ω ^ g₀) (h ▸ h2) (h ▸ h2)
    exact h3.ne h
  have hmul : ∀ a ∈ M, ∀ n : ℕ, a * ((n + 1 : ℕ) : Ordinal.{0}) ∈ M := fun a ha n => by
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [cast_succ, mul_add, mul_one]; exact hadd _ ih _ ha
  have hmem : ∀ x < ε₀, x ≠ 0 → S g x ∈ M := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hx h0
      obtain ⟨e, c, r, hc, hr, hxe, he⟩ := form h0
      have hHM : H g e ∈ M := by
        unfold H
        split_ifs with he0
        · exact hgM
        · have : e < x := he ▸ log_lt h0 hx
          exact ih e this (this.trans hx) he0
      obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
      have hrx : r < x := by rw [hxe]; exact rest_lt hc hr
      have hm := hmul _ (hexp _ hHM) n
      rw [S_eq g x hx, hxe, T_form _ hc hr, ← S_eq g r (hrx.trans hx)]
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [S_eq g 0 (hrx.trans hx), T_zero, add_zero]; exact hm
      · exact hadd _ hm _ (ih r hrx (hrx.trans hx) hr0)
  have hsum : ∀ x < ε₀, ∀ y < ε₀, x + y < ε₀ := by
    intro x hx y hy
    have h := isPrincipal_add_omega0_opow ε₀
    rw [omega0_opow_epsilon] at h
    exact h hx hy
  refine ⟨S g, fun x hx h0 => ⟨hmem x hx h0, ?_, fun y hy hy0 => ⟨S_lt hg y hy x, ?_⟩⟩⟩
  · have h2 : ω ^ x < ε₀ := by
      rw [← omega0_opow_epsilon 0]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hx
    have h3 : ω ^ x = ω ^ x * ((1 : ℕ) : Ordinal.{0}) + 0 := by simp
    rw [S_eq g _ h2]
    conv_lhs => rw [h3]
    rw [T_form _ Nat.one_pos (opow_pos _ omega0_pos), T_zero]
    simp [H, h0]
  · rw [S_eq g _ (hsum x hx y hy), S_eq g x hx, S_eq g y hy]
    refine T_add (E := Set.univ) (N := ω) hy0 (P_all fun e _ => Set.mem_univ e) fun a _ ha n => ?_
    have h4 := H_lt hg ha ((log_le_self _ _).trans_lt hy)
    refine finite_mul_absorb (opow_pos _ omega0_pos).ne' ?_ n
    rw [log_opow one_lt_omega0, log_opow one_lt_omega0]; exact h4

end LogicUnity.CrossRepo.RoadFoothillsTerms

#print axioms LogicUnity.CrossRepo.RoadFoothillsTerms.unit_up
#print axioms LogicUnity.CrossRepo.RoadFoothillsTerms.unit_down
#print axioms LogicUnity.CrossRepo.RoadFoothillsTerms.self_copy
