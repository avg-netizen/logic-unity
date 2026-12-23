import LogicUnity.CrossRepo.RoadCrossRootMainMeasPatLin
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumComp

/-!
# Tables of sums of powers of ω

A table is a list of rows (e, v): an exponent and a vector of n natural numbers, exponents decreasing. It stands for the n
ordinals `vl φ T a` = Σ ω^(φ e)·v a. Order, sums and the shape of these ordinals are read off by a finite automaton that
sees only the vectors (`lt_run`, `sum_run`, `size_run`), and of the vectors only the comparisons of `Alike`
(`stp_alike`). Rows that do not change the state can be left out, so few rows are enough (`thin`).
-/

namespace LogicUnity.CrossRepo.MainMeasPat
open Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (lex_lt lex_eq lex_add pw_pos)

set_option autoImplicit false

universe u v

variable {ε : Type v} {n : ℕ}

/-- The places of the automaton: a comparison for each pair, a sum for each triple, a shape for each point. -/
abbrev Pl (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n) ⊕ Fin n

/-- One step at one place.
Order: 0 equal so far, 1 smaller, 2 larger. Sum a + b = c: 0 b has not begun, 1 b has begun, 2 the sum is wrong.
Shape: the number of powers so far, up to 2. -/
def stp (p : Pl n) (q : ℕ) (v : Fin n → ℕ) : ℕ :=
  match p with
  | .inl (a, b) => if q = 0 then (if v a < v b then 1 else if v b < v a then 2 else 0) else q
  | .inr (.inl (a, b, c)) =>
    if q = 0 then (if v b = 0 then (if v a = v c then 0 else 2) else if v a + v b = v c then 1 else 2)
    else if q = 1 then (if v b = v c then 1 else 2) else q
  | .inr (.inr a) => min 2 (q + v a)

theorem stp_le (p : Pl n) (q : ℕ) (v : Fin n → ℕ) (h : q ≤ 2) : stp p q v ≤ 2 := by
  obtain ⟨a, b⟩ | ⟨a, b, c⟩ | a := p <;> simp only [stp] <;> (try split_ifs) <;> omega

theorem le_stp (p : Pl n) (q : ℕ) (v : Fin n → ℕ) (h : q ≤ 2) : q ≤ stp p q v := by
  obtain ⟨a, b⟩ | ⟨a, b, c⟩ | a := p <;> simp only [stp] <;> (try split_ifs) <;> omega

/-- The step depends only on the comparisons. -/
theorem stp_alike (p : Pl n) (q : ℕ) {v v' : Fin n → ℕ} (h : Alike (ext0 v) (ext0 v')) : stp p q v = stp p q v' := by
  have h1 (a b : Fin n) : v a < v b ↔ v' a < v' b := by simpa [ext0] using (h (some (some a)) none (some (some b))).1
  have h2 (a b : Fin n) : v a = v b ↔ v' a = v' b := by simpa [ext0] using (h (some (some a)) none (some (some b))).2
  have h3 (a b c : Fin n) : v a + v b = v c ↔ v' a + v' b = v' c := (h (some (some a)) (some (some b)) (some (some c))).2
  have h4 (a : Fin n) : v a = 0 ↔ v' a = 0 := by simpa [ext0] using (h (some (some a)) none none).2
  have h5 (a : Fin n) : v a = 1 ↔ v' a = 1 := by simpa [ext0] using (h (some (some a)) none (some none)).2
  obtain ⟨a, b⟩ | ⟨a, b, c⟩ | a := p
  · simp only [stp, h1]
  · simp only [stp, h2, h3, h4]
  · have := h4 a; have := h5 a
    simp only [stp]; omega

/-- The state after a list of vectors. -/
def run (p : Pl n) (q : ℕ) (T : List (ε × (Fin n → ℕ))) : ℕ := T.foldl (fun q r => stp p q r.2) q

@[simp] theorem run_nil (p : Pl n) (q : ℕ) : run p q ([] : List (ε × (Fin n → ℕ))) = q := rfl

@[simp] theorem run_cons (p : Pl n) (q : ℕ) (r : ε × (Fin n → ℕ)) (T : List (ε × (Fin n → ℕ))) :
    run p q (r :: T) = run p (stp p q r.2) T := rfl

theorem run_le (p : Pl n) : ∀ (T : List (ε × (Fin n → ℕ))) (q : ℕ), q ≤ 2 → run p q T ≤ 2
  | [], _, h => h
  | _ :: T, _, h => run_le p T _ (stp_le p _ _ h)

/-- **Few rows are enough.** -/
theorem thin : ∀ (T : List (ε × (Fin n → ℕ))) (q : Pl n → ℕ), (∀ p, q p ≤ 2) →
    ∃ T' : List (ε × (Fin n → ℕ)), T'.Sublist T ∧ (∀ p, run p (q p) T' = run p (q p) T) ∧
      T'.length + ∑ p, q p ≤ ∑ p, run p (q p) T
  | [], q, _ => ⟨[], List.Sublist.refl _, fun _ => rfl, by simp⟩
  | r :: T, q, h => by
    obtain ⟨T', h1, h2, h3⟩ := thin T (fun p => stp p (q p) r.2) fun p => stp_le p _ _ (h p)
    by_cases e : ∀ p, stp p (q p) r.2 = q p
    · refine ⟨T', h1.cons r, fun p => ?_, ?_⟩
      · have := h2 p; simp only [e] at this; rw [run_cons, e, this]
      · simp only [run_cons, e] at h3 ⊢; exact h3
    · push Not at e
      obtain ⟨p₀, hp⟩ := e
      refine ⟨r :: T', h1.cons_cons r, fun p => h2 p, ?_⟩
      have : ∑ p, q p < ∑ p, stp p (q p) r.2 := Finset.sum_lt_sum (fun p _ => le_stp p _ _ (h p))
        ⟨p₀, Finset.mem_univ _, lt_of_le_of_ne (le_stp p₀ _ _ (h p₀)) (Ne.symm hp)⟩
      simp only [run_cons, List.length_cons] at h3 ⊢
      omega

/-- The bound for the number of rows. -/
def rb (n : ℕ) : ℕ := 2 * (n * n + (n * (n * n) + n))

theorem thin_zero (T : List (ε × (Fin n → ℕ))) : ∃ T' : List (ε × (Fin n → ℕ)), T'.Sublist T ∧
    (∀ p, run p 0 T' = run p 0 T) ∧ T'.length ≤ rb n := by
  obtain ⟨T', h1, h2, h3⟩ := thin T (fun _ => 0) fun _ => by omega
  refine ⟨T', h1, h2, ?_⟩
  have : ∑ p : Pl n, run p 0 T ≤ ∑ _p : Pl n, 2 := Finset.sum_le_sum fun p _ => run_le p T 0 (by omega)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, _root_.smul_eq_mul] at this
  simp only [rb]
  omega

/-! ### Values -/

/-- The ordinals of a table. -/
noncomputable def vl (φ : ε → Ordinal.{u}) (T : List (ε × (Fin n → ℕ))) (a : Fin n) : Ordinal.{u} :=
  match T with
  | [] => 0
  | r :: T => ω ^ φ r.1 * (r.2 a : Ordinal.{u}) + vl φ T a

/-- The exponents decrease. -/
def Dec (φ : ε → Ordinal.{u}) (T : List (ε × (Fin n → ℕ))) : Prop := T.Pairwise fun x y => φ y.1 < φ x.1

variable {φ : ε → Ordinal.{u}}

theorem vl_lt {k : Ordinal.{u}} : ∀ {T : List (ε × (Fin n → ℕ))} (_ : ∀ r ∈ T, φ r.1 < k) (a : Fin n), vl φ T a < ω ^ k
  | [], _, _ => pw_pos k
  | r :: T, h, a => by
    refine isPrincipal_add_omega0_opow k ?_ (vl_lt (fun r hr => h r (by simp [hr])) a)
    refine lt_of_lt_of_le ((mul_lt_mul_iff_right₀ (pw_pos _)).mpr (natCast_lt_omega0 _)) ?_
    rw [← opow_succ]
    exact opow_le_opow_right omega0_pos (Order.succ_le_of_lt (h r (by simp)))

theorem Dec.tail_lt {r : ε × (Fin n → ℕ)} {T : List (ε × (Fin n → ℕ))} (d : Dec φ (r :: T)) (a : Fin n) :
    vl φ T a < ω ^ φ r.1 := vl_lt (List.pairwise_cons.mp d).1 a

theorem lt_run (a b : Fin n) : ∀ {T : List (ε × (Fin n → ℕ))}, Dec φ T →
    run (.inl (a, b)) 0 T = if vl φ T a < vl φ T b then 1 else if vl φ T b < vl φ T a then 2 else 0
  | [], _ => by simp [vl]
  | r :: T, d => by
    have stay : ∀ (T : List (ε × (Fin n → ℕ))) (q : ℕ), q ≠ 0 → run (.inl (a, b)) q T = q := by
      intro T
      induction T with
      | nil => exact fun _ _ => rfl
      | cons r T ih => intro q hq; rw [run_cons]; simp only [stp, hq, if_false]; exact ih q hq
    have ih := lt_run a b (List.pairwise_cons.mp d).2
    simp only [run_cons, stp, if_true, vl, lex_lt (d.tail_lt a) (d.tail_lt b), lex_lt (d.tail_lt b) (d.tail_lt a), Nat.cast_lt,
      Nat.cast_inj]
    rcases lt_trichotomy (r.2 a) (r.2 b) with c | c | c
    · simp only [c, if_true, true_or]; exact stay _ _ (by omega)
    · simp only [c, lt_irrefl, if_false, false_or, true_and]; exact ih
    · simp only [c, not_lt.mpr c.le, c.ne', c.ne, if_true, if_false, false_or, false_and, true_or]; exact stay _ _ (by omega)

theorem sum_run (a b c : Fin n) : ∀ {T : List (ε × (Fin n → ℕ))}, Dec φ T →
    (run (.inr (.inl (a, b, c))) 0 T ≠ 2 ↔ vl φ T a + vl φ T b = vl φ T c) ∧
    (run (.inr (.inl (a, b, c))) 1 T ≠ 2 ↔ vl φ T b = vl φ T c)
  | [], _ => by simp [vl]
  | r :: T, d => by
    have bad : ∀ T : List (ε × (Fin n → ℕ)), run (.inr (.inl (a, b, c))) 2 T = 2 := by
      intro T
      induction T with
      | nil => rfl
      | cons r T ih => rw [run_cons]; exact ih
    obtain ⟨ih0, ih1⟩ := sum_run a b c (List.pairwise_cons.mp d).2
    have la := d.tail_lt a; have lb := d.tail_lt b; have lc := d.tail_lt c
    constructor
    · simp only [run_cons, stp, if_true, vl]
      rw [lex_add la]
      by_cases hb : r.2 b = 0
      · simp only [hb, if_true, Nat.cast_zero, add_zero]
        rw [lex_eq (isPrincipal_add_omega0_opow _ la lb) lc, Nat.cast_inj]
        by_cases e : r.2 a = r.2 c
        · simp only [e, if_true, true_and]; exact ih0
        · simp only [e, if_false, false_and, bad]; simp
      · have hb' : (r.2 b : Ordinal.{u}) ≠ 0 := by exact_mod_cast hb
        simp only [hb, hb', if_false]
        rw [lex_eq lb lc, ← Nat.cast_add, Nat.cast_inj]
        by_cases e : r.2 a + r.2 b = r.2 c
        · simp only [e, if_true, true_and]; exact ih1
        · simp only [e, if_false, false_and, bad]; simp
    · simp only [run_cons, stp, one_ne_zero, if_false, if_true, vl]
      rw [lex_eq lb lc, Nat.cast_inj]
      by_cases e : r.2 b = r.2 c
      · simp only [e, if_true, true_and]; exact ih1
      · simp only [e, if_false, false_and, bad]; simp

/-- The shape: 0 for the ordinal 0, 1 for a power of ω, 2 otherwise. -/
theorem size_run (a : Fin n) : ∀ {T : List (ε × (Fin n → ℕ))}, Dec φ T →
    (run (.inr (.inr a)) 0 T = 0 ↔ vl φ T a = 0) ∧
    (run (.inr (.inr a)) 0 T = 1 → ∃ r ∈ T, r.2 a ≠ 0 ∧ (∀ r' ∈ T, r'.2 a ≠ 0 → r' = r) ∧ vl φ T a = ω ^ φ r.1) ∧
    (run (.inr (.inr a)) 0 T = 2 → ∀ x : Ordinal.{u}, vl φ T a ≠ ω ^ x)
  | [], _ => ⟨by simp [vl], by simp, by simp⟩
  | r :: T, d => by
    have gen : ∀ (T : List (ε × (Fin n → ℕ))) (q : ℕ), q ≤ 2 → run (.inr (.inr a)) q T = min 2 (q + run (.inr (.inr a)) 0 T) := by
      intro T
      induction T with
      | nil => intro q hq; simp only [run_nil]; omega
      | cons r T ih =>
        intro q hq
        simp only [run_cons, stp]
        rw [ih _ (by omega), ih (min 2 (0 + r.2 a)) (by omega)]
        omega
    obtain ⟨i0, i1, i2⟩ := size_run a (List.pairwise_cons.mp d).2
    have la := d.tail_lt a
    have p := pw_pos (φ r.1)
    simp only [run_cons, stp, zero_add, vl]
    rw [gen T _ (by omega)]
    set m := run (.inr (.inr a)) 0 T
    have hm : m ≤ 2 := run_le _ T 0 (by omega)
    refine ⟨?_, fun e => ?_, fun e x hx => ?_⟩
    · constructor
      · intro e
        have h1 : r.2 a = 0 := by omega
        rw [h1, i0.mp (by omega)]; simp
      · intro e
        have h1 : ω ^ φ r.1 * (r.2 a : Ordinal.{u}) = 0 := le_antisymm (le_self_add.trans e.le) zero_le
        have h2 := i0.mpr (le_antisymm (le_add_self.trans e.le) zero_le)
        have h1 : (r.2 a : Ordinal.{u}) = 0 := (mul_eq_zero.mp h1).resolve_left p.ne'
        have h1 : r.2 a = 0 := by exact_mod_cast h1
        omega
    · by_cases h1 : r.2 a = 0
      · obtain ⟨r', hr, h2, h3, h4⟩ := i1 (by omega)
        refine ⟨r', by simp [hr], h2, fun r'' h5 h6 => ?_, by rw [h1, h4]; simp⟩
        rcases List.mem_cons.mp h5 with rfl | h5
        exacts [absurd h1 h6, h3 r'' h5 h6]
      · have h2 : r.2 a = 1 := by omega
        have h3 : vl φ T a = 0 := i0.mp (by omega)
        refine ⟨r, by simp, h1, fun r'' h5 h6 => ?_, by rw [h2, h3]; simp⟩
        rcases List.mem_cons.mp h5 with rfl | h5
        · rfl
        · exact absurd ((i0.mpr h3)) (by
            -- a nonzero entry gives a nonzero state
            have pos : ∀ (T : List (ε × (Fin n → ℕ))), r'' ∈ T → run (.inr (.inr a)) 0 T ≠ 0 := by
              intro T
              induction T with
              | nil => intro h; exact absurd h List.not_mem_nil
              | cons s T ih =>
                intro h
                simp only [run_cons, stp, zero_add]
                rw [gen T _ (by omega)]
                rcases List.mem_cons.mp h with rfl | h
                · omega
                · have := ih h; omega
            exact pos T h5)
    · by_cases h1 : r.2 a = 0
      · rw [h1] at hx
        simp only [Nat.cast_zero, mul_zero, zero_add] at hx
        exact i2 (by omega) x hx
      · have big : ω ^ φ r.1 < ω ^ φ r.1 * (r.2 a : Ordinal.{u}) + vl φ T a := by
          have h2 := (lex_lt (x := ω ^ φ r.1) (q := 1) (r := (r.2 a : Ordinal.{u})) p la).mpr (by
            by_cases h3 : r.2 a = 1
            · refine .inr ⟨by rw [h3]; simp, pos_iff_ne_zero.mpr fun z => ?_⟩
              have := i0.mpr z; omega
            · exact .inl (by exact_mod_cast (by omega : 1 < r.2 a)))
          simpa using h2
        have small : ω ^ φ r.1 * (r.2 a : Ordinal.{u}) + vl φ T a < ω ^ Order.succ (φ r.1) := by
          have := vl_lt (T := r :: T) (φ := φ) (k := Order.succ (φ r.1)) (fun r' hr => by
            rcases List.mem_cons.mp hr with rfl | hr
            · exact Order.lt_succ _
            · exact ((List.pairwise_cons.mp d).1 r' hr).trans (Order.lt_succ _)) a
          simpa [vl] using this
        rw [hx] at big small
        have b1 := (opow_lt_opow_iff_right one_lt_omega0).mp big
        have b2 := (opow_lt_opow_iff_right one_lt_omega0).mp small
        exact absurd (Order.succ_le_of_lt b1) (not_le.mpr b2)

end LogicUnity.CrossRepo.MainMeasPat
