import LogicUnity.CrossRepo.RoadFoothillsTerms

/-!
# Finite sums `∑ ω ^ g q * f q` over a descending list
-/

namespace LogicUnity.CrossRepo.RoadFoothillsLists

open Ordinal

set_option linter.unusedSectionVars false

variable {N : Type*} [LinearOrder N]

/-- The sum over the list. -/
noncomputable def Sl (g : N → Ordinal.{0}) (f : N → ℕ) : List N → Ordinal.{0}
  | [] => 0
  | q :: L => ω ^ g q * (f q : Ordinal.{0}) + Sl g f L

theorem Sl_congr {g g' : N → Ordinal.{0}} {f f' : N → ℕ} {L : List N} (hf : ∀ q ∈ L, f q = f' q)
    (hg : ∀ q ∈ L, f q ≠ 0 → g q = g' q) : Sl g f L = Sl g' f' L := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    have h1 : ω ^ g q * (f q : Ordinal.{0}) = ω ^ g' q * (f' q : Ordinal.{0}) := by
      rw [← hf q (by simp)]
      by_cases h : f q = 0
      · simp [h]
      · rw [hg q (by simp) h]
    rw [Sl, Sl, h1, ih (fun r hr => hf r (by simp [hr])) fun r hr => hg r (by simp [hr])]

theorem Sl_zero {g : N → Ordinal.{0}} {f : N → ℕ} {L : List N} (hf : ∀ q ∈ L, f q = 0) :
    Sl g f L = 0 := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [Sl, hf q (by simp), ih fun r hr => hf r (by simp [hr])]; simp

theorem Sl_filter {g : N → Ordinal.{0}} {f : N → ℕ} {T : N} {L : List N}
    (hf : ∀ q ∈ L, T ≤ q → f q = 0) : Sl g f L = Sl g f (L.filter fun q => decide (q < T)) := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    have ih := ih fun r hr => hf r (by simp [hr])
    by_cases h : q < T
    · rw [List.filter_cons_of_pos (by simpa using h), Sl, Sl, ih]
    · rw [List.filter_cons_of_neg (by simpa using h), Sl, hf q (by simp) (not_lt.1 h), ih]; simp

theorem term_lt {a e : Ordinal.{0}} (h : a < e) (n : ℕ) : ω ^ a * n < ω ^ e :=
  calc ω ^ a * n < ω ^ a * ω := (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2
        (natCast_lt_omega0 n)
    _ = ω ^ (a + 1) := by rw [opow_add, opow_one]
    _ ≤ ω ^ e := opow_le_opow_right omega0_pos (Order.add_one_le_of_lt h)

theorem Sl_lt {g : N → Ordinal.{0}} {f : N → ℕ} {L : List N} {γ : Ordinal.{0}}
    (h : ∀ q ∈ L, g q < γ) : Sl g f L < ω ^ γ := by
  induction L with
  | nil => exact opow_pos _ omega0_pos
  | cons q L ih =>
    exact isPrincipal_add_omega0_opow γ (term_lt (h q (by simp)) _)
      (ih fun r hr => h r (by simp [hr]))

variable {g : N → Ordinal.{0}} {L : List N} (hL : L.Pairwise (· > ·))
  (hg : ∀ a ∈ L, ∀ b ∈ L, a < b → g a < g b)
include hL hg

theorem Sl_less {f f' : N → ℕ} {p : N} (hp : p ∈ L) (k : ℕ) (h1 : ∀ q ∈ L, p < q → f q = f' q)
    (h2 : f p < f' p) (h3 : 1 ≤ g p ∨ f p + k < f' p) : Sl g f L + k < Sl g f' L := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    have hq := List.pairwise_cons.1 hL
    rcases List.mem_cons.1 hp with rfl | hp'
    · have hlt : Sl g f L < ω ^ g p := Sl_lt fun r hr => hg r (by simp [hr]) p (by simp) (hq.1 r hr)
      refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right zero_le)
      rw [Sl]
      rcases h3 with h3 | h3
      · have hk : Sl g f L + k < ω ^ g p := by
          refine isPrincipal_add_omega0_opow _ hlt ((natCast_lt_omega0 k).trans_le ?_)
          calc ω = ω ^ (1 : Ordinal.{0}) := (opow_one _).symm
            _ ≤ ω ^ g p := opow_le_opow_right omega0_pos h3
        calc ω ^ g p * (f p : Ordinal.{0}) + Sl g f L + k
            < ω ^ g p * (f p : Ordinal.{0}) + ω ^ g p := by
              rw [add_assoc]; exact (add_lt_add_iff_left _).2 hk
          _ = ω ^ g p * ((f p + 1 : ℕ) : Ordinal.{0}) := by
              rw [Nat.cast_succ, mul_add, mul_one]
          _ ≤ _ := mul_le_mul_right (by exact_mod_cast h2) _
      · rcases Nat.eq_zero_or_pos k with rfl | hk0
        · calc _ < ω ^ g p * (f p : Ordinal.{0}) + ω ^ g p := by
                rw [Nat.cast_zero, add_zero]; exact (add_lt_add_iff_left _).2 hlt
            _ = ω ^ g p * ((f p + 1 : ℕ) : Ordinal.{0}) := by
                rw [Nat.cast_succ, mul_add, mul_one]
            _ ≤ _ := mul_le_mul_right (by exact_mod_cast h2) _
        · by_cases hgp : g p = 0
          · have h4 : Sl g f L = 0 := by
              rw [hgp, opow_zero] at hlt
              exact Order.lt_one_iff.1 hlt
            rw [h4, hgp, opow_zero, one_mul, one_mul, add_zero]
            exact_mod_cast h3
          · have h3' : 1 ≤ g p := Order.one_le_iff_ne_zero.2 hgp
            have hk : Sl g f L + k < ω ^ g p := by
              refine isPrincipal_add_omega0_opow _ hlt ((natCast_lt_omega0 k).trans_le ?_)
              calc ω = ω ^ (1 : Ordinal.{0}) := (opow_one _).symm
                _ ≤ ω ^ g p := opow_le_opow_right omega0_pos h3'
            calc ω ^ g p * (f p : Ordinal.{0}) + Sl g f L + k
                < ω ^ g p * (f p : Ordinal.{0}) + ω ^ g p := by
                  rw [add_assoc]; exact (add_lt_add_iff_left _).2 hk
              _ = ω ^ g p * ((f p + 1 : ℕ) : Ordinal.{0}) := by
                  rw [Nat.cast_succ, mul_add, mul_one]
              _ ≤ _ := mul_le_mul_right (by exact_mod_cast h2) _
    · have := ih hq.2 (fun a ha b hb => hg a (by simp [ha]) b (by simp [hb])) hp'
        fun r hr => h1 r (by simp [hr])
      rw [Sl, Sl, h1 q (by simp) (hq.1 p hp'), add_assoc]
      exact (add_lt_add_iff_left _).2 this

theorem Sl_add {u v z : N → ℕ} {p : N} (hp : p ∈ L) (h1 : ∀ q ∈ L, p < q → z q = u q)
    (h2 : ∀ q ∈ L, p < q → v q = 0) (h3 : z p = u p + v p) (h4 : 0 < v p)
    (h5 : ∀ q ∈ L, q < p → z q = v q) : Sl g u L + Sl g v L = Sl g z L := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    have hq := List.pairwise_cons.1 hL
    rcases List.mem_cons.1 hp with rfl | hp'
    · have hlt : Sl g u L < ω ^ g p := Sl_lt fun r hr => hg r (by simp [hr]) p (by simp) (hq.1 r hr)
      have e1 : Sl g z L = Sl g v L := Sl_congr (fun r hr => h5 r (by simp [hr]) (hq.1 r hr))
        fun _ _ _ => rfl
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h4.ne'
      have e2 : Sl g u L + ω ^ g p * (v p : Ordinal.{0}) = ω ^ g p * (v p : Ordinal.{0}) := by
        have : ((n.succ : ℕ) : Ordinal.{0}) = 1 + n := by
          rw [Nat.succ_eq_add_one, add_comm n 1]; push_cast; rfl
        rw [hn, this, mul_add, mul_one, ← add_assoc, add_omega0_opow hlt]
      rw [Sl, Sl, Sl, e1, h3, Nat.cast_add, mul_add]
      calc ω ^ g p * (u p : Ordinal.{0}) + Sl g u L + (ω ^ g p * (v p : Ordinal.{0}) + Sl g v L)
          = ω ^ g p * (u p : Ordinal.{0}) + (Sl g u L + ω ^ g p * (v p : Ordinal.{0})) +
              Sl g v L := by simp only [add_assoc]
        _ = _ := by rw [e2]
    · have := ih hq.2 (fun a ha b hb => hg a (by simp [ha]) b (by simp [hb])) hp'
        (fun r hr => h1 r (by simp [hr])) (fun r hr => h2 r (by simp [hr]))
        fun r hr => h5 r (by simp [hr])
      rw [Sl, Sl, Sl, h1 q (by simp) (hq.1 p hp'), h2 q (by simp) (hq.1 p hp'), ← this]
      simp [add_assoc]

omit hg in
theorem Sl_single {f : N → ℕ} {p : N} (hp : p ∈ L) (h1 : f p = 1)
    (h2 : ∀ q ∈ L, q ≠ p → f q = 0) : Sl g f L = ω ^ g p := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    have hq := List.pairwise_cons.1 hL
    rcases List.mem_cons.1 hp with rfl | hp'
    · rw [Sl, h1, Sl_zero fun r hr => h2 r (by simp [hr]) (hq.1 r hr).ne]; simp
    · rw [Sl, h2 q (by simp) (hq.1 p hp').ne', ih hq.2 hp' fun r hr => h2 r (by simp [hr])]
      simp

end LogicUnity.CrossRepo.RoadFoothillsLists

#print axioms LogicUnity.CrossRepo.RoadFoothillsLists.Sl_add
