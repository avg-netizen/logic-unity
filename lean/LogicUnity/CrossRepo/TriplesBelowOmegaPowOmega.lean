import LogicUnity.CrossRepo.RoadmapTriples
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# `TRIPLES` — Complete Classification of `RecursiveTriples.T` Below `ω^ω` and `Fin 4` Lower Bounds

Continuing from `TriplesFourLawsFin4` and `TriplesFin4Realize` (explicitly excluding the shelved
4-point clique `(T,T,T,T)`), this module:
1. Proves the exact Cantor-degree characterization of `RecursiveTriples.T` strictly below `ω ^ ω`:
   `T a b c ↔ ∃ n k : ℕ, exactPowDeg a n ∧ k < n ∧ b = a + (2 * k + 1) ∧ c = a + (2 * k + 2)`,
   where `exactPowDeg a n` means `1 ≤ n ∧ 0 < a ∧ ω ^ n ∣ a ∧ ¬ ω ^ (n + 1) ∣ a`.
2. Specializes to `T (ω ^ n) (ω ^ n + (2 * k + 1)) (ω ^ n + (2 * k + 2)) ↔ k < n` for all `n ≥ 1`.
3. Proves that `ω ^ ω` is neither a roof nor a middle point of any earlier `T`-triple.
4. Raises the `Ordinal.{0}` lower bounds for all four remaining non-clique `fourLaws`-closed
   `Fin 4` tables from `ω ^ 2` to `ω ^ ω`:
   - `(T, T, F, F)`, `(T, F, T, F)`, `(T, T, T, F)`: `ω ^ ω < v 0`.
   - `(F, F, T, T)`: `ω ^ ω < v 3`.
-/

namespace LogicUnity.CrossRepo.TriplesBelowOmegaPowOmega
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open Ordinal

private abbrev O := Ordinal.{0}

/-! ## 1. General structural laws of `RecursiveTriples.T` -/

theorem limit_like_of_T {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c : Ω} (h : T a b c) :
    (∃ z, z < a) ∧ (∀ x < a, ∃ y, x < y ∧ y < a) := by
  classical
  obtain ⟨ab, bc, r⟩ := (unfold_T a b c).mp h
  constructor
  · obtain ⟨f, hm, _, hpin, _, _⟩ := r {a, b} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [ab.trans bc, bc])
    exact ⟨f a, (hm a (by simp) b (by simp) ab).trans_eq (hpin (by simp))⟩
  · intro x xa
    obtain ⟨f, hm, hfix, hpin, _, _⟩ := r {x, a, b} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [xa.trans (ab.trans bc), ab.trans bc, bc])
    exact ⟨f a, (hfix x (by simp) xa).symm.trans_lt (hm x (by simp) a (by simp) xa),
      (hm a (by simp) b (by simp) ab).trans_eq (hpin (by simp))⟩

theorem roof_of_chain {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c d : Ω} (h1 : T a b c) (h2 : T a c d) :
    ∃ x y, x < y ∧ y < a ∧ T x y a := by
  classical
  obtain ⟨ab, bc, _⟩ := (unfold_T a b c).mp h1
  obtain ⟨_, cd, r⟩ := (unfold_T a c d).mp h2
  obtain ⟨f, hm, _, hpin, _, hkeep⟩ := r {a, b, c} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [(ab.trans bc).trans cd, bc.trans cd, cd])
  have hfa : f a < f b := hm a (by simp) b (by simp) ab
  have hfb : f b < f c := hm b (by simp) c (by simp) bc
  have hfc : f c = a := hpin (by simp)
  have ht : T (f a) (f b) (f c) :=
    (hkeep a (by simp) b (by simp) c (by simp) ⟨cd, h1⟩).2
  rw [hfc] at ht
  exact ⟨f a, f b, hfa, hfb.trans_eq hfc, ht⟩

theorem mid_of_two_roofs {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c d : Ω} (h1 : T a b c) (h2 : T a b d) (cd : c < d) :
    ∃ x y, x < a ∧ a < y ∧ y < b ∧ T x a y := by
  classical
  obtain ⟨ab, bc, _⟩ := (unfold_T a b c).mp h1
  obtain ⟨_, bd, r⟩ := (unfold_T a b d).mp h2
  obtain ⟨f, hm, _, hpin, hbd, hkeep⟩ := r {a, b, c} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [(ab.trans bc).trans cd, bd, cd])
  have hfb : f b = a := hpin (by simp)
  have hfa : f a < a := (hm a (by simp) b (by simp) ab).trans_eq hfb
  have hfc1 : a < f c := hfb ▸ hm b (by simp) c (by simp) bc
  have hfc2 : f c < b := hbd c (by simp)
  have ht : T (f a) (f b) (f c) :=
    (hkeep a (by simp) b (by simp) c (by simp) ⟨cd, h1⟩).2
  rw [hfb] at ht
  exact ⟨f a, f c, hfa, hfc1, hfc2, ht⟩

/-! ## 2. Exact `ω^n`-degree arithmetic below `ω ^ ω` -/

private lemma omegaPow_pos (n : ℕ) : (0 : O) < (ω : O) ^ (n : O) :=
  Ordinal.opow_pos (n : O) Ordinal.omega0_pos

private lemma omegaPow_ne_zero (n : ℕ) : (ω : O) ^ (n : O) ≠ 0 :=
  ne_of_gt (omegaPow_pos n)

private lemma omegaPow_succ (n : ℕ) :
    (ω : O) ^ ((n + 1 : ℕ) : O) = (ω : O) ^ (n : O) * ω := by
  rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]

private lemma omegaPow_lt_omegaPow_of_lt {n m : ℕ} (h : n < m) :
    (ω : O) ^ (n : O) < (ω : O) ^ (m : O) :=
  (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Nat.cast_lt.mpr h)

private lemma omegaPow_le_omegaPow_of_le {n m : ℕ} (h : n ≤ m) :
    (ω : O) ^ (n : O) ≤ (ω : O) ^ (m : O) :=
  Ordinal.opow_le_opow_right Ordinal.omega0_pos (Nat.cast_le.mpr h)

private lemma omegaPow_lt_omega_pow_omega (n : ℕ) :
    (ω : O) ^ (n : O) < (ω : O) ^ (ω : O) :=
  (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 n)

private lemma omegaPow_mul_nat_lt_succ (n M : ℕ) :
    (ω : O) ^ (n : O) * (M : O) < (ω : O) ^ ((n + 1 : ℕ) : O) := by
  rw [omegaPow_succ]
  exact (mul_lt_mul_iff_right₀ (omegaPow_pos n)).mpr (Ordinal.natCast_lt_omega0 M)

private lemma omegaPow_dvd_of_le {n m : ℕ} (h : n ≤ m) :
    (ω : O) ^ (n : O) ∣ (ω : O) ^ (m : O) := by
  refine ⟨(ω : O) ^ ((m - n : ℕ) : O), ?_⟩
  rw [← Ordinal.opow_add]
  congr 1
  norm_cast
  omega

private lemma dvd_add_iff_right {d a b : O} (ha : d ∣ a) : d ∣ a + b ↔ d ∣ b := by
  by_cases hd0 : d = 0
  · subst hd0
    have ha0 : a = 0 := by rcases ha with ⟨q, rfl⟩; simp
    subst ha0
    simp
  rcases ha with ⟨q, rfl⟩
  have hd : 0 < d := pos_iff_ne_zero.mpr hd0
  constructor
  · rintro ⟨r, hr⟩
    have hle : q ≤ r := by
      by_contra! hlt
      have : d * r < d * q := (mul_lt_mul_iff_right₀ hd).mpr hlt
      exact not_lt_of_ge le_self_add (hr ▸ this)
    refine ⟨r - q, ?_⟩
    have h := congrArg (fun x => x - d * q) hr
    rw [Ordinal.add_sub_cancel, ← Ordinal.mul_sub] at h
    exact h
  · rintro ⟨r, rfl⟩
    exact ⟨q + r, by rw [mul_add]⟩

private lemma not_omega_dvd_of_add_nat_pos {a : O} {k : ℕ} (ha : (ω : O) ∣ a) (hk : 0 < k) :
    ¬ (ω : O) ∣ a + (k : O) := by
  rw [dvd_add_iff_right ha]
  rintro ⟨q, hq⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · simp at hq; omega
  · have hpos : (0 : O) < q := pos_iff_ne_zero.mpr hq0
    have hge : (ω : O) ≤ (ω : O) * q := by
      simpa using mul_le_mul_right (Order.one_le_iff_pos.mpr hpos) (ω : O)
    rw [← hq] at hge
    exact not_lt_of_ge hge (Ordinal.natCast_lt_omega0 k)

private lemma eq_of_add_nat_eq_of_omega_dvd {a₁ a₂ : O} {k₁ k₂ : ℕ}
    (h₁ : (ω : O) ∣ a₁) (h₂ : (ω : O) ∣ a₂)
    (heq : a₁ + (k₁ : O) = a₂ + (k₂ : O)) : a₁ = a₂ ∧ k₁ = k₂ := by
  rcases h₁ with ⟨q₁, rfl⟩
  rcases h₂ with ⟨q₂, rfl⟩
  have h1 : (ω * q₁ + k₁) / ω = q₁ := by
    rw [Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
      Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 k₁), add_zero]
  have h2 : (ω * q₂ + k₂) / ω = q₂ := by
    rw [Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
      Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 k₂), add_zero]
  have hq : q₁ = q₂ := by rw [← h1, ← h2, heq]
  subst hq
  refine ⟨rfl, ?_⟩
  exact Nat.cast_injective (add_left_cancel heq)

private lemma not_omegaPow_dvd_between {n : ℕ} {q b : O}
    (h1 : (ω : O) ^ (n : O) * q < b)
    (h2 : b < (ω : O) ^ (n : O) * (q + 1)) :
    ¬ (ω : O) ^ (n : O) ∣ b := by
  rintro ⟨r, rfl⟩
  have hd : 0 < (ω : O) ^ (n : O) := omegaPow_pos n
  have hqr : q < r := (mul_lt_mul_iff_right₀ hd).mp h1
  have hrq : r < q + 1 := (mul_lt_mul_iff_right₀ hd).mp h2
  rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at hrq
  exact not_lt_of_ge hrq hqr

private lemma omega_dvd_of_limit_like {a : O}
    (hlim : ∀ x < a, ∃ y, x < y ∧ y < a) : (ω : O) ∣ a := by
  refine ⟨a / ω, ?_⟩
  have hmod : a % ω = 0 := by
    by_contra hne
    have hlt : a % ω < ω := Ordinal.mod_lt a Ordinal.omega0_ne_zero
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hlt
    have hk0 : 0 < k := by
      by_contra! h0
      have hk0' : k = 0 := by omega
      subst hk0'
      simp only [Nat.cast_zero] at hk
      exact hne hk
    have ha_eq : a = ω * (a / ω) + (k : O) := by
      have h := (Ordinal.div_add_mod a ω).symm
      rwa [hk] at h
    have hpred : ω * (a / ω) + ((k - 1 : ℕ) : O) < a := by
      conv_rhs => rw [ha_eq]
      exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (by omega))
    obtain ⟨y, hy1, hy2⟩ := hlim _ hpred
    have hs : Order.succ (ω * (a / ω) + ((k - 1 : ℕ) : O)) ≤ y := Order.succ_le_of_lt hy1
    rw [Order.succ_eq_add_one, add_assoc] at hs
    have heq : ((k - 1 : ℕ) : O) + 1 = (k : O) := by norm_cast; omega
    rw [heq, ← ha_eq] at hs
    exact not_lt_of_ge hs hy2
  have h := (Ordinal.div_add_mod a ω).symm
  rwa [hmod, add_zero] at h

/-- `a` has exact left-divisibility `ω`-degree `n ≥ 1`. -/
def exactPowDeg (a : O) (n : ℕ) : Prop :=
  1 ≤ n ∧ 0 < a ∧ (ω : O) ^ (n : O) ∣ a ∧ ¬ (ω : O) ^ ((n + 1 : ℕ) : O) ∣ a

private lemma omega_dvd_of_exactPowDeg {a : O} {n : ℕ} (h : exactPowDeg a n) : (ω : O) ∣ a :=
  dvd_trans (by simpa using omegaPow_dvd_of_le h.1) h.2.2.1

private lemma lt_omega_pow_omega_iff {a : O} :
    a < (ω : O) ^ (ω : O) ↔ ∃ m : ℕ, a < (ω : O) ^ (m : O) := by
  constructor
  · intro ha
    have hnorm := Ordinal.isNormal_opow Ordinal.one_lt_omega0
    have hsup : (ω : O) ^ (ω : O) = ⨆ i : Set.Iio (ω : O), (ω : O) ^ i.val := by
      have h := hnorm.apply_of_isSuccLimit Ordinal.isSuccLimit_omega0
      simpa using h
    have ⟨i, hi, hai⟩ := hnorm.lt_iff_exists_lt Ordinal.isSuccLimit_omega0 |>.mp ha
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hi
    exact ⟨m, hai⟩
  · rintro ⟨m, hm⟩
    exact hm.trans (omegaPow_lt_omega_pow_omega m)

theorem exactPowDeg_unique {a : O} {n m : ℕ}
    (hn : exactPowDeg a n) (hm : exactPowDeg a m) : n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hn.2.2.2 (dvd_trans (omegaPow_dvd_of_le (Nat.succ_le_of_lt hlt)) hm.2.2.1)
  · exact hm.2.2.2 (dvd_trans (omegaPow_dvd_of_le (Nat.succ_le_of_lt hgt)) hn.2.2.1)

theorem exists_exactPowDeg {a : O} (ha0 : 0 < a) (ha : a < (ω : O) ^ (ω : O)) (hdvd : (ω : O) ∣ a) :
    ∃ n : ℕ, exactPowDeg a n := by
  classical
  have hex_not : ∃ m : ℕ, ¬ (ω : O) ^ (m : O) ∣ a := by
    obtain ⟨m, hm⟩ := lt_omega_pow_omega_iff.mp ha
    refine ⟨m, ?_⟩
    rintro ⟨q, rfl⟩
    rcases eq_or_ne q 0 with rfl | hq0
    · simp at ha0
    · have h1q : (1 : O) ≤ q := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hq0)
      have hge : (ω : O) ^ (m : O) ≤ (ω : O) ^ (m : O) * q :=
        (mul_one ((ω : O) ^ (m : O))).symm.trans_le (mul_le_mul_right h1q _)
      exact not_lt_of_ge hge hm
  let m := Nat.find hex_not
  have hm_spec : ¬ (ω : O) ^ (m : O) ∣ a := Nat.find_spec hex_not
  have hm_ge2 : 2 ≤ m := by
    by_contra! hlt
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with hm0 | hm1
    · rw [hm0] at hm_spec; exact hm_spec (by simp)
    · rw [hm1] at hm_spec; exact hm_spec (by simpa using hdvd)
  refine ⟨m - 1, by omega, ha0, ?_, ?_⟩
  · have hlt : m - 1 < m := by omega
    exact not_not.mp (Nat.find_min hex_not hlt)
  · have heq : m - 1 + 1 = m := by omega
    rwa [heq]

theorem exactPowDeg_omegaPow {n : ℕ} (hn : 1 ≤ n) :
    exactPowDeg ((ω : O) ^ (n : O)) n := by
  refine ⟨hn, omegaPow_pos n, dvd_refl _, ?_⟩
  rintro ⟨q, hq⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [mul_zero] at hq; exact omegaPow_ne_zero n hq
  · have hge : (ω : O) ^ ((n + 1 : ℕ) : O) ≤ (ω : O) ^ ((n + 1 : ℕ) : O) * q := by
      simpa using mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hq0)) _
    rw [← hq] at hge
    exact not_lt_of_ge hge (omegaPow_lt_omegaPow_of_lt (Nat.lt_succ_self n))

theorem exactPowDeg_cofinal {a : O} {n : ℕ} (h : exactPowDeg a n) (F : Finset O) :
    ∃ prev b : O,
      prev < b ∧ b < a ∧
      (prev = 0 ∨ ((ω : O) ^ (n : O) ∣ prev ∧ a = prev + (ω : O) ^ (n : O))) ∧
      (a = prev + (ω : O) ^ (n : O)) ∧
      (∀ x ∈ F, x < a → x < b) ∧
      (∀ j : ℕ, b + (j : O) < a) ∧
      (1 < n → exactPowDeg b (n - 1)) := by
  classical
  obtain ⟨hn1, ha0, ⟨p, hp⟩, hndvd⟩ := h
  have hp_not_dvd : ¬ (ω : O) ∣ p := by
    rintro ⟨q, rfl⟩
    apply hndvd
    refine ⟨q, ?_⟩
    rw [omegaPow_succ, mul_assoc, hp]
  have hp_mod_pos : 0 < p % ω := by
    by_contra! h0
    have hz : p % ω = 0 := le_antisymm h0 zero_le
    apply hp_not_dvd
    exact ⟨p / ω, by have := (Ordinal.div_add_mod p ω).symm; rwa [hz, add_zero] at this⟩
  have hp_pos : 0 < p := by
    by_contra! h0
    have hp0 : p = 0 := le_antisymm h0 zero_le
    rw [hp0, mul_zero] at hp
    exact ne_of_gt ha0 hp
  obtain ⟨kp, hkp⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt p Ordinal.omega0_ne_zero)
  have hkp_pos : 0 < kp := by
    by_contra! h0
    have hkp0 : kp = 0 := by omega
    rw [hkp0, Nat.cast_zero] at hkp
    exact ne_of_gt hp_mod_pos hkp
  let q : O := ω * (p / ω) + ((kp - 1 : ℕ) : O)
  have hp_eq : p = q + 1 := by
    have h := (Ordinal.div_add_mod p ω).symm
    rw [hkp] at h
    rw [h]
    simp only [q, add_assoc]
    congr 1
    norm_cast; omega
  let prev : O := (ω : O) ^ (n : O) * q
  have ha_eq : a = prev + (ω : O) ^ (n : O) := by
    rw [hp, hp_eq, mul_add, mul_one]
  -- Find M ≥ 1 so that every x ∈ F with prev ≤ x < a satisfies x < prev + ω^(n-1) * M
  let G := F.filter (fun x => prev ≤ x ∧ x < a)
  have hex_M : ∀ x ∈ G, ∃ m : ℕ, x < prev + (ω : O) ^ ((n - 1 : ℕ) : O) * (m : O) := by
    intro x hx
    have ⟨hge, hlt⟩ := (Finset.mem_filter.mp hx).2
    have hsub : x - prev < (ω : O) ^ (n : O) := by
      by_contra! hge'
      have := (add_le_add_iff_left prev).mpr hge'
      rw [Ordinal.add_sub_cancel_of_le hge, ← ha_eq] at this
      exact not_lt_of_ge this hlt
    have heq_n : (ω : O) ^ (n : O) = (ω : O) ^ ((n - 1 : ℕ) : O) * ω := by
      have := omegaPow_succ (n - 1)
      have hn' : n - 1 + 1 = n := by omega
      rwa [hn'] at this
    rw [heq_n] at hsub
    have hdiv : (x - prev) / (ω : O) ^ ((n - 1 : ℕ) : O) < ω :=
      (Ordinal.lt_mul_iff_div_lt (omegaPow_ne_zero (n - 1))).mp hsub
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hdiv
    refine ⟨m + 1, ?_⟩
    have hle : x - prev < (ω : O) ^ ((n - 1 : ℕ) : O) * ((m + 1 : ℕ) : O) := by
      rw [Ordinal.lt_mul_iff_div_lt (omegaPow_ne_zero (n - 1)), hm]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self m)
    have hadd := (add_lt_add_iff_left prev).mpr hle
    rwa [Ordinal.add_sub_cancel_of_le hge] at hadd
  let M : ℕ := max 1 (G.sup (fun x =>
    if hx : ∃ m : ℕ, x < prev + (ω : O) ^ ((n - 1 : ℕ) : O) * (m : O) then hx.choose else 1))
  have hM1 : 1 ≤ M := le_max_left _ _
  let b : O := prev + (ω : O) ^ ((n - 1 : ℕ) : O) * (M : O)
  have hprev_lt_b : prev < b :=
    lt_add_of_pos_right prev (mul_pos (omegaPow_pos (n - 1)) (by exact_mod_cast (by omega : 0 < M)))
  have hb_lt_a : b < a := by
    rw [ha_eq]
    have h1 := omegaPow_mul_nat_lt_succ (n - 1) M
    have hn' : n - 1 + 1 = n := by omega
    rw [hn'] at h1
    exact (add_lt_add_iff_left prev).mpr h1
  refine ⟨prev, b, hprev_lt_b, hb_lt_a, ?_, ha_eq, ?_, ?_, ?_⟩
  · right; exact ⟨⟨q, rfl⟩, ha_eq⟩
  · intro x hx hlt
    by_cases hge : prev ≤ x
    · have hxG : x ∈ G := Finset.mem_filter.mpr ⟨hx, hge, hlt⟩
      have hxm := hex_M x hxG
      have hle_sup := Finset.le_sup (f := fun x =>
        if hx : ∃ m : ℕ, x < prev + (ω : O) ^ ((n - 1 : ℕ) : O) * (m : O) then hx.choose else 1) hxG
      have hleM : hxm.choose ≤ M := by
        have h1 : (if hx : ∃ m : ℕ, x < prev + (ω : O) ^ ((n - 1 : ℕ) : O) * (m : O) then hx.choose else 1) ≤
            G.sup (fun x => if hx : ∃ m : ℕ, x < prev + (ω : O) ^ ((n - 1 : ℕ) : O) * (m : O) then hx.choose else 1) :=
          hle_sup
        rw [dif_pos hxm] at h1
        exact h1.trans (le_max_right _ _)
      exact hxm.choose_spec.trans_le
        ((add_le_add_iff_left prev).mpr (mul_le_mul_right (Nat.cast_le.mpr hleM) _))
    · push Not at hge
      exact hge.trans hprev_lt_b
  · intro j
    rw [ha_eq]
    by_cases h1n : n = 1
    · subst h1n
      simp only [Nat.sub_self, Nat.cast_zero, Ordinal.opow_zero, one_mul, Nat.cast_one,
        Ordinal.opow_one, b, add_assoc]
      exact (add_lt_add_iff_left prev).mpr (by
        have heq : (M : O) + (j : O) = ((M + j : ℕ) : O) := by norm_cast
        rw [heq]
        exact Ordinal.natCast_lt_omega0 (M + j))
    · have h1 : (ω : O) ^ ((n - 1 : ℕ) : O) * (M : O) + (j : O) <
          (ω : O) ^ ((n - 1 : ℕ) : O) * ((M + 1 : ℕ) : O) := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        have hj_lt : (j : O) < (ω : O) ^ ((n - 1 : ℕ) : O) :=
          (Ordinal.natCast_lt_omega0 j).trans_le (by
            simpa using omegaPow_le_omegaPow_of_le (by omega : 1 ≤ n - 1))
        exact (add_lt_add_iff_left _).mpr hj_lt
      have h2 : (ω : O) ^ ((n - 1 : ℕ) : O) * ((M + 1 : ℕ) : O) < (ω : O) ^ (n : O) := by
        have := omegaPow_mul_nat_lt_succ (n - 1) (M + 1)
        have hn' : n - 1 + 1 = n := by omega
        rwa [hn'] at this
      simpa [b, add_assoc] using (add_lt_add_iff_left prev).mpr (h1.trans h2)
  · intro hn2
    refine ⟨by omega, zero_le.trans_lt hprev_lt_b, ?_, ?_⟩
    · refine (dvd_add_iff_right (dvd_trans (omegaPow_dvd_of_le (by omega : n - 1 ≤ n)) ⟨q, rfl⟩)).mpr ?_
      exact ⟨(M : O), rfl⟩
    · have hn' : n - 1 + 1 = n := by omega
      rw [hn']
      exact not_omegaPow_dvd_between hprev_lt_b (by rwa [mul_add, mul_one, ← ha_eq])

/-! ## 3. Exact classification of `RecursiveTriples.T` strictly below `ω ^ ω` -/

private lemma add_nat_lt_iff {a : O} {j k : ℕ} :
    a + (j : O) < a + (k : O) ↔ j < k := by
  rw [add_lt_add_iff_left, Nat.cast_lt]

private lemma add_nat_ne_of_ne {a : O} {j k : ℕ} (h : j ≠ k) :
    a + (j : O) ≠ a + (k : O) := by
  rcases lt_or_gt_of_ne h with hl | hg
  · exact ne_of_lt (add_nat_lt_iff.mpr hl)
  · exact ne_of_gt (add_nat_lt_iff.mpr hg)

private lemma lt_add_nat_iff {a : O} {k : ℕ} {x : O} :
    x < a + (k : O) ↔ x < a ∨ ∃ j : ℕ, j < k ∧ x = a + (j : O) := by
  constructor
  · intro h
    by_cases hx : x < a
    · exact Or.inl hx
    · push Not at hx
      right
      have hsub : x - a < (k : O) := by
        by_contra! hge
        have : a + (k : O) ≤ a + (x - a) := (add_le_add_iff_left a).mpr hge
        rw [Ordinal.add_sub_cancel_of_le hx] at this
        exact not_lt_of_ge this h
      obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp (hsub.trans (Ordinal.natCast_lt_omega0 k))
      refine ⟨j, ?_, by rw [← hj, Ordinal.add_sub_cancel_of_le hx]⟩
      rw [hj] at hsub
      exact Nat.cast_lt.mp hsub
  · rintro (hx | ⟨j, hj, rfl⟩)
    · exact hx.trans_le le_self_add
    · exact add_nat_lt_iff.mpr hj

/-- The exact Cantor-degree description of `RecursiveTriples.T` strictly below `ω ^ ω`. -/
theorem T_lt_omega_pow_omega_iff {a b c : O} (hc : c < (ω : O) ^ (ω : O)) :
    T a b c ↔ ∃ n k : ℕ, exactPowDeg a n ∧ k < n ∧
      b = a + ((2 * k + 1 : ℕ) : O) ∧ c = a + ((2 * k + 2 : ℕ) : O) := by
  classical
  induction c using WellFoundedLT.induction generalizing a b with
  | ind c ih =>
    constructor
    · intro h
      obtain ⟨⟨z, hz⟩, hlim⟩ := limit_like_of_T h
      obtain ⟨ab, bc, r⟩ := (unfold_T a b c).mp h
      have ha0 : 0 < a := zero_le.trans_lt hz
      have hdvd : (ω : O) ∣ a := omega_dvd_of_limit_like hlim
      obtain ⟨n, hn⟩ := exists_exactPowDeg ha0 ((ab.trans bc).trans hc) hdvd
      have hn1 : 1 ≤ n := hn.1
      -- Helper: any triple with roof strictly below c has an ω-divisible first coord and finite offset
      have h_no_roof_a : ¬ ∃ x y, x < y ∧ y < a ∧ T x y a := by
        rintro ⟨x, y, _, _, ht⟩
        obtain ⟨nx, _, hnx, _, _, hceq⟩ := (ih a (ab.trans bc) ((ab.trans bc).trans hc)).mp ht
        exact not_omega_dvd_of_add_nat_pos
          (omega_dvd_of_exactPowDeg hnx) (by omega) (hceq ▸ hdvd)
      have h_no_mid_a : ¬ ∃ x y, x < a ∧ a < y ∧ y < b ∧ T x a y := by
        rintro ⟨x, y, _, _, hyb, ht⟩
        obtain ⟨nx, _, hnx, _, hbeq, _⟩ := (ih y (hyb.trans bc) ((hyb.trans bc).trans hc)).mp ht
        exact not_omega_dvd_of_add_nat_pos
          (omega_dvd_of_exactPowDeg hnx) (by omega) (hbeq ▸ hdvd)
      -- First prove b < a + 2 * n
      have hb_lt : b < a + ((2 * n : ℕ) : O) := by
        by_contra! hge
        have hlt_c : a + ((2 * n : ℕ) : O) < c := hge.trans_lt bc
        rcases eq_or_lt_of_le hge with heq | hgt
        · -- b = a + 2 * n, so T a (a + 2*(n-1) + 1) b is a triple ending at b
          have hprev : T a (a + ((2 * (n - 1) + 1 : ℕ) : O)) b := by
            have h2n : 2 * (n - 1) + 2 = 2 * n := by omega
            have hbm : b = a + ((2 * (n - 1) + 2 : ℕ) : O) := by rw [← heq, h2n]
            exact (ih b bc (bc.trans hc)).mpr ⟨n, n - 1, hn, by omega, rfl, hbm⟩
          exact h_no_roof_a (roof_of_chain hprev h)
        · -- b > a + 2 * n: reflect the n triples starting at a into (prev, a)
          obtain ⟨prev, _, hprev_lt, _, hprev_info, ha_eq, _, _, _⟩ := exactPowDeg_cofinal hn ∅
          let F : Finset O :=
            (if prev = 0 then {a, b} else {prev, a, b}) ∪
            (Finset.range n).image (fun j => a + ((2 * j + 1 : ℕ) : O)) ∪
            (Finset.range n).image (fun j => a + ((2 * j + 2 : ℕ) : O))
          have hFlt : ∀ x ∈ F, x < c := by
            intro x hx
            simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
            rcases hx with (hx | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
            · by_cases hp0 : prev = 0
              · simp only [hp0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                exacts [ab.trans bc, bc]
              · simp only [hp0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                exacts [(hprev_lt.trans ‹_›).trans (ab.trans bc), ab.trans bc, bc]
            · have : a + ((2 * j + 1 : ℕ) : O) < a + ((2 * n : ℕ) : O) :=
                add_nat_lt_iff.mpr (by omega)
              exact this.trans hlt_c
            · have : a + ((2 * j + 2 : ℕ) : O) ≤ a + ((2 * n : ℕ) : O) :=
                (add_le_add_iff_left a).mpr (Nat.cast_le.mpr (by omega))
              exact this.trans_lt hlt_c
          obtain ⟨f, hm, hfix, hpin, _, hkeep⟩ := r F hFlt
          have ma : a ∈ F := by
            simp only [F, Finset.mem_union]; left; left
            by_cases hp0 : prev = 0 <;> simp [hp0]
          have mb : b ∈ F := by
            simp only [F, Finset.mem_union]; left; left
            by_cases hp0 : prev = 0 <;> simp [hp0]
          have m1 : ∀ j < n, a + ((2 * j + 1 : ℕ) : O) ∈ F := fun j hj => by
            simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range]
            left; right; exact ⟨j, hj, rfl⟩
          have m2 : ∀ j < n, a + ((2 * j + 2 : ℕ) : O) ∈ F := fun j hj => by
            simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range]
            right; exact ⟨j, hj, rfl⟩
          have hfa_lt : f a < a := (hm a ma b mb ab).trans_eq (hpin mb)
          have hprev_lt_fa : prev < f a := by
            by_cases hp0 : prev = 0
            · rw [hp0]
              have hle0 : 2 ≤ 2 * n := by omega
              have h0lt : a + ((2 : ℕ) : O) < c :=
                ((add_le_add_iff_left a).mpr (Nat.cast_le.mpr hle0)).trans_lt hlt_c
              have h0 := (ih _ h0lt (h0lt.trans hc)).mpr
                ⟨n, 0, hn, by omega, rfl, rfl⟩
              have ht0 := (hkeep a ma _ (m1 0 hn1) _ (m2 0 hn1)
                ⟨h0lt, h0⟩).2
              obtain ⟨⟨w, hw⟩, _⟩ := limit_like_of_T ht0
              exact zero_le.trans_lt hw
            · have mp : prev ∈ F := by
                simp only [F, Finset.mem_union]; left; left; simp [hp0]
              have hpa : prev < a := by
                rw [ha_eq]; exact lt_add_of_pos_right prev (omegaPow_pos n)
              have hfp := hfix prev mp hpa
              have := hm prev mp a ma hpa
              rwa [hfp] at this
          -- f a is strictly between prev and a = prev + ω^n, so ¬ ω^n ∣ f a
          have hfa_ndvd : ¬ (ω : O) ^ (n : O) ∣ f a := by
            rcases hprev_info with hp0 | ⟨⟨q, hq⟩, heq⟩
            · rw [hp0] at hprev_lt_fa
              refine not_omegaPow_dvd_between (q := 0) (by simpa using hprev_lt_fa) ?_
              have : a = (ω : O) ^ (n : O) := by simpa [hp0] using ha_eq
              simpa [this] using hfa_lt
            · refine not_omegaPow_dvd_between (q := q) (by rwa [← hq]) ?_
              rwa [mul_add, mul_one, ← hq, ← heq]
          -- Each of the n triples maps to a triple starting at f a with distinct k_j < m < n!
          have ht_img : ∀ j < n, T (f a) (f (a + ((2 * j + 1 : ℕ) : O))) (f (a + ((2 * j + 2 : ℕ) : O))) := by
            intro j hj
            have hlt_j : 2 * j + 2 ≤ 2 * n := by omega
            have hle_j : a + ((2 * j + 2 : ℕ) : O) ≤ a + ((2 * n : ℕ) : O) :=
              (add_le_add_iff_left a).mpr (Nat.cast_le.mpr hlt_j)
            have hzc : a + ((2 * j + 2 : ℕ) : O) < c := lt_of_le_of_lt (le_trans hle_j hge) bc
            have htj := (ih _ hzc (hzc.trans hc)).mpr ⟨n, j, hn, hj, rfl, rfl⟩
            exact (hkeep a ma _ (m1 j hj) _ (m2 j hj) ⟨hzc, htj⟩).2
          have hf_lt_c : ∀ j < n, f (a + ((2 * j + 2 : ℕ) : O)) < c := by
            intro j hj
            have hle_j : a + ((2 * j + 2 : ℕ) : O) ≤ a + ((2 * n : ℕ) : O) :=
              (add_le_add_iff_left a).mpr (Nat.cast_le.mpr (by omega))
            have hlt_b : a + ((2 * j + 2 : ℕ) : O) < b := hle_j.trans_lt hgt
            exact ((hm _ (m2 j hj) b mb hlt_b).trans_eq (hpin mb)).trans (ab.trans bc)
          obtain ⟨m, _, hm_deg, _, _, _⟩ := (ih _ (hf_lt_c 0 hn1) ((hf_lt_c 0 hn1).trans hc)).mp (ht_img 0 hn1)
          have hm_lt_n : m < n := by
            by_contra! hge_m
            exact hfa_ndvd (dvd_trans (omegaPow_dvd_of_le hge_m) hm_deg.2.2.1)
          -- Extract strictly increasing function k : ℕ → ℕ on j < n with k j < m
          let kOf : ℕ → ℕ := fun j =>
            if hj : j < n then
              ((ih _ (hf_lt_c j hj) ((hf_lt_c j hj).trans hc)).mp (ht_img j hj)).choose_spec.choose
            else 0
          have hkOf_spec : ∀ j < n, kOf j < m ∧
              f (a + ((2 * j + 2 : ℕ) : O)) = f a + ((2 * kOf j + 2 : ℕ) : O) := by
            intro j hj
            simp only [kOf, dif_pos hj]
            have hex := (ih _ (hf_lt_c j hj) ((hf_lt_c j hj).trans hc)).mp (ht_img j hj)
            have hm_eq : hex.choose = m := exactPowDeg_unique hex.choose_spec.choose_spec.1 hm_deg
            refine ⟨hm_eq ▸ hex.choose_spec.choose_spec.2.1, hex.choose_spec.choose_spec.2.2.2⟩
          have hkOf_mono : ∀ i j, i < j → j < n → kOf i < kOf j := by
            intro i j hij hj
            have hi : i < n := hij.trans hj
            have hlt : f (a + ((2 * i + 2 : ℕ) : O)) < f (a + ((2 * j + 2 : ℕ) : O)) :=
              hm _ (m2 i hi) _ (m2 j hj) (add_nat_lt_iff.mpr (by omega))
            rw [(hkOf_spec i hi).2, (hkOf_spec j hj).2, add_nat_lt_iff] at hlt
            omega
          have hge_idx : ∀ j < n, j ≤ kOf j := by
            intro j
            induction j with
            | zero => intro _; omega
            | succ j ihj =>
              intro hj
              have h1 := ihj (by omega)
              have h2 := hkOf_mono j (j + 1) (Nat.lt_succ_self j) hj
              omega
          have hlast := hge_idx (n - 1) (by omega)
          have hltm := (hkOf_spec (n - 1) (by omega)).1
          omega
      -- Now a < b < a + 2 * n, so b = a + r with 1 ≤ r < 2 * n
      rcases lt_add_nat_iff.mp hb_lt with hba | ⟨r_off, hr_lt, rfl⟩
      · exact absurd hba (not_lt_of_ge ab.le)
      have hr_pos : 1 ≤ r_off := by
        by_contra! h0
        have hr0 : r_off = 0 := by omega
        rw [hr0, Nat.cast_zero, add_zero] at ab
        exact lt_irrefl _ ab
      -- r_off must be odd; otherwise b is a roof of an earlier triple, contradicting h_no_roof_a
      have hr_odd : r_off % 2 = 1 := by
        by_contra hne
        have heven : r_off % 2 = 0 := by omega
        let j : ℕ := r_off / 2 - 1
        have h2j : 2 * j + 2 = r_off := by omega
        have hprev : T a (a + ((2 * j + 1 : ℕ) : O)) (a + (r_off : O)) := by
          have : a + (r_off : O) = a + ((2 * j + 2 : ℕ) : O) := by rw [h2j]
          exact (ih _ bc (bc.trans hc)).mpr ⟨n, j, hn, by omega, rfl, this⟩
        exact h_no_roof_a (roof_of_chain hprev h)
      let k : ℕ := r_off / 2
      have hk_lt : k < n := by omega
      have hr_eq : r_off = 2 * k + 1 := by omega
      rw [hr_eq] at h ab bc h_no_mid_a ⊢
      -- Now show c = a + (2 * k + 2) using mid_of_two_roofs
      have hle_c : a + ((2 * k + 2 : ℕ) : O) ≤ c := by
        have hs : Order.succ (a + ((2 * k + 1 : ℕ) : O)) ≤ c := Order.succ_le_of_lt bc
        rw [Order.succ_eq_add_one, add_assoc] at hs
        have heq : ((2 * k + 1 : ℕ) : O) + 1 = ((2 * k + 2 : ℕ) : O) := by norm_cast
        rwa [heq] at hs
      have heq_c : c = a + ((2 * k + 2 : ℕ) : O) := by
        refine le_antisymm ?_ hle_c
        by_contra! hgt
        have htd : T a (a + ((2 * k + 1 : ℕ) : O)) (a + ((2 * k + 2 : ℕ) : O)) :=
          top_down h (add_nat_lt_iff.mpr (by omega)) hgt
        exact h_no_mid_a (mid_of_two_roofs htd h hgt)
      exact ⟨n, k, hn, hk_lt, rfl, heq_c⟩
    · rintro ⟨n, k, hn, hk, rfl, rfl⟩
      have hab : a < a + ((2 * k + 1 : ℕ) : O) :=
        lt_add_of_pos_right a (by exact_mod_cast (by omega : 0 < 2 * k + 1))
      have hbc : a + ((2 * k + 1 : ℕ) : O) < a + ((2 * k + 2 : ℕ) : O) :=
        add_nat_lt_iff.mpr (by omega)
      refine (unfold_T _ _ _).mpr ⟨hab, hbc, ?_⟩
      intro F hF
      obtain ⟨_, b, _, hb_lt_a, _, _, hF_lt, hb_add_lt, hb_deg⟩ := exactPowDeg_cofinal hn F
      let h : O → O := fun x =>
        if x < a then x
        else if x = a + ((2 * k + 1 : ℕ) : O) then a
        else b + (x - a)
      have hval : ∀ j : ℕ, j < 2 * k + 1 → h (a + (j : O)) = b + (j : O) := by
        intro j hj
        have hna : ¬ a + (j : O) < a := not_lt_of_ge le_self_add
        have hne : a + (j : O) ≠ a + ((2 * k + 1 : ℕ) : O) := add_nat_ne_of_ne (by omega)
        simp only [h, hna, hne, ↓reduceIte, Ordinal.add_sub_cancel]
      have hpin_eq : h (a + ((2 * k + 1 : ℕ) : O)) = a := by
        simp [h]
      refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases lt_add_nat_iff.mp (hF x hx) with hxlt | ⟨jx, hjx, rfl⟩
        · rcases lt_add_nat_iff.mp (hF y hy) with hylt | ⟨jy, hjy, rfl⟩
          · simpa [h, hxlt, hylt] using hxy
          · by_cases htop : jy = 2 * k + 1
            · subst htop
              rw [show h x = x by simp [h, hxlt], hpin_eq]
              exact hxlt
            · rw [show h x = x by simp [h, hxlt], hval jy (by omega)]
              exact (hF_lt x hx hxlt).trans_le le_self_add
        · rcases lt_add_nat_iff.mp (hF y hy) with hylt | ⟨jy, hjy, rfl⟩
          · exact absurd hxy (not_lt_of_ge (hylt.le.trans le_self_add))
          · have hlt : jx < jy := add_nat_lt_iff.mp hxy
            rw [hval jx (by omega)]
            by_cases htop : jy = 2 * k + 1
            · subst htop; rw [hpin_eq]; exact hb_add_lt jx
            · rw [hval jy (by omega)]; exact add_nat_lt_iff.mpr hlt
      · intro x _ hxlt; simp [h, hxlt]
      · intro _; exact hpin_eq
      · intro x hx
        rcases lt_add_nat_iff.mp (hF x hx) with hxlt | ⟨jx, hjx, rfl⟩
        · simp only [h, hxlt, ↓reduceIte]; exact hxlt.trans hab
        · by_cases htop : jx = 2 * k + 1
          · subst htop; rw [hpin_eq]; exact hab
          · rw [hval jx (by omega)]; exact (hb_add_lt jx).trans hab
      · intro x _ y _ z _ ⟨hzc, ht⟩
        by_cases hzlt : z < a
        · have hxlt : x < a :=
            (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hzlt
          have hylt : y < a := ((unfold_T _ _ _).mp ht).2.1.trans hzlt
          simp only [h, hxlt, hylt, hzlt, ↓reduceIte]
          exact ⟨hzc, ht⟩
        · obtain ⟨nx, kx, hnx, hkx, hyeq, hzeq⟩ := (ih z hzc (hzc.trans hc)).mp ht
          have hx_ge : a ≤ x := by
            by_contra! hxlt
            have hza := hzeq ▸ hzc
            rcases lt_add_nat_iff.mp hzc with hzl | ⟨jz, hjz, hz_eq⟩
            · exact hzlt hzl
            · have heq := (eq_of_add_nat_eq_of_omega_dvd (omega_dvd_of_exactPowDeg hnx)
                (omega_dvd_of_exactPowDeg hn) (hzeq.symm.trans hz_eq)).1
              exact ne_of_lt hxlt heq
          have hx_eq : x = a := by
            have hxl : x < a + ((2 * k + 2 : ℕ) : O) :=
              (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hzc
            rcases lt_add_nat_iff.mp hxl with hlt | ⟨jx, _, rfl⟩
            · exact absurd hlt (not_lt_of_ge hx_ge)
            · by_cases h0 : jx = 0
              · subst h0; simp
              · exfalso
                exact not_omega_dvd_of_add_nat_pos
                  (omega_dvd_of_exactPowDeg hn) (by omega)
                  (omega_dvd_of_exactPowDeg hnx)
          have hnx_eq : nx = n := exactPowDeg_unique (hx_eq ▸ hnx) hn
          rw [hx_eq] at ht hyeq hzeq hnx
          rw [hnx_eq] at hkx
          have hkx_lt : kx < k := by
            rw [hzeq, add_nat_lt_iff] at hzc; omega
          have hn2 : 1 < n := by omega
          have h1 := hval 0 (by omega)
          simp only [Nat.cast_zero, add_zero] at h1
          have h2 := hval (2 * kx + 1) (by omega)
          have h3 := hval (2 * kx + 2) (by omega)
          rw [hx_eq, h1, hyeq, h2, hzeq, h3]
          have hlt_c : b + ((2 * kx + 2 : ℕ) : O) < a + ((2 * k + 2 : ℕ) : O) :=
            (hb_add_lt (2 * kx + 2)).trans (hab.trans hbc)
          exact ⟨hlt_c, (ih _ hlt_c (hlt_c.trans hc)).mpr
            ⟨n - 1, kx, hb_deg hn2, by omega, rfl, rfl⟩⟩

theorem T_omega_pow_nat_iff {n k : ℕ} (hn : 1 ≤ n) :
    T ((ω : O) ^ (n : O)) ((ω : O) ^ (n : O) + ((2 * k + 1 : ℕ) : O))
      ((ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O)) ↔ k < n := by
  have hc : (ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O) < (ω : O) ^ (ω : O) := by
    have h1 : (ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O) < (ω : O) ^ ((n + 1 : ℕ) : O) := by
      have h2 := omegaPow_mul_nat_lt_succ n 2
      have hadd : (ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O) <
          (ω : O) ^ (n : O) + (ω : O) ^ (n : O) := by
        refine (add_lt_add_iff_left _).mpr ?_
        exact (Ordinal.natCast_lt_omega0 _).trans_le
          (by simpa using omegaPow_le_omegaPow_of_le hn)
      have hmul : (ω : O) ^ (n : O) + (ω : O) ^ (n : O) = (ω : O) ^ (n : O) * ((2 : ℕ) : O) := by
        rw [Nat.cast_two, (by norm_num : (2 : O) = 1 + 1), mul_add, mul_one]
      exact (hmul ▸ hadd).trans h2
    exact h1.trans (omegaPow_lt_omega_pow_omega (n + 1))
  rw [T_lt_omega_pow_omega_iff hc]
  constructor
  · rintro ⟨m, j, hm, hj, _, hceq⟩
    have hm_eq : m = n := exactPowDeg_unique hm (exactPowDeg_omegaPow hn)
    subst hm_eq
    have : 2 * k + 2 = 2 * j + 2 := Nat.cast_injective (add_left_cancel hceq)
    omega
  · intro hk
    exact ⟨n, k, exactPowDeg_omegaPow hn, hk, rfl, rfl⟩

/-! ## 4. Non-reflectability of `ω ^ ω` and `Fin 4` lower bounds -/

private lemma omega_pow_omega_limit_like : ∀ x < (ω : O) ^ (ω : O), ∃ y, x < y ∧ y < (ω : O) ^ (ω : O) := by
  have hlim : Order.IsSuccLimit ((ω : O) ^ (ω : O)) :=
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_isSuccLimit Ordinal.isSuccLimit_omega0
  intro x hx
  obtain ⟨y, hy1, hy2⟩ := hlim.isSuccPrelimit.lt_iff_exists_lt.mp hx
  exact ⟨y, hy2, hy1⟩

theorem no_T_roof_omega_pow_omega (a b : O) : ¬ T a b ((ω : O) ^ (ω : O)) := by
  intro h
  obtain ⟨ab, bc, _⟩ := (unfold_T a b _).mp h
  have h1 : b + 1 < (ω : O) ^ (ω : O) := by
    obtain ⟨y, hy1, hy2⟩ := omega_pow_omega_limit_like b bc
    exact (Order.succ_eq_add_one b ▸ Order.succ_le_of_lt hy1).trans_lt hy2
  have h2 : b + 2 < (ω : O) ^ (ω : O) := by
    obtain ⟨y, hy1, hy2⟩ := omega_pow_omega_limit_like (b + 1) h1
    have hs : Order.succ (b + 1) ≤ y := Order.succ_le_of_lt hy1
    rw [Order.succ_eq_add_one, add_assoc, (by norm_num : (1 : O) + 1 = 2)] at hs
    exact hs.trans_lt hy2
  have ht1 : T a b (b + 1) := top_down h (lt_add_of_pos_right b zero_lt_one) h1
  have ht2 : T a b (b + 2) := top_down h (lt_add_of_pos_right b (by norm_num : (0 : O) < 2)) h2
  obtain ⟨n1, k1, hn1, _, hbeq1, hceq1⟩ := (T_lt_omega_pow_omega_iff h1).mp ht1
  obtain ⟨n2, k2, hn2, _, hbeq2, hceq2⟩ := (T_lt_omega_pow_omega_iff h2).mp ht2
  have hωa : (ω : O) ∣ a := omega_dvd_of_exactPowDeg hn1
  have hb_eq1 : b + 1 = a + ((2 * k1 + 2 : ℕ) : O) := hceq1
  have hb_eq2 : b + 2 = a + ((2 * k2 + 2 : ℕ) : O) := hceq2
  have hk_eq : k1 = k2 := by
    have h1' : a + ((2 * k1 + 1 : ℕ) : O) = a + ((2 * k2 + 1 : ℕ) : O) := hbeq1.symm.trans hbeq2
    have := Nat.cast_injective (add_left_cancel h1')
    omega
  subst hk_eq
  have : b + 1 = b + 2 := hb_eq1.trans hb_eq2.symm
  have hbad : (1 : O) = 2 := add_left_cancel this
  norm_num at hbad

theorem no_T_mid_omega_pow_omega {x y : O} (hx : x < (ω : O) ^ (ω : O)) :
    ¬ T x ((ω : O) ^ (ω : O)) y := by
  intro h
  obtain ⟨_, wy, r⟩ := (unfold_T x _ y).mp h
  obtain ⟨⟨z, hz⟩, hlim⟩ := limit_like_of_T h
  obtain ⟨nx, hnx⟩ := exists_exactPowDeg (zero_le.trans_lt hz) hx (omega_dvd_of_limit_like hlim)
  -- x has nx triples below ω^ω; reflect them strictly below x using h(ω^ω) = x!
  obtain ⟨prev, _, hprev_lt, _, hprev_info, hx_eq, _, _, _⟩ := exactPowDeg_cofinal hnx ∅
  let F : Finset O :=
    (if prev = 0 then {x, (ω : O) ^ (ω : O)} else {prev, x, (ω : O) ^ (ω : O)}) ∪
    (Finset.range nx).image (fun j => x + ((2 * j + 1 : ℕ) : O)) ∪
    (Finset.range nx).image (fun j => x + ((2 * j + 2 : ℕ) : O))
  have hadd_lt_w : ∀ m : ℕ, x + (m : O) < (ω : O) ^ (ω : O) := by
    intro m
    induction m with
    | zero => simpa using hx
    | succ m ihm =>
      obtain ⟨w, hw1, hw2⟩ := omega_pow_omega_limit_like _ ihm
      have hs : Order.succ (x + (m : O)) ≤ w := Order.succ_le_of_lt hw1
      rw [Order.succ_eq_add_one, add_assoc] at hs
      have heq : (m : O) + 1 = ((m + 1 : ℕ) : O) := by norm_cast
      rw [heq] at hs; exact hs.trans_lt hw2
  have hFlt : ∀ u ∈ F, u < y := by
    intro u hu
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hu
    rcases hu with (hu | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
    · by_cases hp0 : prev = 0
      · simp only [hp0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        exacts [hx.trans wy, wy]
      · simp only [hp0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · have hpa : u < x := by rw [hx_eq]; exact lt_add_of_pos_right u (omegaPow_pos nx)
          exact (hpa.trans hx).trans wy
        · exact hx.trans wy
        · exact wy
    · exact (hadd_lt_w _).trans wy
    · exact (hadd_lt_w _).trans wy
  obtain ⟨f, hm, hfix, hpin, _, hkeep⟩ := r F hFlt
  have mx : x ∈ F := by
    simp only [F, Finset.mem_union]; left; left
    by_cases hp0 : prev = 0 <;> simp [hp0]
  have mw : (ω : O) ^ (ω : O) ∈ F := by
    simp only [F, Finset.mem_union]; left; left
    by_cases hp0 : prev = 0 <;> simp [hp0]
  have m1 : ∀ j < nx, x + ((2 * j + 1 : ℕ) : O) ∈ F := fun j hj => by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    left; right; exact ⟨j, hj, rfl⟩
  have m2 : ∀ j < nx, x + ((2 * j + 2 : ℕ) : O) ∈ F := fun j hj => by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    right; exact ⟨j, hj, rfl⟩
  have hfx_lt : f x < x := (hm x mx _ mw hx).trans_eq (hpin mw)
  have ht_img : ∀ j < nx, T (f x) (f (x + ((2 * j + 1 : ℕ) : O))) (f (x + ((2 * j + 2 : ℕ) : O))) := by
    intro j hj
    have hzc : x + ((2 * j + 2 : ℕ) : O) < (ω : O) ^ (ω : O) := hadd_lt_w _
    have htj := (T_lt_omega_pow_omega_iff hzc).mpr ⟨nx, j, hnx, hj, rfl, rfl⟩
    exact (hkeep x mx _ (m1 j hj) _ (m2 j hj) ⟨hzc.trans wy, htj⟩).2
  have hprev_lt_fx : prev < f x := by
    by_cases hp0 : prev = 0
    · rw [hp0]
      obtain ⟨⟨w, hw⟩, _⟩ := limit_like_of_T (ht_img 0 hnx.1)
      exact zero_le.trans_lt hw
    · have mp : prev ∈ F := by
        simp only [F, Finset.mem_union]; left; left; simp [hp0]
      have hpa : prev < x := by rw [hx_eq]; exact lt_add_of_pos_right prev (omegaPow_pos nx)
      have := hm prev mp x mx hpa
      rwa [hfix prev mp hpa] at this
  have hfx_ndvd : ¬ (ω : O) ^ (nx : O) ∣ f x := by
    rcases hprev_info with hp0 | ⟨⟨q, hq⟩, heq⟩
    · rw [hp0] at hprev_lt_fx
      refine not_omegaPow_dvd_between (q := 0) (by simpa using hprev_lt_fx) ?_
      have : x = (ω : O) ^ (nx : O) := by simpa [hp0] using hx_eq
      simpa [this] using hfx_lt
    · refine not_omegaPow_dvd_between (q := q) (by rwa [← hq]) ?_
      rwa [mul_add, mul_one, ← hq, ← heq]
  have hf_lt_w : ∀ j < nx, f (x + ((2 * j + 2 : ℕ) : O)) < (ω : O) ^ (ω : O) := fun j hj =>
    ((hm _ (m2 j hj) _ mw (hadd_lt_w _)).trans_eq (hpin mw)).trans hx
  obtain ⟨m, _, hm_deg, _, _, _⟩ := (T_lt_omega_pow_omega_iff (hf_lt_w 0 hnx.1)).mp (ht_img 0 hnx.1)
  have hm_lt : m < nx := by
    by_contra! hge
    exact hfx_ndvd (dvd_trans (omegaPow_dvd_of_le hge) hm_deg.2.2.1)
  let kOf : ℕ → ℕ := fun j =>
    if hj : j < nx then
      ((T_lt_omega_pow_omega_iff (hf_lt_w j hj)).mp (ht_img j hj)).choose_spec.choose
    else 0
  have hkOf_spec : ∀ j < nx, kOf j < m ∧
      f (x + ((2 * j + 2 : ℕ) : O)) = f x + ((2 * kOf j + 2 : ℕ) : O) := by
    intro j hj
    simp only [kOf, dif_pos hj]
    have hex := (T_lt_omega_pow_omega_iff (hf_lt_w j hj)).mp (ht_img j hj)
    have hm_eq : hex.choose = m := exactPowDeg_unique hex.choose_spec.choose_spec.1 hm_deg
    exact ⟨hm_eq ▸ hex.choose_spec.choose_spec.2.1, hex.choose_spec.choose_spec.2.2.2⟩
  have hkOf_mono : ∀ i j, i < j → j < nx → kOf i < kOf j := by
    intro i j hij hj
    have hi : i < nx := hij.trans hj
    have hlt : f (x + ((2 * i + 2 : ℕ) : O)) < f (x + ((2 * j + 2 : ℕ) : O)) :=
      hm _ (m2 i hi) _ (m2 j hj) (add_nat_lt_iff.mpr (by omega))
    rw [(hkOf_spec i hi).2, (hkOf_spec j hj).2, add_nat_lt_iff] at hlt
    omega
  have hge_idx : ∀ j < nx, j ≤ kOf j := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ihj =>
      intro hj
      have h1 := ihj (by omega)
      have h2 := hkOf_mono j (j + 1) (Nat.lt_succ_self j) hj
      omega
  have hlast := hge_idx (nx - 1) (by omega)
  have hltm := (hkOf_spec (nx - 1) (by omega)).1
  omega

/-- Lower bound for `(T, F, T, F)` and `(T, T, T, F)`: `ω ^ ω < v 0`. -/
theorem omega_pow_omega_lt_of_chain {v : Fin 4 → O}
    (h012 : T (v 0) (v 1) (v 2)) (h023 : T (v 0) (v 2) (v 3)) :
    (ω : O) ^ (ω : O) < v 0 := by
  obtain ⟨x, y, _, _, ht⟩ := roof_of_chain h012 h023
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at ht; exact no_T_roof_omega_pow_omega x y ht
  · obtain ⟨n, k, hn, _, _, hceq⟩ := (T_lt_omega_pow_omega_iff hlt).mp ht
    exact not_omega_dvd_of_add_nat_pos
      (omega_dvd_of_exactPowDeg hn) (by omega)
      (hceq ▸ omega_dvd_of_limit_like (limit_like_of_T h012).2)

/-- Lower bound for `(T, T, F, F)` and `(T, T, T, F)`: `ω ^ ω < v 0`. -/
theorem omega_pow_omega_lt_of_two_roofs {v : Fin 4 → O} (hv : StrictMono v)
    (h012 : T (v 0) (v 1) (v 2)) (h013 : T (v 0) (v 1) (v 3)) :
    (ω : O) ^ (ω : O) < v 0 := by
  obtain ⟨x, y, hx0, h0y, _, ht⟩ := mid_of_two_roofs h012 h013 (hv (by decide : (2 : Fin 4) < 3))
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at ht hx0; exact no_T_mid_omega_pow_omega hx0 ht
  · have hnext : v 0 + 1 < (ω : O) ^ (ω : O) := by
      obtain ⟨w, hw1, hw2⟩ := omega_pow_omega_limit_like (v 0) hlt
      exact (Order.succ_eq_add_one (v 0) ▸ Order.succ_le_of_lt hw1).trans_lt hw2
    have hle_y : v 0 + 1 ≤ y := by
      have := Order.succ_le_of_lt h0y; rwa [Order.succ_eq_add_one] at this
    have htd : T x (v 0) (v 0 + 1) := by
      rcases eq_or_lt_of_le hle_y with rfl | hgt
      · exact ht
      · exact top_down ht (lt_add_of_pos_right _ zero_lt_one) hgt
    obtain ⟨n, k, hn, _, hbeq, _⟩ := (T_lt_omega_pow_omega_iff hnext).mp htd
    exact not_omega_dvd_of_add_nat_pos
      (omega_dvd_of_exactPowDeg hn) (by omega)
      (hbeq ▸ omega_dvd_of_limit_like (limit_like_of_T h012).2)

/-- Lower bound for `(F, F, T, T)` (`{(0,2,3), (1,2,3)}`): `ω ^ ω < v 3`. -/
theorem omega_pow_omega_lt_of_shared_top {v : Fin 4 → O} (hv : StrictMono v)
    (h023 : T (v 0) (v 2) (v 3)) (h123 : T (v 1) (v 2) (v 3)) :
    (ω : O) ^ (ω : O) < v 3 := by
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at h023; exact no_T_roof_omega_pow_omega (v 0) (v 2) h023
  · obtain ⟨n0, k0, hn0, _, hbeq0, _⟩ := (T_lt_omega_pow_omega_iff hlt).mp h023
    obtain ⟨n1, k1, hn1, _, hbeq1, _⟩ := (T_lt_omega_pow_omega_iff hlt).mp h123
    have hω0 : (ω : O) ∣ v 0 := omega_dvd_of_exactPowDeg hn0
    have hω1 : (ω : O) ∣ v 1 := omega_dvd_of_exactPowDeg hn1
    have heq := (eq_of_add_nat_eq_of_omega_dvd hω0 hω1 (hbeq0.symm.trans hbeq1)).1
    exact ne_of_lt (hv (by decide : (0 : Fin 4) < 1)) heq

end LogicUnity.CrossRepo.TriplesBelowOmegaPowOmega
