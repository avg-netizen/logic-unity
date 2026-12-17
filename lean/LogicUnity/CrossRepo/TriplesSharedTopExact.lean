import LogicUnity.CrossRepo.RoadmapTriples
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# `TRIPLES` — `ω ^ ω` Barrier, `[ω ^ ω, ω ^ ω + ω + 3]` Classification, and Exact Pointwise-Least Realization of `(F, F, T, T)`

For `ROADMAP.md` active target `TRIPLES` (explicitly excluding the shelved 4-point clique),
this standalone module (compiling against the repo as-is) establishes:
1. The `ω ^ ω` barrier theorem for `RecursiveTriples.T` on `Ordinal.{0}`:
   `T a b c → ω ^ ω ≤ c → ω ^ ω ≤ a` (no `T`-triple crosses `ω ^ ω`).
2. The complete classification of `T` on `[ω ^ ω, ω ^ ω + ω + 3]`:
   - Below `ω ^ ω + ω`: `T a b c ↔ a = ω ^ ω ∧ ∃ k, b = ω ^ ω + (2 * k + 1) ∧ c = ω ^ ω + (2 * k + 2)`.
   - No triple has roof `ω ^ ω + ω`.
   - At roof `ω ^ ω + ω + 1`: `T a b (ω ^ ω + ω + 1) ↔ a = ω ^ ω ∧ b = ω ^ ω + ω`
     (the first `T`-triple in `Ordinal.{0}` with a limit middle point).
   - No triple has roof `ω ^ ω + ω + 2`; in particular `¬ T (ω ^ ω + ω) (ω ^ ω + ω + 1) c`
     for all `c` (the first limit ordinal `a` where `T a (a + 1) (a + 2)` fails).
   - At roof `ω ^ ω + ω + 3`: both `T (ω ^ ω) (ω ^ ω + ω + 2) (ω ^ ω + ω + 3)` and
     `T (ω ^ ω + ω) (ω ^ ω + ω + 2) (ω ^ ω + ω + 3)` hold.
3. Exact realization and pointwise-leastness of the `fourLaws`-closed `Fin 4` table
   `(F, F, T, T)` (`{(0, 2, 3), (1, 2, 3)}`):
   `vFFTT = ![ω ^ ω, ω ^ ω + ω, ω ^ ω + ω + 2, ω ^ ω + ω + 3]` realizes `(F, F, T, T)`
   exactly and is pointwise `≤` every strictly increasing realization of the positive demand
   `T (v 0) (v 2) (v 3) ∧ T (v 1) (v 2) (v 3)` in `Ordinal.{0}`.
-/

namespace LogicUnity.CrossRepo.TriplesSharedTopExact
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open Ordinal

private abbrev O := Ordinal.{0}
private noncomputable abbrev W : O := (ω : O) ^ (ω : O)

/-! ## 1. General reflection lemmas and self-contained `< ω ^ ω` classification -/

private theorem limit_like_of_T {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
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

private theorem roof_of_chain {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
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

private theorem mid_of_two_roofs {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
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

private lemma omegaPow_lt_W (n : ℕ) : (ω : O) ^ (n : O) < W :=
  (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 n)

private lemma omegaPow_mul_nat_lt_succ (n M : ℕ) :
    (ω : O) ^ (n : O) * (M : O) < (ω : O) ^ ((n + 1 : ℕ) : O) := by
  rw [omegaPow_succ]
  exact (mul_lt_mul_iff_right₀ (omegaPow_pos n)).mpr (Ordinal.natCast_lt_omega0 M)

private lemma omegaPow_dvd_of_le {n m : ℕ} (h : n ≤ m) :
    (ω : O) ^ (n : O) ∣ (ω : O) ^ (m : O) := by
  refine ⟨(ω : O) ^ ((m - n : ℕ) : O), ?_⟩
  rw [← Ordinal.opow_add]
  congr 1; norm_cast; omega

private lemma dvd_add_iff_right {d a b : O} (ha : d ∣ a) : d ∣ a + b ↔ d ∣ b := by
  by_cases hd0 : d = 0
  · subst hd0
    have ha0 : a = 0 := by rcases ha with ⟨q, rfl⟩; simp
    subst ha0; simp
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
  exact ⟨rfl, Nat.cast_injective (add_left_cancel heq)⟩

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

private lemma omega_dvd_W : (ω : O) ∣ W := by
  refine ⟨(ω : O) ^ (ω : O), ?_⟩
  rw [← Ordinal.opow_one_add, Ordinal.one_add_omega0]

private lemma lt_W_iff {a : O} : a < W ↔ ∃ m : ℕ, a < (ω : O) ^ (m : O) := by
  constructor
  · intro ha
    have hnorm := Ordinal.isNormal_opow Ordinal.one_lt_omega0
    have ⟨i, hi, hai⟩ := hnorm.lt_iff_exists_lt Ordinal.isSuccLimit_omega0 |>.mp ha
    obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hi
    exact ⟨m, hai⟩
  · rintro ⟨m, hm⟩
    exact hm.trans (omegaPow_lt_W m)

private lemma W_limit_like : ∀ x < W, ∃ y, x < y ∧ y < W := by
  have hlim : Order.IsSuccLimit W :=
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_isSuccLimit Ordinal.isSuccLimit_omega0
  intro x hx
  obtain ⟨y, hy1, hy2⟩ := hlim.isSuccPrelimit.lt_iff_exists_lt.mp hx
  exact ⟨y, hy2, hy1⟩

private def exactPowDeg (a : O) (n : ℕ) : Prop :=
  1 ≤ n ∧ 0 < a ∧ (ω : O) ^ (n : O) ∣ a ∧ ¬ (ω : O) ^ ((n + 1 : ℕ) : O) ∣ a

private lemma omega_dvd_of_exactPowDeg {a : O} {n : ℕ} (h : exactPowDeg a n) : (ω : O) ∣ a :=
  dvd_trans (by simpa using omegaPow_dvd_of_le h.1) h.2.2.1

private lemma exactPowDeg_unique {a : O} {n m : ℕ}
    (hn : exactPowDeg a n) (hm : exactPowDeg a m) : n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hn.2.2.2 (dvd_trans (omegaPow_dvd_of_le (Nat.succ_le_of_lt hlt)) hm.2.2.1)
  · exact hm.2.2.2 (dvd_trans (omegaPow_dvd_of_le (Nat.succ_le_of_lt hgt)) hn.2.2.1)

private lemma exists_exactPowDeg {a : O} (ha0 : 0 < a) (ha : a < W) (hdvd : (ω : O) ∣ a) :
    ∃ n : ℕ, exactPowDeg a n := by
  classical
  have hex_not : ∃ m : ℕ, ¬ (ω : O) ^ (m : O) ∣ a := by
    obtain ⟨m, hm⟩ := lt_W_iff.mp ha
    refine ⟨m, ?_⟩
    rintro ⟨q, rfl⟩
    rcases eq_or_ne q 0 with rfl | hq0
    · simp at ha0
    · have hge : (ω : O) ^ (m : O) ≤ (ω : O) ^ (m : O) * q :=
        (mul_one ((ω : O) ^ (m : O))).symm.trans_le
          (mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hq0)) _)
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
  · exact not_not.mp (Nat.find_min hex_not (by omega : m - 1 < m))
  · have heq : m - 1 + 1 = m := by omega
    rwa [heq]

private lemma exactPowDeg_omegaPow {n : ℕ} (hn : 1 ≤ n) :
    exactPowDeg ((ω : O) ^ (n : O)) n := by
  refine ⟨hn, omegaPow_pos n, dvd_refl _, ?_⟩
  rintro ⟨q, hq⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [mul_zero] at hq; exact omegaPow_ne_zero n hq
  · have hge : (ω : O) ^ ((n + 1 : ℕ) : O) ≤ (ω : O) ^ ((n + 1 : ℕ) : O) * q := by
      simpa using mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hq0)) _
    rw [← hq] at hge
    exact not_lt_of_ge hge (omegaPow_lt_omegaPow_of_lt (Nat.lt_succ_self n))

private lemma exactPowDeg_cofinal {a : O} {n : ℕ} (h : exactPowDeg a n) (F : Finset O) :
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
    exact hndvd ⟨q, by rw [omegaPow_succ, mul_assoc, hp]⟩
  have hp_mod_pos : 0 < p % ω := by
    by_contra! h0
    have hz : p % ω = 0 := le_antisymm h0 zero_le
    exact hp_not_dvd ⟨p / ω, by have := (Ordinal.div_add_mod p ω).symm; rwa [hz, add_zero] at this⟩
  obtain ⟨kp, hkp⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt p Ordinal.omega0_ne_zero)
  have hkp_pos : 0 < kp := by
    by_contra! h0
    have hkp0 : kp = 0 := by omega
    rw [hkp0, Nat.cast_zero] at hkp
    exact ne_of_gt hp_mod_pos hkp
  let q : O := ω * (p / ω) + ((kp - 1 : ℕ) : O)
  have hp_eq : p = q + 1 := by
    have h := (Ordinal.div_add_mod p ω).symm
    rw [hkp] at h; rw [h]; simp only [q, add_assoc]; congr 1; norm_cast; omega
  let prev : O := (ω : O) ^ (n : O) * q
  have ha_eq : a = prev + (ω : O) ^ (n : O) := by rw [hp, hp_eq, mul_add, mul_one]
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
  refine ⟨prev, b, hprev_lt_b, hb_lt_a, Or.inr ⟨⟨q, rfl⟩, ha_eq⟩, ha_eq, ?_, ?_, ?_⟩
  · intro x hx hlt
    by_cases hge : prev ≤ x
    · have hxG : x ∈ G := Finset.mem_filter.mpr ⟨hx, hge, hlt⟩
      have hxm := hex_M x hxG
      have hle_sup := Finset.le_sup (f := fun x =>
        if hx : ∃ m : ℕ, x < prev + (ω : O) ^ ((n - 1 : ℕ) : O) * (m : O) then hx.choose else 1) hxG
      have hleM : hxm.choose ≤ M := by
        rw [dif_pos hxm] at hle_sup
        exact hle_sup.trans (le_max_right _ _)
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
        rw [heq]; exact Ordinal.natCast_lt_omega0 (M + j))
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
    · exact (dvd_add_iff_right (dvd_trans (omegaPow_dvd_of_le (by omega : n - 1 ≤ n)) ⟨q, rfl⟩)).mpr
        ⟨(M : O), rfl⟩
    · have hn' : n - 1 + 1 = n := by omega
      rw [hn']
      exact not_omegaPow_dvd_between hprev_lt_b (by rwa [mul_add, mul_one, ← ha_eq])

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

private lemma lt_add_omega_iff {a x : O} :
    x < a + ω ↔ x < a ∨ ∃ j : ℕ, x = a + (j : O) := by
  constructor
  · intro h
    by_cases hx : x < a
    · exact Or.inl hx
    · push Not at hx
      right
      have hsub : x - a < ω := by
        by_contra! hge
        have : a + ω ≤ a + (x - a) := (add_le_add_iff_left a).mpr hge
        rw [Ordinal.add_sub_cancel_of_le hx] at this
        exact not_lt_of_ge this h
      obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp hsub
      exact ⟨j, by rw [← hj, Ordinal.add_sub_cancel_of_le hx]⟩
  · rintro (hx | ⟨j, rfl⟩)
    · exact hx.trans_le le_self_add
    · exact (add_lt_add_iff_left a).mpr (Ordinal.natCast_lt_omega0 j)

private theorem T_lt_W_iff {a b c : O} (hc : c < W) :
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
      have hb_lt : b < a + ((2 * n : ℕ) : O) := by
        by_contra! hge
        have hlt_c : a + ((2 * n : ℕ) : O) < c := hge.trans_lt bc
        rcases eq_or_lt_of_le hge with heq | hgt
        · have hprev : T a (a + ((2 * (n - 1) + 1 : ℕ) : O)) b := by
            have h2n : 2 * (n - 1) + 2 = 2 * n := by omega
            exact (ih b bc (bc.trans hc)).mpr ⟨n, n - 1, hn, by omega, rfl, by rw [← heq, h2n]⟩
          exact h_no_roof_a (roof_of_chain hprev h)
        · obtain ⟨prev, _, hprev_lt, _, hprev_info, ha_eq, _, _, _⟩ := exactPowDeg_cofinal hn ∅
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
            · exact (add_nat_lt_iff.mpr (by omega : 2 * j + 1 < 2 * n)).trans hlt_c
            · exact ((add_le_add_iff_left a).mpr (Nat.cast_le.mpr (by omega : 2 * j + 2 ≤ 2 * n))).trans_lt hlt_c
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
              have h0lt : a + ((2 : ℕ) : O) < c :=
                ((add_le_add_iff_left a).mpr (Nat.cast_le.mpr (by omega : 2 ≤ 2 * n))).trans_lt hlt_c
              have h0 := (ih _ h0lt (h0lt.trans hc)).mpr ⟨n, 0, hn, by omega, rfl, rfl⟩
              obtain ⟨⟨w, hw⟩, _⟩ := limit_like_of_T (hkeep a ma _ (m1 0 hn1) _ (m2 0 hn1) ⟨h0lt, h0⟩).2
              exact zero_le.trans_lt hw
            · have mp : prev ∈ F := by
                simp only [F, Finset.mem_union]; left; left; simp [hp0]
              have hpa : prev < a := by rw [ha_eq]; exact lt_add_of_pos_right prev (omegaPow_pos n)
              have := hm prev mp a ma hpa
              rwa [hfix prev mp hpa] at this
          have hfa_ndvd : ¬ (ω : O) ^ (n : O) ∣ f a := by
            rcases hprev_info with hp0 | ⟨⟨q, hq⟩, heq⟩
            · rw [hp0] at hprev_lt_fa
              refine not_omegaPow_dvd_between (q := 0) (by simpa using hprev_lt_fa) ?_
              have : a = (ω : O) ^ (n : O) := by simpa [hp0] using ha_eq
              simpa [this] using hfa_lt
            · refine not_omegaPow_dvd_between (q := q) (by rwa [← hq]) ?_
              rwa [mul_add, mul_one, ← hq, ← heq]
          have ht_img : ∀ j < n, T (f a) (f (a + ((2 * j + 1 : ℕ) : O))) (f (a + ((2 * j + 2 : ℕ) : O))) := by
            intro j hj
            have hle_j : a + ((2 * j + 2 : ℕ) : O) ≤ a + ((2 * n : ℕ) : O) :=
              (add_le_add_iff_left a).mpr (Nat.cast_le.mpr (by omega))
            have hzc : a + ((2 * j + 2 : ℕ) : O) < c := lt_of_le_of_lt (le_trans hle_j hge) bc
            have htj := (ih _ hzc (hzc.trans hc)).mpr ⟨n, j, hn, hj, rfl, rfl⟩
            exact (hkeep a ma _ (m1 j hj) _ (m2 j hj) ⟨hzc, htj⟩).2
          have hf_lt_c : ∀ j < n, f (a + ((2 * j + 2 : ℕ) : O)) < c := fun j hj => by
            have hlt_b : a + ((2 * j + 2 : ℕ) : O) < b :=
              ((add_le_add_iff_left a).mpr (Nat.cast_le.mpr (by omega : 2 * j + 2 ≤ 2 * n))).trans_lt hgt
            exact ((hm _ (m2 j hj) b mb hlt_b).trans_eq (hpin mb)).trans (ab.trans bc)
          obtain ⟨m, _, hm_deg, _, _, _⟩ := (ih _ (hf_lt_c 0 hn1) ((hf_lt_c 0 hn1).trans hc)).mp (ht_img 0 hn1)
          have hm_lt_n : m < n := by
            by_contra! hge_m
            exact hfa_ndvd (dvd_trans (omegaPow_dvd_of_le hge_m) hm_deg.2.2.1)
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
            exact ⟨hm_eq ▸ hex.choose_spec.choose_spec.2.1, hex.choose_spec.choose_spec.2.2.2⟩
          have hkOf_mono : ∀ i j, i < j → j < n → kOf i < kOf j := by
            intro i j hij hj
            have hi : i < n := hij.trans hj
            have hlt : f (a + ((2 * i + 2 : ℕ) : O)) < f (a + ((2 * j + 2 : ℕ) : O)) :=
              hm _ (m2 i hi) _ (m2 j hj) (add_nat_lt_iff.mpr (by omega))
            rw [(hkOf_spec i hi).2, (hkOf_spec j hj).2, add_nat_lt_iff] at hlt; omega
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
      rcases lt_add_nat_iff.mp hb_lt with hba | ⟨r_off, hr_lt, rfl⟩
      · exact absurd hba (not_lt_of_ge ab.le)
      have hr_pos : 1 ≤ r_off := by
        by_contra! h0
        have hr0 : r_off = 0 := by omega
        rw [hr0, Nat.cast_zero, add_zero] at ab; exact lt_irrefl _ ab
      have hr_odd : r_off % 2 = 1 := by
        by_contra hne
        let j : ℕ := r_off / 2 - 1
        have h2j : 2 * j + 2 = r_off := by omega
        have hprev : T a (a + ((2 * j + 1 : ℕ) : O)) (a + (r_off : O)) :=
          (ih _ bc (bc.trans hc)).mpr ⟨n, j, hn, by omega, rfl, by rw [h2j]⟩
        exact h_no_roof_a (roof_of_chain hprev h)
      let k : ℕ := r_off / 2
      have hk_lt : k < n := by omega
      have hr_eq : r_off = 2 * k + 1 := by omega
      rw [hr_eq] at h ab bc h_no_mid_a ⊢
      have hle_c : a + ((2 * k + 2 : ℕ) : O) ≤ c := by
        have hs : Order.succ (a + ((2 * k + 1 : ℕ) : O)) ≤ c := Order.succ_le_of_lt bc
        rw [Order.succ_eq_add_one, add_assoc] at hs
        have heq : ((2 * k + 1 : ℕ) : O) + 1 = ((2 * k + 2 : ℕ) : O) := by norm_cast
        rwa [heq] at hs
      have heq_c : c = a + ((2 * k + 2 : ℕ) : O) := by
        refine le_antisymm ?_ hle_c
        by_contra! hgt
        exact h_no_mid_a (mid_of_two_roofs (top_down h (add_nat_lt_iff.mpr (by omega)) hgt) h hgt)
      exact ⟨n, k, hn, hk_lt, rfl, heq_c⟩
    · rintro ⟨n, k, hn, hk, rfl, rfl⟩
      have hab : a < a + ((2 * k + 1 : ℕ) : O) :=
        lt_add_of_pos_right a (by exact_mod_cast (by omega : 0 < 2 * k + 1))
      have hbc : a + ((2 * k + 1 : ℕ) : O) < a + ((2 * k + 2 : ℕ) : O) :=
        add_nat_lt_iff.mpr (by omega)
      refine (unfold_T _ _ _).mpr ⟨hab, hbc, ?_⟩
      intro F hF
      obtain ⟨_, b, _, _, _, _, hF_lt, hb_add_lt, hb_deg⟩ := exactPowDeg_cofinal hn F
      let h : O → O := fun x =>
        if x < a then x
        else if x = a + ((2 * k + 1 : ℕ) : O) then a
        else b + (x - a)
      have hval : ∀ j : ℕ, j < 2 * k + 1 → h (a + (j : O)) = b + (j : O) := by
        intro j hj
        have hna : ¬ a + (j : O) < a := not_lt_of_ge le_self_add
        have hne : a + (j : O) ≠ a + ((2 * k + 1 : ℕ) : O) := add_nat_ne_of_ne (by omega)
        simp only [h, hna, hne, ↓reduceIte, Ordinal.add_sub_cancel]
      have hpin_eq : h (a + ((2 * k + 1 : ℕ) : O)) = a := by simp [h]
      refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases lt_add_nat_iff.mp (hF x hx) with hxlt | ⟨jx, hjx, rfl⟩
        · rcases lt_add_nat_iff.mp (hF y hy) with hylt | ⟨jy, hjy, rfl⟩
          · simpa [h, hxlt, hylt] using hxy
          · by_cases htop : jy = 2 * k + 1
            · subst htop; rw [show h x = x by simp [h, hxlt], hpin_eq]; exact hxlt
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
          simp only [h, hxlt, hylt, hzlt, ↓reduceIte]; exact ⟨hzc, ht⟩
        · obtain ⟨nx, kx, hnx, hkx, hyeq, hzeq⟩ := (ih z hzc (hzc.trans hc)).mp ht
          have hx_ge : a ≤ x := by
            by_contra! hxlt
            rcases lt_add_nat_iff.mp hzc with hzl | ⟨jz, _, hz_eq⟩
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
                exact not_omega_dvd_of_add_nat_pos (omega_dvd_of_exactPowDeg hn) (by omega)
                  (omega_dvd_of_exactPowDeg hnx)
          have hnx_eq : nx = n := exactPowDeg_unique (hx_eq ▸ hnx) hn
          rw [hx_eq] at ht hyeq hzeq hnx
          rw [hnx_eq] at hkx
          have hkx_lt : kx < k := by rw [hzeq, add_nat_lt_iff] at hzc; omega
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

private lemma omegaPow_add_nat_lt_W {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (ω : O) ^ (n : O) + (m : O) < W := by
  have h1 : (ω : O) ^ (n : O) + (m : O) < (ω : O) ^ ((n + 1 : ℕ) : O) := by
    have h2 := omegaPow_mul_nat_lt_succ n 2
    have hadd : (ω : O) ^ (n : O) + (m : O) < (ω : O) ^ (n : O) + (ω : O) ^ (n : O) :=
      (add_lt_add_iff_left _).mpr ((Ordinal.natCast_lt_omega0 m).trans_le
        (by simpa using omegaPow_le_omegaPow_of_le hn))
    have hmul : (ω : O) ^ (n : O) + (ω : O) ^ (n : O) = (ω : O) ^ (n : O) * ((2 : ℕ) : O) := by
      rw [Nat.cast_two, (by norm_num : (2 : O) = 1 + 1), mul_add, mul_one]
    exact (hmul ▸ hadd).trans h2
  exact h1.trans (omegaPow_lt_W (n + 1))

private lemma T_omega_pow_nat_of_lt {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    T ((ω : O) ^ (n : O)) ((ω : O) ^ (n : O) + ((2 * k + 1 : ℕ) : O))
      ((ω : O) ^ (n : O) + ((2 * k + 2 : ℕ) : O)) :=
  (T_lt_W_iff (omegaPow_add_nat_lt_W hn (2 * k + 2))).mpr
    ⟨n, k, exactPowDeg_omegaPow hn, hk, rfl, rfl⟩

private lemma no_T_roof_W (a b : O) : ¬ T a b W := by
  intro h
  obtain ⟨_, bc, _⟩ := (unfold_T a b _).mp h
  have h1 : b + 1 < W := by
    obtain ⟨y, hy1, hy2⟩ := W_limit_like b bc
    exact (Order.succ_eq_add_one b ▸ Order.succ_le_of_lt hy1).trans_lt hy2
  have h2 : b + 2 < W := by
    obtain ⟨y, hy1, hy2⟩ := W_limit_like (b + 1) h1
    have hs : Order.succ (b + 1) ≤ y := Order.succ_le_of_lt hy1
    rw [Order.succ_eq_add_one, add_assoc, (by norm_num : (1 : O) + 1 = 2)] at hs
    exact hs.trans_lt hy2
  obtain ⟨_, k1, _, _, hbeq1, hceq1⟩ := (T_lt_W_iff h1).mp (top_down h (lt_add_of_pos_right b zero_lt_one) h1)
  obtain ⟨_, k2, _, _, hbeq2, hceq2⟩ := (T_lt_W_iff h2).mp (top_down h (lt_add_of_pos_right b (by norm_num : (0 : O) < 2)) h2)
  have hk : k1 = k2 := by
    have := Nat.cast_injective (add_left_cancel (hbeq1.symm.trans hbeq2))
    omega
  subst hk
  have hbad : (1 : O) = 2 := add_left_cancel (hceq1.trans hceq2.symm)
  norm_num at hbad

/-! ## 2. The `ω ^ ω` barrier theorem (`T a b c → W ≤ c → W ≤ a`) -/

/-- No `T`-triple in `Ordinal.{0}` has `a < ω ^ ω ≤ b`. -/
theorem no_T_cross_W_mid {a b c : O} (ha : a < W) (hb : W ≤ b) : ¬ T a b c := by
  classical
  intro h
  obtain ⟨_, bc, r⟩ := (unfold_T a b c).mp h
  obtain ⟨N0, hN0⟩ := lt_W_iff.mp ha
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left _ _
  have ha_lt_N : a < (ω : O) ^ (N : O) :=
    hN0.trans_le (omegaPow_le_omegaPow_of_le (le_max_right _ _))
  let F : Finset O :=
    {(ω : O) ^ (N : O), b} ∪
    (Finset.range N).image (fun j => (ω : O) ^ (N : O) + ((2 * j + 1 : ℕ) : O)) ∪
    (Finset.range N).image (fun j => (ω : O) ^ (N : O) + ((2 * j + 2 : ℕ) : O))
  have hFlt : ∀ x ∈ F, x < c := by
    intro x hx
    simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ((rfl | rfl) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩
    · exact lt_trans (lt_of_lt_of_le (omegaPow_lt_W N) hb) bc
    · exact bc
    · exact lt_trans (lt_of_lt_of_le (omegaPow_add_nat_lt_W hN1 (2 * j + 1)) hb) bc
    · exact lt_trans (lt_of_lt_of_le (omegaPow_add_nat_lt_W hN1 (2 * j + 2)) hb) bc
  obtain ⟨f, hm, _, hpin, _, hkeep⟩ := r F hFlt
  have mN : (ω : O) ^ (N : O) ∈ F := by simp [F]
  have mb : b ∈ F := by simp [F]
  have m1 : ∀ j < N, (ω : O) ^ (N : O) + ((2 * j + 1 : ℕ) : O) ∈ F := fun j hj => by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    left; right; exact ⟨j, hj, rfl⟩
  have m2 : ∀ j < N, (ω : O) ^ (N : O) + ((2 * j + 2 : ℕ) : O) ∈ F := fun j hj => by
    simp only [F, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    right; exact ⟨j, hj, rfl⟩
  have hfN_lt_a : f ((ω : O) ^ (N : O)) < a :=
    (hm _ mN b mb ((omegaPow_lt_W N).trans_le hb)).trans_eq (hpin mb)
  have hf_lt_W : ∀ j < N, f ((ω : O) ^ (N : O) + ((2 * j + 2 : ℕ) : O)) < W := fun j hj =>
    ((hm _ (m2 j hj) b mb ((omegaPow_add_nat_lt_W hN1 _).trans_le hb)).trans_eq (hpin mb)).trans ha
  have ht_img : ∀ j < N,
      T (f ((ω : O) ^ (N : O)))
        (f ((ω : O) ^ (N : O) + ((2 * j + 1 : ℕ) : O)))
        (f ((ω : O) ^ (N : O) + ((2 * j + 2 : ℕ) : O))) := fun j hj =>
    (hkeep _ mN _ (m1 j hj) _ (m2 j hj)
      ⟨lt_trans (lt_of_lt_of_le (omegaPow_add_nat_lt_W hN1 _) hb) bc,
        T_omega_pow_nat_of_lt hN1 hj⟩).2
  obtain ⟨m, _, hm_deg, _, _, _⟩ :=
    (T_lt_W_iff (hf_lt_W 0 hN1)).mp (ht_img 0 hN1)
  let kOf : ℕ → ℕ := fun j =>
    if hj : j < N then
      ((T_lt_W_iff (hf_lt_W j hj)).mp (ht_img j hj)).choose_spec.choose
    else 0
  have hkOf_spec : ∀ j < N, kOf j < m ∧
      f ((ω : O) ^ (N : O) + ((2 * j + 2 : ℕ) : O)) =
        f ((ω : O) ^ (N : O)) + ((2 * kOf j + 2 : ℕ) : O) := by
    intro j hj
    simp only [kOf, dif_pos hj]
    have hex := (T_lt_W_iff (hf_lt_W j hj)).mp (ht_img j hj)
    have hm_eq : hex.choose = m := exactPowDeg_unique hex.choose_spec.choose_spec.1 hm_deg
    exact ⟨hm_eq ▸ hex.choose_spec.choose_spec.2.1, hex.choose_spec.choose_spec.2.2.2⟩
  have hkOf_mono : ∀ i j, i < j → j < N → kOf i < kOf j := by
    intro i j hij hj
    have hi : i < N := hij.trans hj
    have hlt := hm _ (m2 i hi) _ (m2 j hj) (add_nat_lt_iff.mpr (by omega))
    rw [(hkOf_spec i hi).2, (hkOf_spec j hj).2, add_nat_lt_iff] at hlt
    omega
  have hge_idx : ∀ j < N, j ≤ kOf j := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ihj =>
      intro hj
      have h1 := ihj (by omega)
      have h2 := hkOf_mono j (j + 1) (Nat.lt_succ_self j) hj
      omega
  have hm_ge_N : N ≤ m := by
    have h1 := hge_idx (N - 1) (by omega)
    have h2 := (hkOf_spec (N - 1) (by omega)).1
    omega
  obtain ⟨q, hq⟩ := dvd_trans (omegaPow_dvd_of_le hm_ge_N) hm_deg.2.2.1
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact ne_of_gt hm_deg.2.1 hq
  have hge_fN : (ω : O) ^ (N : O) ≤ f ((ω : O) ^ (N : O)) := by
    rw [hq]
    exact (mul_one _).symm.trans_le
      (mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hq0)) _)
  exact not_lt_of_ge hge_fN (hfN_lt_a.trans ha_lt_N)

/-- **The `ω ^ ω` barrier theorem:** no `T`-triple crosses `ω ^ ω` from below. -/
theorem omega_pow_omega_barrier {a b c : O} (h : T a b c) (hc : W ≤ c) : W ≤ a := by
  by_contra! ha
  by_cases hb : W ≤ b
  · exact no_T_cross_W_mid ha hb h
  · push Not at hb
    rcases eq_or_lt_of_le hc with rfl | hgt
    · exact no_T_roof_W a b h
    · exact no_T_roof_W a b (top_down h hb hgt)

/-- Corollary: `ω ^ ω` is never a middle point of an earlier `T`-triple. -/
theorem no_T_mid_W {x y : O} (hx : x < W) : ¬ T x W y :=
  no_T_cross_W_mid hx le_rfl

/-! ## 3. Exact classification of `T` on `[W, W + ω]` -/

private lemma exists_nat_pow_above (F : Finset O) (minN : ℕ) :
    ∃ N : ℕ, minN ≤ N ∧ ∀ x ∈ F, x < W → x < (ω : O) ^ (N : O) := by
  classical
  let G := F.filter (· < W)
  let N : ℕ := max minN (G.sup (fun x => if hx : x < W then (lt_W_iff.mp hx).choose else 0))
  refine ⟨N, le_max_left _ _, ?_⟩
  intro x hx hxW
  have hxG : x ∈ G := Finset.mem_filter.mpr ⟨hx, hxW⟩
  have hle := Finset.le_sup (f := fun x => if hx : x < W then (lt_W_iff.mp hx).choose else 0) hxG
  rw [dif_pos hxW] at hle
  have hleN : (lt_W_iff.mp hxW).choose ≤ N := hle.trans (le_max_right _ _)
  exact (lt_W_iff.mp hxW).choose_spec.trans_le (omegaPow_le_omegaPow_of_le hleN)

private lemma exists_nat_offset_above (F : Finset O) :
    ∃ K : ℕ, ∀ j : ℕ, W + (j : O) ∈ F → j < 2 * K + 1 := by
  classical
  let G := F.filter (fun x => W ≤ x ∧ x < W + ω)
  let M : ℕ := G.sup (fun x => if hx : ∃ j : ℕ, x = W + (j : O) then hx.choose else 0)
  refine ⟨M + 1, ?_⟩
  intro j hj
  have hjG : W + (j : O) ∈ G := Finset.mem_filter.mpr
    ⟨hj, le_self_add, (add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 j)⟩
  have hle := Finset.le_sup
    (f := fun x => if hx : ∃ j : ℕ, x = W + (j : O) then hx.choose else 0) hjG
  have hex : ∃ j' : ℕ, W + (j : O) = W + (j' : O) := ⟨j, rfl⟩
  rw [dif_pos hex] at hle
  have hjeq : hex.choose = j := Nat.cast_injective (add_left_cancel hex.choose_spec.symm)
  rw [hjeq] at hle
  omega

/-- Exact classification of `T` on `[W, W + ω)`. -/
theorem T_W_lt_W_add_omega_iff {a b c : O} (hW : W ≤ c) (hc : c < W + ω) :
    T a b c ↔ a = W ∧ ∃ k : ℕ,
      b = W + ((2 * k + 1 : ℕ) : O) ∧ c = W + ((2 * k + 2 : ℕ) : O) := by
  classical
  -- Prove by strong induction on the finite offset p where c = W + p
  rcases lt_add_omega_iff.mp hc with hlt | ⟨p, rfl⟩
  · exact absurd hlt (not_lt_of_ge hW)
  induction p using Nat.strong_induction_on generalizing a b with
  | h p ih =>
    constructor
    · intro h
      have ha_ge : W ≤ a := omega_pow_omega_barrier h hW
      obtain ⟨ab, bc, _⟩ := (unfold_T a b _).mp h
      have ha_lt : a < W + (p : O) := ab.trans bc
      have ha_eq : a = W := by
        rcases lt_add_nat_iff.mp ha_lt with hlt | ⟨j, _, rfl⟩
        · exact absurd hlt (not_lt_of_ge ha_ge)
        · by_cases hj0 : j = 0
          · subst hj0; simp
          · exfalso
            exact not_omega_dvd_of_add_nat_pos omega_dvd_W (by omega)
              (omega_dvd_of_limit_like (limit_like_of_T h).2)
      subst ha_eq
      rcases lt_add_nat_iff.mp bc with hlt | ⟨m, hm_lt, rfl⟩
      · exact absurd hlt (not_lt_of_ge ab.le)
      have hm_pos : 1 ≤ m := by
        by_contra! h0
        have hm0 : m = 0 := by omega
        rw [hm0, Nat.cast_zero, add_zero] at ab; exact lt_irrefl _ ab
      -- First prove p = m + 1 via mid_of_two_roofs + no_T_mid_W
      have hp_eq : p = m + 1 := by
        by_contra hne
        have hlt2 : W + ((m + 1 : ℕ) : O) < W + (p : O) := add_nat_lt_iff.mpr (by omega)
        have htd : T W (W + (m : O)) (W + ((m + 1 : ℕ) : O)) :=
          top_down h (add_nat_lt_iff.mpr (by omega)) hlt2
        obtain ⟨x, y, hxW, _, _, hmid⟩ := mid_of_two_roofs htd h hlt2
        exact no_T_mid_W hxW hmid
      subst hp_eq
      -- Next prove m is odd via roof_of_chain + no_T_roof_W
      have hm_odd : m % 2 = 1 := by
        by_contra hne
        let k : ℕ := m / 2 - 1
        have h2k : 2 * k + 2 = m := by omega
        have hprev : T W (W + ((2 * k + 1 : ℕ) : O)) (W + (m : O)) := by
          have hm_lt_W : W + (m : O) < W + ω := (add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 m)
          exact (ih m (by omega) le_self_add hm_lt_W).mpr ⟨rfl, k, rfl, by rw [h2k]⟩
        obtain ⟨x, y, _, _, hroof⟩ := roof_of_chain hprev h
        exact no_T_roof_W x y hroof
      exact ⟨rfl, m / 2, by congr 2; omega, by congr 2; omega⟩
    · rintro ⟨rfl, k, rfl, hceq⟩
      have hp_eq : p = 2 * k + 2 := Nat.cast_injective (add_left_cancel hceq)
      subst hp_eq
      have hab : W < W + ((2 * k + 1 : ℕ) : O) :=
        lt_add_of_pos_right W (by exact_mod_cast (by omega : 0 < 2 * k + 1))
      have hbc : W + ((2 * k + 1 : ℕ) : O) < W + ((2 * k + 2 : ℕ) : O) :=
        add_nat_lt_iff.mpr (by omega)
      refine (unfold_T _ _ _).mpr ⟨hab, hbc, ?_⟩
      intro F hF
      obtain ⟨N, hN_ge, hN_above⟩ := exists_nat_pow_above F (k + 1)
      have hN1 : 1 ≤ N := by omega
      let h : O → O := fun x =>
        if x < W then x
        else if x = W + ((2 * k + 1 : ℕ) : O) then W
        else (ω : O) ^ (N : O) + (x - W)
      have hval : ∀ j : ℕ, j < 2 * k + 1 → h (W + (j : O)) = (ω : O) ^ (N : O) + (j : O) := by
        intro j hj
        have h1 : ¬ W + (j : O) < W := not_lt_of_ge le_self_add
        have h2 : W + (j : O) ≠ W + ((2 * k + 1 : ℕ) : O) := add_nat_ne_of_ne (by omega)
        simp only [h, h1, h2, ↓reduceIte, Ordinal.add_sub_cancel]
      have hpin_eq : h (W + ((2 * k + 1 : ℕ) : O)) = W := by simp [h]
      refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        rcases lt_add_nat_iff.mp (hF x hx) with hxlt | ⟨jx, hjx, rfl⟩
        · rcases lt_add_nat_iff.mp (hF y hy) with hylt | ⟨jy, hjy, rfl⟩
          · simpa [h, hxlt, hylt] using hxy
          · by_cases htop : jy = 2 * k + 1
            · subst htop; rw [show h x = x by simp [h, hxlt], hpin_eq]; exact hxlt
            · rw [show h x = x by simp [h, hxlt], hval jy (by omega)]
              exact (hN_above x hx hxlt).trans_le le_self_add
        · rcases lt_add_nat_iff.mp (hF y hy) with hylt | ⟨jy, hjy, rfl⟩
          · exact absurd hxy (not_lt_of_ge (hylt.le.trans le_self_add))
          · have hlt : jx < jy := add_nat_lt_iff.mp hxy
            rw [hval jx (by omega)]
            by_cases htop : jy = 2 * k + 1
            · subst htop; rw [hpin_eq]; exact omegaPow_add_nat_lt_W hN1 jx
            · rw [hval jy (by omega)]; exact add_nat_lt_iff.mpr hlt
      · intro x _ hxlt; simp [h, hxlt]
      · intro _; exact hpin_eq
      · intro x hx
        rcases lt_add_nat_iff.mp (hF x hx) with hxlt | ⟨jx, hjx, rfl⟩
        · simp only [h, hxlt, ↓reduceIte]; exact hxlt.trans hab
        · by_cases htop : jx = 2 * k + 1
          · subst htop; rw [hpin_eq]; exact hab
          · rw [hval jx (by omega)]; exact (omegaPow_add_nat_lt_W hN1 jx).trans hab
      · intro x _ y _ z _ ⟨hzc, ht⟩
        by_cases hzlt : z < W
        · have hxlt : x < W :=
            (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hzlt
          have hylt : y < W := ((unfold_T _ _ _).mp ht).2.1.trans hzlt
          simp only [h, hxlt, hylt, hzlt, ↓reduceIte]; exact ⟨hzc, ht⟩
        · push Not at hzlt
          rcases lt_add_nat_iff.mp hzc with hzW | ⟨pz, hpz, rfl⟩
          · exact absurd hzW (not_lt_of_ge hzlt)
          have hpz_lt_W : W + (pz : O) < W + ω := (add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 pz)
          obtain ⟨rfl, r, rfl, hzeq⟩ := (ih pz hpz le_self_add hpz_lt_W).mp ht
          have hpz_eq : pz = 2 * r + 2 := Nat.cast_injective (add_left_cancel hzeq)
          subst hpz_eq
          have hr_lt_k : r < k := by omega
          have h0 := hval 0 (by omega); simp only [Nat.cast_zero, add_zero] at h0
          have h1 := hval (2 * r + 1) (by omega)
          have h2 := hval (2 * r + 2) (by omega)
          rw [h0, h1, h2]
          exact ⟨(omegaPow_add_nat_lt_W hN1 _).trans (hab.trans hbc),
            T_omega_pow_nat_of_lt hN1 (by omega)⟩

/-- Convenience specialization: `T W (W + 2k + 1) (W + 2k + 2)` holds for every `k : ℕ`. -/
theorem T_W_add_odd_even (k : ℕ) :
    T W (W + ((2 * k + 1 : ℕ) : O)) (W + ((2 * k + 2 : ℕ) : O)) :=
  (T_W_lt_W_add_omega_iff le_self_add
    ((add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 _))).mpr ⟨rfl, k, rfl, rfl⟩

/-- No `T`-triple has roof `ω ^ ω + ω`. -/
theorem no_T_roof_W_add_omega (a b : O) : ¬ T a b (W + ω) := by
  intro h
  have ha_ge : W ≤ a := omega_pow_omega_barrier h le_self_add
  obtain ⟨ab, bc, _⟩ := (unfold_T a b _).mp h
  rcases lt_add_omega_iff.mp bc with hbW | ⟨m, rfl⟩
  · exact absurd hbW (not_lt_of_ge (ha_ge.trans ab.le))
  have hlt2 : W + ((m + 2 : ℕ) : O) < W + ω :=
    (add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 (m + 2))
  have htd : T a (W + (m : O)) (W + ((m + 2 : ℕ) : O)) :=
    top_down h (add_nat_lt_iff.mpr (by omega)) hlt2
  obtain ⟨rfl, k, hbeq, hceq⟩ := (T_W_lt_W_add_omega_iff le_self_add hlt2).mp htd
  have h1 : m = 2 * k + 1 := Nat.cast_injective (add_left_cancel hbeq)
  have h2 : m + 2 = 2 * k + 2 := Nat.cast_injective (add_left_cancel hceq)
  omega

/-! ## 4. Exact classification of `T` at roofs `W + ω + 1` and `W + ω + 2` -/

/-- The first `T`-triple in `Ordinal.{0}` with a limit middle point:
    `T (ω ^ ω) (ω ^ ω + ω) (ω ^ ω + ω + 1)`. -/
theorem T_W_Womega_Womega1 : T W (W + ω) (W + ω + 1) := by
  classical
  have hab : W < W + ω := lt_add_of_pos_right W Ordinal.omega0_pos
  have hbc : W + ω < W + ω + 1 := lt_add_of_pos_right (W + ω) zero_lt_one
  refine (unfold_T _ _ _).mpr ⟨hab, hbc, ?_⟩
  intro F hF
  obtain ⟨K, hK⟩ := exists_nat_offset_above F
  obtain ⟨N, hN_ge, hN_above⟩ := exists_nat_pow_above F (K + 1)
  have hN1 : 1 ≤ N := by omega
  let h : O → O := fun x =>
    if x < W then x
    else if x < W + ω then (ω : O) ^ (N : O) + (x - W)
    else W
  have hval : ∀ j : ℕ, h (W + (j : O)) = (ω : O) ^ (N : O) + (j : O) := fun j => by
    have h1 : ¬ W + (j : O) < W := not_lt_of_ge le_self_add
    have h2 : W + (j : O) < W + ω := (add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 j)
    simp only [h, h1, h2, ↓reduceIte, Ordinal.add_sub_cancel]
  have hpin_eq : h (W + ω) = W := by
    have h1 : ¬ W + ω < W := not_lt_of_ge le_self_add
    have h2 : ¬ W + ω < W + ω := lt_irrefl _
    simp only [h, h1, h2, ↓reduceIte]
  have hcases : ∀ x ∈ F, x < W ∨ (∃ j : ℕ, x = W + (j : O)) ∨ x = W + ω := by
    intro x hx
    have hle : x ≤ W + ω := by
      have := hF x hx; rwa [← Order.succ_eq_add_one, Order.lt_succ_iff] at this
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inr (Or.inr rfl)
    · rcases lt_add_omega_iff.mp hlt with hxW | ⟨j, rfl⟩
      · exact Or.inl hxW
      · exact Or.inr (Or.inl ⟨j, rfl⟩)
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases hcases x hx with hxlt | ⟨jx, rfl⟩ | rfl
    · rcases hcases y hy with hylt | ⟨jy, rfl⟩ | rfl
      · simpa [h, hxlt, hylt] using hxy
      · rw [show h x = x by simp [h, hxlt], hval jy]
        exact (hN_above x hx hxlt).trans_le le_self_add
      · rw [show h x = x by simp [h, hxlt], hpin_eq]; exact hxlt
    · rcases hcases y hy with hylt | ⟨jy, rfl⟩ | rfl
      · exact absurd hxy (not_lt_of_ge (hylt.le.trans le_self_add))
      · rw [hval jx, hval jy]; exact add_nat_lt_iff.mpr (add_nat_lt_iff.mp hxy)
      · rw [hval jx, hpin_eq]; exact omegaPow_add_nat_lt_W hN1 jx
    · rcases hcases y hy with hylt | ⟨jy, rfl⟩ | rfl
      · exact absurd hxy (not_lt_of_ge (hylt.le.trans le_self_add))
      · exact absurd hxy (not_lt_of_ge ((add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 jy)).le)
      · exact absurd hxy (lt_irrefl _)
  · intro x _ hxlt; simp [h, hxlt]
  · intro _; exact hpin_eq
  · intro x hx
    rcases hcases x hx with hxlt | ⟨jx, rfl⟩ | rfl
    · simp only [h, hxlt, ↓reduceIte]; exact hxlt.trans hab
    · rw [hval jx]; exact (omegaPow_add_nat_lt_W hN1 jx).trans hab
    · rw [hpin_eq]; exact hab
  · intro x _ y _ z hz ⟨hzc, ht⟩
    rcases hcases z hz with hzlt | ⟨pz, rfl⟩ | rfl
    · have hxlt : x < W :=
        (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hzlt
      have hylt : y < W := ((unfold_T _ _ _).mp ht).2.1.trans hzlt
      simp only [h, hxlt, hylt, hzlt, ↓reduceIte]; exact ⟨hzc, ht⟩
    · have hz_lt_W : W + (pz : O) < W + ω := (add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 pz)
      obtain ⟨rfl, r, rfl, hzeq⟩ := (T_W_lt_W_add_omega_iff le_self_add hz_lt_W).mp ht
      have hpz_eq : pz = 2 * r + 2 := Nat.cast_injective (add_left_cancel hzeq)
      subst hpz_eq
      have h2r : 2 * r + 2 < 2 * K + 1 := hK (2 * r + 2) hz
      have h0 := hval 0; simp only [Nat.cast_zero, add_zero] at h0
      rw [h0, hval (2 * r + 1), hval (2 * r + 2)]
      exact ⟨(omegaPow_add_nat_lt_W hN1 _).trans (hab.trans hbc),
        T_omega_pow_nat_of_lt hN1 (by omega)⟩
    · exact (no_T_roof_W_add_omega x y ht).elim

/-- Uniqueness at roof `ω ^ ω + ω + 1`. -/
theorem T_roof_W_add_omega_1_iff {a b : O} :
    T a b (W + ω + 1) ↔ a = W ∧ b = W + ω := by
  constructor
  · intro h
    have ha_ge : W ≤ a := omega_pow_omega_barrier h (le_self_add.trans le_self_add)
    obtain ⟨ab, bc, _⟩ := (unfold_T a b _).mp h
    have hb_le : b ≤ W + ω := by
      rwa [← Order.succ_eq_add_one, Order.lt_succ_iff] at bc
    have hb_eq : b = W + ω := by
      rcases eq_or_lt_of_le hb_le with rfl | hlt
      · rfl
      · exfalso
        exact no_T_roof_W_add_omega a b (top_down h hlt (lt_add_of_pos_right _ zero_lt_one))
    subst hb_eq
    have ha_eq : a = W := by
      rcases lt_add_omega_iff.mp ab with hlt | ⟨j, rfl⟩
      · exact absurd hlt (not_lt_of_ge ha_ge)
      · by_cases hj0 : j = 0
        · subst hj0; simp
        · exfalso
          exact not_omega_dvd_of_add_nat_pos omega_dvd_W (by omega)
            (omega_dvd_of_limit_like (limit_like_of_T h).2)
    exact ⟨ha_eq, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact T_W_Womega_Womega1

/-- No `T`-triple has roof `ω ^ ω + ω + 2`. -/
theorem no_T_roof_W_add_omega_2 (a b : O) : ¬ T a b (W + ω + 2) := by
  classical
  intro h
  have h12 : W + ω + 1 < W + ω + 2 := by
    rw [add_assoc W ω 1, add_assoc W ω 2, add_lt_add_iff_left, add_lt_add_iff_left]
    norm_num
  have h01 : W + ω < W + ω + 1 := lt_add_of_pos_right _ zero_lt_one
  have ha_ge : W ≤ a := omega_pow_omega_barrier h (le_self_add.trans (h01.le.trans h12.le))
  obtain ⟨ab, bc, r⟩ := (unfold_T a b _).mp h
  have hb_le : b ≤ W + ω + 1 := by
    have hsucc : W + ω + 2 = Order.succ (W + ω + 1) := by
      rw [Order.succ_eq_add_one, add_assoc (W + ω) 1 1]; norm_num
    rw [hsucc, Order.lt_succ_iff] at bc
    exact bc
  have h_a_cases : a = W ∨ a = W + ω := by
    have ha_le : a ≤ W + ω := by
      have := ab.trans_le hb_le
      rwa [← Order.succ_eq_add_one, Order.lt_succ_iff] at this
    rcases eq_or_lt_of_le ha_le with rfl | hlt
    · exact Or.inr rfl
    · rcases lt_add_omega_iff.mp hlt with hWlt | ⟨j, rfl⟩
      · exact absurd hWlt (not_lt_of_ge ha_ge)
      · by_cases hj0 : j = 0
        · subst hj0; exact Or.inl (by simp)
        · exfalso
          exact not_omega_dvd_of_add_nat_pos omega_dvd_W (by omega)
            (omega_dvd_of_limit_like (limit_like_of_T h).2)
  rcases h_a_cases with rfl | rfl
  · rcases eq_or_lt_of_le hb_le with rfl | hlt1
    · -- T W (W + ω + 1) (W + ω + 2) contradicts roof_of_chain with T W (W + ω) (W + ω + 1)
      obtain ⟨x, y, _, _, hroof⟩ := roof_of_chain T_W_Womega_Womega1 h
      exact no_T_roof_W x y hroof
    · have hb_le0 : b ≤ W + ω := by
        rwa [← Order.succ_eq_add_one, Order.lt_succ_iff] at hlt1
      rcases eq_or_lt_of_le hb_le0 with rfl | hlt0
      · -- T W (W + ω) (W + ω + 2) contradicts mid_of_two_roofs with T W (W + ω) (W + ω + 1)
        obtain ⟨x, y, hxW, _, _, hmid⟩ := mid_of_two_roofs T_W_Womega_Womega1 h h12
        exact no_T_mid_W hxW hmid
      · exact no_T_roof_W_add_omega W b (top_down h hlt0 (h01.trans h12))
  · -- a = W + ω, so b = W + ω + 1; reflect T W (W + ω) (W + ω + 1) into roof W + ω!
    have hb_eq : b = W + ω + 1 :=
      le_antisymm hb_le (by rwa [← Order.succ_eq_add_one, Order.succ_le_iff])
    subst hb_eq
    have hFlt : ∀ x ∈ ({W, W + ω, W + ω + 1} : Finset O), x < W + ω + 2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (lt_add_of_pos_right W Ordinal.omega0_pos).trans (h01.trans h12)
      · exact h01.trans h12
      · exact h12
    obtain ⟨f, _, hfix, hpin, _, hkeep⟩ := r {W, W + ω, W + ω + 1} hFlt
    have hfW : f W = W := hfix W (by simp) (lt_add_of_pos_right W Ordinal.omega0_pos)
    have hf1 : f (W + ω + 1) = W + ω := hpin (by simp)
    have ht := (hkeep W (by simp) (W + ω) (by simp) (W + ω + 1) (by simp) ⟨h12, T_W_Womega_Womega1⟩).2
    rw [hfW, hf1] at ht
    exact no_T_roof_W_add_omega W (f (W + ω)) ht

/-- The first limit ordinal `a` where `T a (a + 1) (a + 2)` fails:
    `¬ T (W + ω) (W + ω + 1) c` for every `c`. -/
theorem not_T_Womega_succ_any (c : O) : ¬ T (W + ω) (W + ω + 1) c := by
  intro h
  obtain ⟨_, bc, _⟩ := (unfold_T _ _ _).mp h
  have hle : W + ω + 2 ≤ c := by
    have hs : Order.succ (W + ω + 1) ≤ c := Order.succ_le_of_lt bc
    rw [Order.succ_eq_add_one, add_assoc (W + ω) 1 1] at hs
    simpa [show (1 : O) + 1 = 2 by norm_num] using hs
  rcases eq_or_lt_of_le hle with rfl | hgt
  · exact no_T_roof_W_add_omega_2 (W + ω) (W + ω + 1) h
  · have h12 : W + ω + 1 < W + ω + 2 := by
      rw [add_assoc W ω 1, add_assoc W ω 2, add_lt_add_iff_left, add_lt_add_iff_left]; norm_num
    exact no_T_roof_W_add_omega_2 (W + ω) (W + ω + 1) (top_down h h12 hgt)

/-- `¬ T W (W + ω) c` for all `c ≥ W + ω + 2`. -/
theorem not_T_W_Womega_ge2 {c : O} (hc : W + ω + 2 ≤ c) : ¬ T W (W + ω) c := by
  intro h
  rcases eq_or_lt_of_le hc with rfl | hgt
  · exact no_T_roof_W_add_omega_2 W (W + ω) h
  · have h02 : W + ω < W + ω + 2 := lt_add_of_pos_right (W + ω) (by norm_num)
    exact no_T_roof_W_add_omega_2 W (W + ω) (top_down h h02 hgt)

/-- `¬ T W (W + ω + 1) c` for all `c`. -/
theorem not_T_W_Womega1_any (c : O) : ¬ T W (W + ω + 1) c := by
  intro h
  obtain ⟨_, bc, _⟩ := (unfold_T _ _ _).mp h
  have hle : W + ω + 2 ≤ c := by
    have hs : Order.succ (W + ω + 1) ≤ c := Order.succ_le_of_lt bc
    rw [Order.succ_eq_add_one, add_assoc (W + ω) 1 1] at hs
    simpa [show (1 : O) + 1 = 2 by norm_num] using hs
  rcases eq_or_lt_of_le hle with rfl | hgt
  · exact no_T_roof_W_add_omega_2 W (W + ω + 1) h
  · have h12 : W + ω + 1 < W + ω + 2 := by
      rw [add_assoc W ω 1, add_assoc W ω 2, add_lt_add_iff_left, add_lt_add_iff_left]; norm_num
    exact no_T_roof_W_add_omega_2 W (W + ω + 1) (top_down h h12 hgt)

/-! ## 5. Both shared-top triples hold at `W + ω + 3` -/

private lemma lt_W_add_omega_3_cases {x : O} (hx : x < W + ω + 3) :
    x < W ∨ (∃ j : ℕ, x = W + (j : O)) ∨ x = W + ω ∨ x = W + ω + 1 ∨ x = W + ω + 2 := by
  have hx' : x < (W + ω) + ((3 : ℕ) : O) := by simpa using hx
  rcases lt_add_nat_iff.mp hx' with hlt | ⟨r, hr, rfl⟩
  · rcases lt_add_omega_iff.mp hlt with hxW | ⟨j, rfl⟩
    · exact Or.inl hxW
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr' with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))

theorem T_Womega_Womega2_Womega3 : T (W + ω) (W + ω + 2) (W + ω + 3) := by
  classical
  have hab : W + ω < W + ω + 2 := lt_add_of_pos_right (W + ω) (by norm_num)
  have hbc : W + ω + 2 < W + ω + 3 := by
    rw [add_assoc W ω 2, add_assoc W ω 3, add_lt_add_iff_left, add_lt_add_iff_left]; norm_num
  refine (unfold_T _ _ _).mpr ⟨hab, hbc, ?_⟩
  intro F hF
  obtain ⟨K, hK⟩ := exists_nat_offset_above F
  let h : O → O := fun x =>
    if x < W + ω then x
    else if x = W + ω then W + ((2 * K + 1 : ℕ) : O)
    else if x = W + ω + 1 then W + ((2 * K + 2 : ℕ) : O)
    else W + ω
  have hsmall : ∀ x, x < W + ω → h x = x := fun x hx => by simp [h, hx]
  have h0 : h (W + ω) = W + ((2 * K + 1 : ℕ) : O) := by simp [h]
  have h1 : h (W + ω + 1) = W + ((2 * K + 2 : ℕ) : O) := by
    have hn1 : ¬ W + ω + 1 < W + ω := not_lt_of_ge le_self_add
    have hn2 : W + ω + 1 ≠ W + ω := ne_of_gt (lt_add_of_pos_right _ zero_lt_one)
    simp only [h, hn1, hn2, ↓reduceIte]
  have h2 : h (W + ω + 2) = W + ω := by
    have hn1 : ¬ W + ω + 2 < W + ω := not_lt_of_ge le_self_add
    have hn2 : W + ω + 2 ≠ W + ω := ne_of_gt hab
    have hn3 : W + ω + 2 ≠ W + ω + 1 := ne_of_gt (by
      rw [add_assoc W ω 1, add_assoc W ω 2, add_lt_add_iff_left, add_lt_add_iff_left]; norm_num)
    simp only [h, hn1, hn2, hn3, ↓reduceIte]
  have hK1_lt : W + ((2 * K + 1 : ℕ) : O) < W + ((2 * K + 2 : ℕ) : O) :=
    add_nat_lt_iff.mpr (by omega)
  have hK2_lt : W + ((2 * K + 2 : ℕ) : O) < W + ω :=
    (add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 _)
  have hF_lt_K : ∀ x ∈ F, x < W + ω → x < W + ((2 * K + 1 : ℕ) : O) := by
    intro x hx hxlt
    rcases lt_add_omega_iff.mp hxlt with hxW | ⟨j, rfl⟩
    · exact hxW.trans_le le_self_add
    · exact add_nat_lt_iff.mpr (hK j hx)
  refine ⟨h, ?_, fun x _ hx => hsmall x hx, fun _ => h2, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases lt_W_add_omega_3_cases (hF x hx) with hxW | ⟨jx, rfl⟩ | rfl | rfl | rfl
    · have hxlt : x < W + ω := hxW.trans (lt_add_of_pos_right W Ordinal.omega0_pos)
      rw [hsmall x hxlt]
      rcases lt_W_add_omega_3_cases (hF y hy) with hyW | ⟨jy, rfl⟩ | rfl | rfl | rfl
      · rw [hsmall y (hyW.trans (lt_add_of_pos_right W Ordinal.omega0_pos))]; exact hxy
      · rw [hsmall _ ((add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 jy))]; exact hxy
      · rw [h0]; exact hF_lt_K x hx hxlt
      · rw [h1]; exact (hF_lt_K x hx hxlt).trans hK1_lt
      · rw [h2]; exact hxlt
    · have hxlt : W + (jx : O) < W + ω := (add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 jx)
      rw [hsmall _ hxlt]
      rcases lt_W_add_omega_3_cases (hF y hy) with hyW | ⟨jy, rfl⟩ | rfl | rfl | rfl
      · rw [hsmall y (hyW.trans (lt_add_of_pos_right W Ordinal.omega0_pos))]; exact hxy
      · rw [hsmall _ ((add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 jy))]; exact hxy
      · rw [h0]; exact hF_lt_K _ hx hxlt
      · rw [h1]; exact (hF_lt_K _ hx hxlt).trans hK1_lt
      · rw [h2]; exact hxlt
    · rw [h0]
      rcases lt_W_add_omega_3_cases (hF y hy) with hyW | ⟨jy, rfl⟩ | rfl | rfl | rfl
      · exact absurd hxy (not_lt_of_ge (hyW.le.trans le_self_add))
      · exact absurd hxy (not_lt_of_ge ((add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 jy)).le)
      · exact absurd hxy (lt_irrefl _)
      · rw [h1]; exact hK1_lt
      · rw [h2]; exact hK1_lt.trans hK2_lt
    · rw [h1]
      rcases lt_W_add_omega_3_cases (hF y hy) with hyW | ⟨jy, rfl⟩ | rfl | rfl | rfl
      · exact absurd hxy (not_lt_of_ge ((hyW.trans (lt_add_of_pos_right W Ordinal.omega0_pos)).le.trans le_self_add))
      · exact absurd hxy (not_lt_of_ge (((add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 jy)).le.trans le_self_add))
      · exact absurd hxy (not_lt_of_ge le_self_add)
      · exact absurd hxy (lt_irrefl _)
      · rw [h2]; exact hK2_lt
    · exfalso
      rcases lt_W_add_omega_3_cases (hF y hy) with hyW | ⟨jy, rfl⟩ | rfl | rfl | rfl
      · exact not_lt_of_ge ((hyW.trans (lt_add_of_pos_right W Ordinal.omega0_pos)).le.trans le_self_add) hxy
      · exact not_lt_of_ge (((add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 jy)).le.trans le_self_add) hxy
      · exact not_lt_of_ge le_self_add hxy
      · have h12 : W + ω + 1 < W + ω + 2 := by
          rw [add_assoc W ω 1, add_assoc W ω 2, add_lt_add_iff_left, add_lt_add_iff_left]; norm_num
        exact not_lt_of_ge h12.le hxy
      · exact lt_irrefl _ hxy
  · intro x hx
    rcases lt_W_add_omega_3_cases (hF x hx) with hxW | ⟨jx, rfl⟩ | rfl | rfl | rfl
    · have hxlt : x < W + ω := hxW.trans (lt_add_of_pos_right W Ordinal.omega0_pos)
      rw [hsmall x hxlt]; exact hxlt.trans hab
    · have hxlt : W + (jx : O) < W + ω := (add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 jx)
      rw [hsmall _ hxlt]; exact hxlt.trans hab
    · rw [h0]; exact (hK1_lt.trans hK2_lt).trans hab
    · rw [h1]; exact hK2_lt.trans hab
    · rw [h2]; exact hab
  · intro x _ y _ z hz ⟨hzc, ht⟩
    rcases lt_W_add_omega_3_cases (hF z hz) with hzW | ⟨jz, rfl⟩ | rfl | rfl | rfl
    · have hzlt : z < W + ω := hzW.trans (lt_add_of_pos_right W Ordinal.omega0_pos)
      have hxlt : x < W + ω :=
        (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hzlt
      have hylt : y < W + ω := ((unfold_T _ _ _).mp ht).2.1.trans hzlt
      rw [hsmall x hxlt, hsmall y hylt, hsmall z hzlt]; exact ⟨hzc, ht⟩
    · have hzlt : W + (jz : O) < W + ω := (add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 jz)
      have hxlt : x < W + ω :=
        (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hzlt
      have hylt : y < W + ω := ((unfold_T _ _ _).mp ht).2.1.trans hzlt
      rw [hsmall x hxlt, hsmall y hylt, hsmall _ hzlt]; exact ⟨hzc, ht⟩
    · exact (no_T_roof_W_add_omega x y ht).elim
    · obtain ⟨rfl, rfl⟩ := T_roof_W_add_omega_1_iff.mp ht
      rw [hsmall W (lt_add_of_pos_right W Ordinal.omega0_pos), h0, h1]
      exact ⟨hK2_lt.trans (hab.trans hbc), T_W_add_odd_even K⟩
    · exact (no_T_roof_W_add_omega_2 x y ht).elim

theorem T_W_Womega2_Womega3 : T W (W + ω + 2) (W + ω + 3) := by
  classical
  have hab : W < W + ω + 2 := (lt_add_of_pos_right W Ordinal.omega0_pos).trans
    (lt_add_of_pos_right (W + ω) (by norm_num))
  have hbc : W + ω + 2 < W + ω + 3 := by
    rw [add_assoc W ω 2, add_assoc W ω 3, add_lt_add_iff_left, add_lt_add_iff_left]; norm_num
  refine (unfold_T _ _ _).mpr ⟨hab, hbc, ?_⟩
  intro F hF
  obtain ⟨K, hK⟩ := exists_nat_offset_above F
  obtain ⟨N, hN_ge, hN_above⟩ := exists_nat_pow_above F (K + 1)
  have hN1 : 1 ≤ N := by omega
  let h : O → O := fun x =>
    if x < W then x
    else if x < W + ω then (ω : O) ^ (N : O) + (x - W)
    else if x = W + ω then (ω : O) ^ (N : O) + ((2 * K + 1 : ℕ) : O)
    else if x = W + ω + 1 then (ω : O) ^ (N : O) + ((2 * K + 2 : ℕ) : O)
    else W
  have hsmall : ∀ x, x < W → h x = x := fun x hx => by simp [h, hx]
  have hval : ∀ j : ℕ, h (W + (j : O)) = (ω : O) ^ (N : O) + (j : O) := fun j => by
    have h1 : ¬ W + (j : O) < W := not_lt_of_ge le_self_add
    have h2 : W + (j : O) < W + ω := (add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 j)
    simp only [h, h1, h2, ↓reduceIte, Ordinal.add_sub_cancel]
  have h0 : h (W + ω) = (ω : O) ^ (N : O) + ((2 * K + 1 : ℕ) : O) := by
    have h1 : ¬ W + ω < W := not_lt_of_ge le_self_add
    have h2 : ¬ W + ω < W + ω := lt_irrefl _
    simp only [h, h1, h2, ↓reduceIte]
  have h1 : h (W + ω + 1) = (ω : O) ^ (N : O) + ((2 * K + 2 : ℕ) : O) := by
    have ha1 : ¬ W + ω + 1 < W := not_lt_of_ge (le_self_add.trans le_self_add)
    have ha2 : ¬ W + ω + 1 < W + ω := not_lt_of_ge le_self_add
    have ha3 : W + ω + 1 ≠ W + ω := ne_of_gt (lt_add_of_pos_right _ zero_lt_one)
    simp only [h, ha1, ha2, ha3, ↓reduceIte]
  have h2 : h (W + ω + 2) = W := by
    have ha1 : ¬ W + ω + 2 < W := not_lt_of_ge (le_self_add.trans le_self_add)
    have ha2 : ¬ W + ω + 2 < W + ω := not_lt_of_ge le_self_add
    have ha3 : W + ω + 2 ≠ W + ω := ne_of_gt (lt_add_of_pos_right (W + ω) (by norm_num))
    have ha4 : W + ω + 2 ≠ W + ω + 1 := ne_of_gt (by
      rw [add_assoc W ω 1, add_assoc W ω 2, add_lt_add_iff_left, add_lt_add_iff_left]; norm_num)
    simp only [h, ha1, ha2, ha3, ha4, ↓reduceIte]
  have hK1_lt : (ω : O) ^ (N : O) + ((2 * K + 1 : ℕ) : O) <
      (ω : O) ^ (N : O) + ((2 * K + 2 : ℕ) : O) := add_nat_lt_iff.mpr (by omega)
  have hK2_lt : (ω : O) ^ (N : O) + ((2 * K + 2 : ℕ) : O) < W :=
    omegaPow_add_nat_lt_W hN1 (2 * K + 2)
  refine ⟨h, ?_, fun x _ hx => hsmall x hx, fun _ => h2, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases lt_W_add_omega_3_cases (hF x hx) with hxW | ⟨jx, rfl⟩ | rfl | rfl | rfl
    · rw [hsmall x hxW]
      rcases lt_W_add_omega_3_cases (hF y hy) with hyW | ⟨jy, rfl⟩ | rfl | rfl | rfl
      · rw [hsmall y hyW]; exact hxy
      · rw [hval jy]; exact (hN_above x hx hxW).trans_le le_self_add
      · rw [h0]; exact (hN_above x hx hxW).trans_le le_self_add
      · rw [h1]; exact (hN_above x hx hxW).trans_le le_self_add
      · rw [h2]; exact hxW
    · rw [hval jx]
      rcases lt_W_add_omega_3_cases (hF y hy) with hyW | ⟨jy, rfl⟩ | rfl | rfl | rfl
      · exact absurd hxy (not_lt_of_ge (hyW.le.trans le_self_add))
      · rw [hval jy]; exact add_nat_lt_iff.mpr (add_nat_lt_iff.mp hxy)
      · rw [h0]; exact add_nat_lt_iff.mpr (hK jx hx)
      · rw [h1]; exact (add_nat_lt_iff.mpr (hK jx hx)).trans hK1_lt
      · rw [h2]; exact omegaPow_add_nat_lt_W hN1 jx
    · rw [h0]
      rcases lt_W_add_omega_3_cases (hF y hy) with hyW | ⟨jy, rfl⟩ | rfl | rfl | rfl
      · exact absurd hxy (not_lt_of_ge (hyW.le.trans le_self_add))
      · exact absurd hxy (not_lt_of_ge ((add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 jy)).le)
      · exact absurd hxy (lt_irrefl _)
      · rw [h1]; exact hK1_lt
      · rw [h2]; exact hK1_lt.trans hK2_lt
    · rw [h1]
      rcases lt_W_add_omega_3_cases (hF y hy) with hyW | ⟨jy, rfl⟩ | rfl | rfl | rfl
      · exact absurd hxy (not_lt_of_ge ((hyW.trans (lt_add_of_pos_right W Ordinal.omega0_pos)).le.trans le_self_add))
      · exact absurd hxy (not_lt_of_ge (((add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 jy)).le.trans le_self_add))
      · exact absurd hxy (not_lt_of_ge le_self_add)
      · exact absurd hxy (lt_irrefl _)
      · rw [h2]; exact hK2_lt
    · exfalso
      rcases lt_W_add_omega_3_cases (hF y hy) with hyW | ⟨jy, rfl⟩ | rfl | rfl | rfl
      · exact not_lt_of_ge ((hyW.trans (lt_add_of_pos_right W Ordinal.omega0_pos)).le.trans le_self_add) hxy
      · exact not_lt_of_ge (((add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 jy)).le.trans le_self_add) hxy
      · exact not_lt_of_ge le_self_add hxy
      · have h12 : W + ω + 1 < W + ω + 2 := by
          rw [add_assoc W ω 1, add_assoc W ω 2, add_lt_add_iff_left, add_lt_add_iff_left]; norm_num
        exact not_lt_of_ge h12.le hxy
      · exact lt_irrefl _ hxy
  · intro x hx
    rcases lt_W_add_omega_3_cases (hF x hx) with hxW | ⟨jx, rfl⟩ | rfl | rfl | rfl
    · rw [hsmall x hxW]; exact hxW.trans hab
    · rw [hval jx]; exact (omegaPow_add_nat_lt_W hN1 jx).trans hab
    · rw [h0]; exact (hK1_lt.trans hK2_lt).trans hab
    · rw [h1]; exact hK2_lt.trans hab
    · rw [h2]; exact hab
  · intro x _ y _ z hz ⟨hzc, ht⟩
    rcases lt_W_add_omega_3_cases (hF z hz) with hzW | ⟨jz, rfl⟩ | rfl | rfl | rfl
    · have hxlt : x < W :=
        (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hzW
      have hylt : y < W := ((unfold_T _ _ _).mp ht).2.1.trans hzW
      rw [hsmall x hxlt, hsmall y hylt, hsmall z hzW]; exact ⟨hzc, ht⟩
    · have hzlt : W + (jz : O) < W + ω := (add_lt_add_iff_left W).mpr (Ordinal.natCast_lt_omega0 jz)
      obtain ⟨rfl, r, rfl, hzeq⟩ := (T_W_lt_W_add_omega_iff le_self_add hzlt).mp ht
      have hjz_eq : jz = 2 * r + 2 := Nat.cast_injective (add_left_cancel hzeq)
      subst hjz_eq
      have h2r : 2 * r + 2 < 2 * K + 1 := hK (2 * r + 2) hz
      have hW0 := hval 0; simp only [Nat.cast_zero, add_zero] at hW0
      rw [hW0, hval (2 * r + 1), hval (2 * r + 2)]
      exact ⟨(omegaPow_add_nat_lt_W hN1 _).trans (hab.trans hbc),
        T_omega_pow_nat_of_lt hN1 (by omega)⟩
    · exact (no_T_roof_W_add_omega x y ht).elim
    · obtain ⟨rfl, rfl⟩ := T_roof_W_add_omega_1_iff.mp ht
      have hW0 := hval 0; simp only [Nat.cast_zero, add_zero] at hW0
      rw [hW0, h0, h1]
      exact ⟨hK2_lt.trans (hab.trans hbc), T_omega_pow_nat_of_lt hN1 (by omega)⟩
    · exact (no_T_roof_W_add_omega_2 x y ht).elim

/-! ## 6. Exact pointwise-least realization of `(F, F, T, T)` on `Fin 4` -/

/-- The `fourLaws`-closed `Fin 4` table `(F, F, T, T)` = `{(0, 2, 3), (1, 2, 3)}`. -/
def tableFFTT (i j k : Fin 4) : Prop :=
  (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3)

/-- The pointwise-least witness vector for `(F, F, T, T)` in `Ordinal.{0}`. -/
noncomputable def vFFTT : Fin 4 → O := ![W, W + ω, W + ω + 2, W + ω + 3]

theorem vFFTT_strictMono : StrictMono vFFTT := by
  have h01 : W < W + ω := lt_add_of_pos_right W Ordinal.omega0_pos
  have h12 : W + ω < W + ω + 2 := lt_add_of_pos_right (W + ω) (by norm_num)
  have h23 : W + ω + 2 < W + ω + 3 := by
    rw [add_assoc W ω 2, add_assoc W ω 3, add_lt_add_iff_left, add_lt_add_iff_left]; norm_num
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;> try omega
  all_goals dsimp [vFFTT]
  · exact h01
  · exact h01.trans h12
  · exact (h01.trans h12).trans h23
  · exact h12
  · exact h12.trans h23
  · exact h23

/-- `vFFTT` realizes the exact `Fin 4` table `(F, F, T, T)` for `RecursiveTriples.T`. -/
theorem vFFTT_realizes_FFTT (i j k : Fin 4) :
    tableFFTT i j k ↔ T (vFFTT i) (vFFTT j) (vFFTT k) := by
  constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact T_W_Womega2_Womega3
    · exact T_Womega_Womega2_Womega3
  · intro ht
    have hij : i < j := vFFTT_strictMono.lt_iff_lt.mp ((unfold_T _ _ _).mp ht).1
    have hjk : j < k := vFFTT_strictMono.lt_iff_lt.mp ((unfold_T _ _ _).mp ht).2.1
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.mk_lt_mk] at hij hjk <;> try (exfalso; omega)
    · -- (0, 1, 2): T W (W + ω) (W + ω + 2)
      exact (no_T_roof_W_add_omega_2 W (W + ω) ht).elim
    · -- (0, 1, 3): T W (W + ω) (W + ω + 3)
      have h23 : W + ω + 2 ≤ W + ω + 3 := by
        rw [add_assoc W ω 2, add_assoc W ω 3, add_le_add_iff_left, add_le_add_iff_left]; norm_num
      exact (not_T_W_Womega_ge2 h23 ht).elim
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩

theorem realizes_FFTT_exists :
    ∃ v : Fin 4 → O, StrictMono v ∧
      ∀ i j k : Fin 4, tableFFTT i j k ↔ T (v i) (v j) (v k) :=
  ⟨vFFTT, vFFTT_strictMono, vFFTT_realizes_FFTT⟩

/-- **Pointwise-leastness:** `vFFTT` is pointwise `≤` every strictly increasing realization
    of the positive demand `T (v 0) (v 2) (v 3) ∧ T (v 1) (v 2) (v 3)` in `Ordinal.{0}`. -/
theorem vFFTT_pointwise_least {v : Fin 4 → O} (hv : StrictMono v)
    (h023 : T (v 0) (v 2) (v 3)) (h123 : T (v 1) (v 2) (v 3)) :
    ∀ i : Fin 4, vFFTT i ≤ v i := by
  have hv3_gt : W < v 3 := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at h023; exact no_T_roof_W (v 0) (v 2) h023
    · obtain ⟨n0, k0, hn0, _, hbeq0, _⟩ := (T_lt_W_iff hlt).mp h023
      obtain ⟨n1, k1, hn1, _, hbeq1, _⟩ := (T_lt_W_iff hlt).mp h123
      have heq := (eq_of_add_nat_eq_of_omega_dvd (omega_dvd_of_exactPowDeg hn0)
        (omega_dvd_of_exactPowDeg hn1) (hbeq0.symm.trans hbeq1)).1
      exact ne_of_lt (hv (by decide : (0 : Fin 4) < 1)) heq
  have h0 : W ≤ v 0 := omega_pow_omega_barrier h023 hv3_gt.le
  have h1 : W + ω ≤ v 1 := by
    by_contra! hlt
    rcases lt_add_omega_iff.mp hlt with hltW | ⟨j, hj⟩
    · exact not_lt_of_ge (h0.trans (hv (by decide : (0 : Fin 4) < 1)).le) hltW
    · have hj0 : 0 < j := by
        by_contra! hz
        have hjz : j = 0 := by omega
        rw [hjz, Nat.cast_zero, add_zero] at hj
        exact not_lt_of_ge (hj ▸ h0) (hv (by decide : (0 : Fin 4) < 1))
      exact not_omega_dvd_of_add_nat_pos omega_dvd_W hj0
        (hj ▸ omega_dvd_of_limit_like (limit_like_of_T h123).2)
  have h2 : W + ω + 2 ≤ v 2 := by
    have h2_ge1 : W + ω + 1 ≤ v 2 := by
      have hs := Order.succ_le_of_lt (h1.trans_lt (hv (by decide : (1 : Fin 4) < 2)))
      rwa [Order.succ_eq_add_one] at hs
    rcases eq_or_lt_of_le h2_ge1 with heq | hgt
    · exfalso
      have hv1_eq : v 1 = W + ω := by
        refine le_antisymm ?_ h1
        have := (hv (by decide : (1 : Fin 4) < 2))
        rw [← heq, ← Order.succ_eq_add_one, Order.lt_succ_iff] at this
        exact this
      rw [hv1_eq, ← heq] at h123
      exact not_T_Womega_succ_any (v 3) h123
    · have hs := Order.succ_le_of_lt hgt
      rw [Order.succ_eq_add_one, add_assoc (W + ω) 1 1] at hs
      simpa [show (1 : O) + 1 = 2 by norm_num] using hs
  have h3 : W + ω + 3 ≤ v 3 := by
    have hs := Order.succ_le_of_lt (h2.trans_lt (hv (by decide : (2 : Fin 4) < 3)))
    rw [Order.succ_eq_add_one, add_assoc (W + ω) 2 1] at hs
    simpa [show (2 : O) + 1 = 3 by norm_num] using hs
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end LogicUnity.CrossRepo.TriplesSharedTopExact

#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.no_T_cross_W_mid
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.omega_pow_omega_barrier
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.no_T_mid_W
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.T_W_lt_W_add_omega_iff
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.T_W_add_odd_even
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.no_T_roof_W_add_omega
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.T_W_Womega_Womega1
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.T_roof_W_add_omega_1_iff
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.no_T_roof_W_add_omega_2
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.not_T_Womega_succ_any
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.not_T_W_Womega_ge2
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.not_T_W_Womega1_any
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.T_Womega_Womega2_Womega3
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.T_W_Womega2_Womega3
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.vFFTT_strictMono
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.vFFTT_realizes_FFTT
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.realizes_FFTT_exists
#print axioms LogicUnity.CrossRepo.TriplesSharedTopExact.vFFTT_pointwise_least
