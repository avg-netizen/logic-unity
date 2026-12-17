import LogicUnity.CrossRepo.RoadmapTriples
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# `TRIPLES` — General `T` Obstructions, Complete Classification Below `ω ^ 2`, and `Fin 4` Realizations

Continuing from `TriplesFourLawsFin4` (which classified the 9 `fourLaws`-closed `Fin 4` tables and
realized `∅` and `{(0,1,2)}`), this module:
1. Proves four general structural laws of `RecursiveTriples.T`:
   - `limit_like_of_T`: every source `a` of `T a b c` is limit-like (`∃ z < a`, `∀ x < a, ∃ y, x < y ∧ y < a`).
   - `roof_eq_add_two_of_succ`: `T a (a + 1) c → c = a + 2` (in `Ordinal.{0}`).
   - `roof_of_chain`: `T a b c → T a c d → ∃ x y, x < y ∧ y < a ∧ T x y a`.
   - `mid_of_two_roofs`: `T a b c → T a b d → c < d → ∃ x y, x < a ∧ a < y ∧ y < b ∧ T x a y`.
2. Completely classifies `RecursiveTriples.T` strictly below `ω ^ 2`:
   - `T_lt_omega_sq_iff`: for `c < ω ^ 2`, `T a b c ↔ ∃ n : ℕ, 1 ≤ n ∧ a = ω * n ∧ b = ω * n + 1 ∧ c = ω * n + 2`.
   - `no_T_roof_omega_sq`: `∀ a b, ¬ T a b (ω ^ 2)`.
   - `no_T_mid_le_omega_sq`: `a ≤ ω ^ 2 → ∀ x y, x < a → ¬ T x a y`.
3. Computes key `ω ^ 2` triples:
   - `T_omega_sq_add_1_2 : T (ω ^ 2) (ω ^ 2 + 1) (ω ^ 2 + 2)`
   - `T_omega_sq_add_3_4 : T (ω ^ 2) (ω ^ 2 + 3) (ω ^ 2 + 4)`
   - `not_T_omega_sq_add_2_3 : ¬ T (ω ^ 2) (ω ^ 2 + 2) (ω ^ 2 + 3)`
   - `not_T_omega_sq_add_3_5 : ¬ T (ω ^ 2) (ω ^ 2 + 3) (ω ^ 2 + 5)`
4. Realizes two more of the 6 non-clique `fourLaws`-closed `Fin 4` tables in `Ordinal.{0}`:
   - `{(1,2,3)}` (`(F,F,F,T)`) via `![0, ω, ω + 1, ω + 2]`.
   - `{(0,2,3)}` (`(F,F,T,F)`) via `![ω ^ 2, ω ^ 2 + 1, ω ^ 2 + 3, ω ^ 2 + 4]`.
5. Proves the exact `v 0 > ω ^ 2` lower bound for realizing `(T,T,F,F)`, `(T,F,T,F)`, and
   `(T,T,T,F)` in `Ordinal.{0}` (the shelved 4-clique `(T,T,T,T)` is excluded).
-/

namespace LogicUnity.CrossRepo.TriplesFin4Realize
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open Ordinal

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

theorem omega_le_of_T {a b c : Ordinal.{0}} (h : T a b c) : ω ≤ a := by
  by_contra! ha
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
  obtain ⟨⟨z, hz⟩, hlim⟩ := limit_like_of_T h
  have hn : 0 < n := by
    by_contra! h0
    have : n = 0 := by omega
    subst n
    exact not_lt_bot hz
  have hpred : ((n - 1 : ℕ) : Ordinal.{0}) < (n : Ordinal.{0}) := by
    exact_mod_cast Nat.sub_lt hn (by decide)
  obtain ⟨y, hy1, hy2⟩ := hlim ((n - 1 : ℕ) : Ordinal.{0}) hpred
  obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp (hy2.trans (Ordinal.natCast_lt_omega0 n))
  have hm1 : n - 1 < m := by exact_mod_cast hy1
  have hm2 : m < n := by exact_mod_cast hy2
  omega

theorem roof_eq_add_two_of_succ {a c : Ordinal.{0}} (h : T a (a + 1) c) : c = a + 2 := by
  classical
  obtain ⟨_, bc, r⟩ := (unfold_T a (a + 1) c).mp h
  have hle : a + 2 ≤ c := by
    have : Order.succ (a + 1) ≤ c := Order.succ_le_of_lt bc
    rwa [Order.succ_eq_add_one, add_assoc, (by norm_num : (1 : Ordinal.{0}) + 1 = 2)] at this
  refine le_antisymm ?_ hle
  by_contra! hlt
  obtain ⟨f, hm, _, hpin, hbd, _⟩ := r {a + 1, a + 2} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [bc, hlt])
  have h1 : a < f (a + 2) := by
    have := hm (a + 1) (by simp) (a + 2) (by simp) (by
      rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num, ← add_assoc]
      exact lt_add_of_pos_right (a + 1) zero_lt_one)
    rwa [hpin (by simp)] at this
  have h2 : f (a + 2) < a + 1 := hbd (a + 2) (by simp)
  exact not_lt_of_ge (Order.succ_le_of_lt h1) (by rwa [Order.succ_eq_add_one])

/-- Any chain `T a b c ∧ T a c d` forces `a` to be the roof of an earlier `T`-triple. -/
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

/-- Any two distinct roofs `T a b c ∧ T a b d` (`c < d`) force `a` to be the middle point of
    a `T`-triple `T x a y` with `x < a < y < b`. -/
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

/-! ## 2. Exact classification of `T` strictly below `ω ^ 2` -/

private lemma omega_mul_add_lt {n : ℕ} {j k : ℕ} (h : j < k) :
    ω * (n : Ordinal.{0}) + j < ω * (n : Ordinal.{0}) + k :=
  (add_lt_add_iff_left _).mpr (by exact_mod_cast h)

private lemma omega_mul_lt_of_lt {a b : Ordinal.{0}} (h : a < b) : ω * a < ω * b :=
  (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mpr h

private lemma omega_mul_le_of_le {a b : Ordinal.{0}} (h : a ≤ b) : ω * a ≤ ω * b :=
  mul_le_mul_right h ω

private lemma omega_mul_lt_omega_sq (n : ℕ) : ω * (n : Ordinal.{0}) < ω ^ 2 := by
  rw [sq]
  exact omega_mul_lt_of_lt (Ordinal.natCast_lt_omega0 n)

private lemma omega_mul_add_nat_lt_mul_succ (n k : ℕ) :
    ω * (n : Ordinal.{0}) + k < ω * ((n + 1 : ℕ) : Ordinal.{0}) := by
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 k)

private lemma omega_mul_add_nat_lt_omega_sq (n k : ℕ) :
    ω * (n : Ordinal.{0}) + k < ω ^ 2 :=
  (omega_mul_add_nat_lt_mul_succ n k).trans (omega_mul_lt_omega_sq (n + 1))

private lemma decomp_lt_omega_sq {x : Ordinal.{0}} (hx : x < ω ^ 2) :
    ∃ n k : ℕ, x = ω * (n : Ordinal.{0}) + k := by
  have hx' : x < ω * ω := by rwa [sq] at hx
  have hdiv : x / ω < ω := (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hx'
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiv
  have hmod : x % ω < ω := Ordinal.mod_lt x Ordinal.omega0_ne_zero
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hmod
  refine ⟨n, k, ?_⟩
  have h := Ordinal.div_add_mod x ω
  rw [hn, hk] at h
  exact h.symm

private lemma decomp_limit_like {n k : ℕ}
    (hlim : ∀ x < ω * (n : Ordinal.{0}) + k, ∃ y, x < y ∧ y < ω * (n : Ordinal.{0}) + k) :
    k = 0 := by
  by_contra hk
  have hpred : ω * (n : Ordinal.{0}) + (k - 1 : ℕ) < ω * (n : Ordinal.{0}) + k :=
    omega_mul_add_lt (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.one_pos)
  obtain ⟨y, hy1, hy2⟩ := hlim _ hpred
  have hsucc : Order.succ (ω * (n : Ordinal.{0}) + (k - 1 : ℕ)) ≤ y := Order.succ_le_of_lt hy1
  rw [Order.succ_eq_add_one, add_assoc] at hsucc
  have heq : ((k - 1 : ℕ) : Ordinal.{0}) + 1 = (k : Ordinal.{0}) := by
    norm_cast; omega
  rw [heq] at hsucc
  exact not_lt_of_ge hsucc hy2

private lemma omega_mul_add_two_eq (n : ℕ) :
    ω * (n : Ordinal.{0}) + 2 = (ω * (n : Ordinal.{0}) + 1) + 1 := by
  rw [add_assoc]; norm_num

private lemma lt_omega_mul_succ_iff {n : ℕ} {x : Ordinal.{0}} :
    x < ω * (n : Ordinal.{0}) + 1 ↔ x ≤ ω * (n : Ordinal.{0}) := by
  rw [← Order.succ_eq_add_one, Order.lt_succ_iff]

private lemma lt_omega_mul_add_two_iff {n : ℕ} {x : Ordinal.{0}} :
    x < ω * (n : Ordinal.{0}) + 2 ↔ x ≤ ω * (n : Ordinal.{0}) ∨ x = ω * (n : Ordinal.{0}) + 1 := by
  rw [omega_mul_add_two_eq, ← Order.succ_eq_add_one, Order.lt_succ_iff, le_iff_lt_or_eq]
  simp only [lt_omega_mul_succ_iff]

/-- Every `ω * n + 2` (`n ≥ 1`) satisfies `T (ω * n) (ω * n + 1) (ω * n + 2)` and is the ONLY
    `T`-triple strictly below `ω ^ 2`. -/
theorem T_lt_omega_sq_iff {a b c : Ordinal.{0}} (hc : c < ω ^ 2) :
    T a b c ↔ ∃ n : ℕ, 1 ≤ n ∧ a = ω * (n : Ordinal.{0}) ∧
      b = ω * (n : Ordinal.{0}) + 1 ∧ c = ω * (n : Ordinal.{0}) + 2 := by
  classical
  induction c using WellFoundedLT.induction generalizing a b with
  | ind c ih =>
    constructor
    · intro h
      have hω : ω ≤ a := omega_le_of_T h
      obtain ⟨ab, bc, r⟩ := (unfold_T a b c).mp h
      obtain ⟨na, ka, rfl⟩ := decomp_lt_omega_sq ((ab.trans bc).trans hc)
      have hka : ka = 0 := decomp_limit_like (limit_like_of_T h).2
      subst hka
      simp only [Nat.cast_zero, add_zero] at hω ab h ⊢
      have hna : 1 ≤ na := by
        by_contra! h0
        have : na = 0 := by omega
        subst this
        simp only [Nat.cast_zero, mul_zero] at hω
        exact not_lt_of_ge hω Ordinal.omega0_pos
      obtain ⟨nb, kb, rfl⟩ := decomp_lt_omega_sq (bc.trans hc)
      -- Show nb = na by pigeonhole / previous triple
      have hnb_ge : na ≤ nb := by
        by_contra! hlt
        have hlt' : nb + 1 ≤ na := hlt
        have hle : ω * (nb : Ordinal.{0}) + kb < ω * (na : Ordinal.{0}) :=
          (omega_mul_add_nat_lt_mul_succ nb kb).trans_le
            (omega_mul_le_of_le (by exact_mod_cast hlt'))
        exact not_lt_of_ge hle.le ab
      have hkb_pos_or : nb > na ∨ kb ≥ 1 := by
        rcases eq_or_lt_of_le hnb_ge with rfl | hgt
        · right
          by_contra! h0
          have : kb = 0 := by omega
          subst this
          simp at ab
        · left; exact hgt
      -- If b ≥ ω * na + 2, then ω * na + 2 ≤ b < c, so T (ω*na) (ω*na+1) (ω*na+2)
      -- must be preserved and mapped strictly into (ω*(na-1)+2, ω*na], impossible!
      have hb_le : ω * (nb : Ordinal.{0}) + kb ≤ ω * (na : Ordinal.{0}) + 1 := by
        by_contra! hgt
        have hge2 : ω * (na : Ordinal.{0}) + 2 ≤ ω * (nb : Ordinal.{0}) + kb := by
          have : Order.succ (ω * (na : Ordinal.{0}) + 1) ≤ ω * (nb : Ordinal.{0}) + kb :=
            Order.succ_le_of_lt hgt
          rwa [Order.succ_eq_add_one, ← omega_mul_add_two_eq] at this
        have h2c : ω * (na : Ordinal.{0}) + 2 < c := hge2.trans_lt bc
        have ht0 : T (ω * (na : Ordinal.{0})) (ω * (na : Ordinal.{0}) + 1)
            (ω * (na : Ordinal.{0}) + 2) :=
          (ih (ω * (na : Ordinal.{0}) + 2) h2c (h2c.trans hc)).mpr ⟨na, hna, rfl, rfl, rfl⟩
        let F : Finset Ordinal.{0} :=
          if na = 1 then
            {ω * (na : Ordinal.{0}), ω * (na : Ordinal.{0}) + 1, ω * (na : Ordinal.{0}) + 2}
          else
            {ω * ((na - 1 : ℕ) : Ordinal.{0}) + 2, ω * (na : Ordinal.{0}),
             ω * (na : Ordinal.{0}) + 1, ω * (na : Ordinal.{0}) + 2}
        have hFlt : ∀ z ∈ F, z < c := by
          intro z hz
          by_cases h1 : na = 1
          · simp only [F, h1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact (by simpa [h1] using (lt_add_of_pos_right (ω * (na : Ordinal.{0})) (by norm_num : (0 : Ordinal.{0}) < 2)).trans h2c)
            · exact (by simpa [h1] using ((add_lt_add_iff_left (ω * (na : Ordinal.{0}))).mpr (by norm_num : (1 : Ordinal.{0}) < 2)).trans h2c)
            · simpa [h1] using h2c
          · simp only [F, h1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · have : ω * ((na - 1 : ℕ) : Ordinal.{0}) + 2 < ω * (na : Ordinal.{0}) := by
                have h := omega_mul_add_nat_lt_mul_succ (na - 1) 2
                have heq : na - 1 + 1 = na := by omega
                rwa [heq] at h
              exact this.trans (ab.trans bc)
            · exact ab.trans bc
            · exact ((add_lt_add_iff_left _).mpr (by norm_num : (1 : Ordinal.{0}) < 2)).trans h2c
            · exact h2c
        obtain ⟨f, hm, hfix, hpin, hbd, hkeep⟩ := r (insert (ω * (nb : Ordinal.{0}) + kb) F) (by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact bc
          · exact hFlt z hz)
        have mem0 : ω * (na : Ordinal.{0}) ∈ insert (ω * (nb : Ordinal.{0}) + kb) F := by
          by_cases h1 : na = 1 <;> simp [F, h1]
        have mem1 : ω * (na : Ordinal.{0}) + 1 ∈ insert (ω * (nb : Ordinal.{0}) + kb) F := by
          by_cases h1 : na = 1 <;> simp [F, h1]
        have mem2 : ω * (na : Ordinal.{0}) + 2 ∈ insert (ω * (nb : Ordinal.{0}) + kb) F := by
          by_cases h1 : na = 1 <;> simp [F, h1]
        have f2_le : f (ω * (na : Ordinal.{0}) + 2) ≤ ω * (na : Ordinal.{0}) := by
          have hp : f (ω * (nb : Ordinal.{0}) + kb) = ω * (na : Ordinal.{0}) := by
            simpa using hpin (Finset.mem_insert_self _ _)
          rcases eq_or_lt_of_le hge2 with heq | hlt
          · exact (congrArg f heq ▸ hp).le
          · exact ((hm _ mem2 _ (Finset.mem_insert_self _ _) hlt).trans_eq hp).le
        have f2_lt_c : f (ω * (na : Ordinal.{0}) + 2) < c := f2_le.trans_lt (ab.trans bc)
        have ft : T (f (ω * (na : Ordinal.{0}))) (f (ω * (na : Ordinal.{0}) + 1))
            (f (ω * (na : Ordinal.{0}) + 2)) :=
          (hkeep _ mem0 _ mem1 _ mem2 ⟨h2c, ht0⟩).2
        obtain ⟨m, hm1, _, _, hm_eq⟩ := (ih _ f2_lt_c (f2_lt_c.trans hc)).mp ft
        have hm_le : m ≤ na - 1 := by
          have hle : ω * (m : Ordinal.{0}) < ω * (na : Ordinal.{0}) :=
            (lt_add_of_pos_right _ (by norm_num : (0 : Ordinal.{0}) < 2)).trans_le (by simpa [hm_eq] using f2_le)
          have hlt_nat : m < na := by
            by_contra! hge
            exact not_lt_of_ge (omega_mul_le_of_le (by exact_mod_cast hge)) hle
          omega
        by_cases h1 : na = 1
        · omega
        · have memp : ω * ((na - 1 : ℕ) : Ordinal.{0}) + 2 ∈ insert (ω * (nb : Ordinal.{0}) + kb) F := by
            simp [F, h1]
          have hplt : ω * ((na - 1 : ℕ) : Ordinal.{0}) + 2 < ω * (na : Ordinal.{0}) := by
            have h := omega_mul_add_nat_lt_mul_succ (na - 1) 2
            have heq : na - 1 + 1 = na := by omega
            rwa [heq] at h
          have hfp := hfix _ memp (by simpa using hplt)
          have hf0_gt : ω * ((na - 1 : ℕ) : Ordinal.{0}) + 2 < f (ω * (na : Ordinal.{0})) := by
            have := hm _ memp _ mem0 hplt
            rwa [hfp] at this
          have hgt_m : ω * (m : Ordinal.{0}) + 2 ≤ ω * ((na - 1 : ℕ) : Ordinal.{0}) + 2 :=
            add_le_add_left (omega_mul_le_of_le (Nat.cast_le.mpr hm_le)) 2
          have hlt_2 := ((unfold_T _ _ _).mp ft).1.trans ((unfold_T _ _ _).mp ft).2.1
          rw [hm_eq] at hlt_2
          exact not_lt_of_ge hgt_m (hf0_gt.trans hlt_2)
      -- Now ω * nb + kb = ω * na + 1!
      have hb_eq : ω * (nb : Ordinal.{0}) + kb = ω * (na : Ordinal.{0}) + 1 := by
        refine le_antisymm hb_le ?_
        have : Order.succ (ω * (na : Ordinal.{0})) ≤ ω * (nb : Ordinal.{0}) + kb :=
          Order.succ_le_of_lt ab
        rwa [Order.succ_eq_add_one] at this
      rw [hb_eq] at h
      exact ⟨na, hna, rfl, hb_eq, roof_eq_add_two_of_succ h⟩
    · rintro ⟨n, hn, rfl, rfl, rfl⟩
      refine (unfold_T _ _ _).mpr ⟨lt_add_of_pos_right _ zero_lt_one,
        by rw [omega_mul_add_two_eq]; exact lt_add_of_pos_right _ zero_lt_one, ?_⟩
      intro F hF
      -- Find a natural number M such that every x ∈ F with x < ω * n satisfies x < ω * (n-1) + M
      let prev := ω * ((n - 1 : ℕ) : Ordinal.{0})
      let G := F.filter (fun x => prev ≤ x ∧ x < ω * (n : Ordinal.{0}))
      have hG_nat : ∀ x ∈ G, ∃ k : ℕ, x = prev + k := by
        intro x hx
        have ⟨hge, hlt⟩ := (Finset.mem_filter.mp hx).2
        have hlt' : x < prev + ω := by
          have : prev + ω = ω * (n : Ordinal.{0}) := by
            have heq : (n : Ordinal.{0}) = ((n - 1 : ℕ) : Ordinal.{0}) + 1 := by norm_cast; omega
            rw [heq, mul_add, mul_one]
          rwa [this]
        have hsub : x - prev < ω := by
          have hadd := Ordinal.add_sub_cancel_of_le hge
          by_contra! hgeω
          have : prev + ω ≤ prev + (x - prev) := (add_le_add_iff_left prev).mpr hgeω
          rw [hadd] at this
          exact not_lt_of_ge this hlt'
        obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hsub
        exact ⟨k, by rw [← hk, Ordinal.add_sub_cancel_of_le hge]⟩
      let M : ℕ := max 3 (G.sup (fun x => if h : ∃ k : ℕ, x = prev + k then h.choose + 3 else 3))
      have hM_ge : 3 ≤ M := le_max_left _ _
      have hlt_M : ∀ x ∈ F, x < ω * (n : Ordinal.{0}) → x < prev + M := by
        intro x hx hlt
        by_cases hge : prev ≤ x
        · have hxG : x ∈ G := Finset.mem_filter.mpr ⟨hx, hge, hlt⟩
          have hex := hG_nat x hxG
          have hle : hex.choose + 3 ≤ M := by
            have h1 := Finset.le_sup (f := fun x => if h : ∃ k : ℕ, x = prev + k then h.choose + 3 else 3) hxG
            rw [dif_pos hex] at h1
            exact h1.trans (le_max_right _ _)
          rw [hex.choose_spec]
          exact (add_lt_add_iff_left _).mpr (by exact_mod_cast (by omega : hex.choose < M))
        · push Not at hge
          exact hge.trans_le (le_self_add)
      let h : Ordinal.{0} → Ordinal.{0} := fun x =>
        if x < ω * (n : Ordinal.{0}) then x
        else if x = ω * (n : Ordinal.{0}) then prev + M
        else if x = ω * (n : Ordinal.{0}) + 1 then ω * (n : Ordinal.{0})
        else 0
      have hprev_M_lt : prev + M < ω * (n : Ordinal.{0}) := by
        have h1 := omega_mul_add_nat_lt_mul_succ (n - 1) M
        have heq : n - 1 + 1 = n := by omega
        rwa [heq] at h1
      refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        have hxc := lt_omega_mul_add_two_iff.mp (hF x hx)
        have hyc := lt_omega_mul_add_two_iff.mp (hF y hy)
        by_cases hxlt : x < ω * (n : Ordinal.{0})
        · by_cases hylt : y < ω * (n : Ordinal.{0})
          · simpa [h, hxlt, hylt] using hxy
          · rcases hyc with hyle | rfl
            · have hyeq : y = ω * (n : Ordinal.{0}) := le_antisymm hyle (le_of_not_gt hylt)
              subst hyeq
              simp only [h, hxlt, ↓reduceIte, lt_self_iff_false]
              exact hlt_M x hx hxlt
            · have hne : ω * (n : Ordinal.{0}) + 1 ≠ ω * (n : Ordinal.{0}) := by
                exact ne_of_gt (lt_add_of_pos_right _ zero_lt_one)
              simp only [h, hxlt, ↓reduceIte, hylt, hne]
        · have hxeq : x = ω * (n : Ordinal.{0}) := by
            rcases hxc with hxle | rfl
            · exact le_antisymm hxle (le_of_not_gt hxlt)
            · exfalso
              rcases hyc with hyle | rfl
              · exact not_lt_of_ge (hyle.trans (le_of_lt (lt_add_of_pos_right _ zero_lt_one))) hxy
              · exact lt_irrefl _ hxy
          subst hxeq
          have hyeq : y = ω * (n : Ordinal.{0}) + 1 := by
            rcases hyc with hyle | rfl
            · exact absurd hxy (not_lt_of_ge hyle)
            · rfl
          subst hyeq
          have hylt : ¬ ω * (n : Ordinal.{0}) + 1 < ω * (n : Ordinal.{0}) :=
            not_lt_of_ge (le_of_lt (lt_add_of_pos_right _ zero_lt_one))
          have hne : ω * (n : Ordinal.{0}) + 1 ≠ ω * (n : Ordinal.{0}) :=
            ne_of_gt (lt_add_of_pos_right _ zero_lt_one)
          simp only [h, lt_self_iff_false, ↓reduceIte, hylt, hne]
          exact hprev_M_lt
      · intro x _ hxlt
        simp [h, hxlt]
      · intro _
        have hylt : ¬ ω * (n : Ordinal.{0}) + 1 < ω * (n : Ordinal.{0}) :=
          not_lt_of_ge (le_of_lt (lt_add_of_pos_right _ zero_lt_one))
        have hne : ω * (n : Ordinal.{0}) + 1 ≠ ω * (n : Ordinal.{0}) :=
          ne_of_gt (lt_add_of_pos_right _ zero_lt_one)
        simp [h, hylt, hne]
      · intro x hx
        rcases lt_omega_mul_add_two_iff.mp (hF x hx) with hle | rfl
        · rcases eq_or_lt_of_le hle with rfl | hlt
          · simp only [h, lt_self_iff_false, ↓reduceIte]
            exact hprev_M_lt.trans (lt_add_of_pos_right _ zero_lt_one)
          · simp only [h, hlt, ↓reduceIte]
            exact hlt.trans (lt_add_of_pos_right _ zero_lt_one)
        · have hylt : ¬ ω * (n : Ordinal.{0}) + 1 < ω * (n : Ordinal.{0}) :=
            not_lt_of_ge (le_of_lt (lt_add_of_pos_right _ zero_lt_one))
          have hne : ω * (n : Ordinal.{0}) + 1 ≠ ω * (n : Ordinal.{0}) :=
            ne_of_gt (lt_add_of_pos_right _ zero_lt_one)
          simp only [h, hylt, hne, ↓reduceIte]
          exact lt_add_of_pos_right _ zero_lt_one
      · intro x hx y hy z hz ⟨hzc, ht⟩
        obtain ⟨m, hm1, hxe, hye, hze⟩ := (ih z hzc (hzc.trans hc)).mp ht
        have hmn : m < n := by
          by_contra! hge
          have hle : ω * (n : Ordinal.{0}) + 2 ≤ ω * (m : Ordinal.{0}) + 2 :=
            add_le_add_left (omega_mul_le_of_le (Nat.cast_le.mpr hge)) 2
          rw [← hze] at hle
          exact not_lt_of_ge hle hzc
        have hxlt : x < ω * (n : Ordinal.{0}) := by
          rw [hxe]; exact omega_mul_lt_of_lt (by exact_mod_cast hmn)
        have hylt : y < ω * (n : Ordinal.{0}) := by
          rw [hye]
          have h1 := omega_mul_add_nat_lt_mul_succ m 1
          simp only [Nat.cast_one] at h1
          exact h1.trans_le (omega_mul_le_of_le (Nat.cast_le.mpr hmn))
        have hzlt : z < ω * (n : Ordinal.{0}) := by
          rw [hze]
          have h1 := omega_mul_add_nat_lt_mul_succ m 2
          simp only [Nat.cast_ofNat] at h1
          exact h1.trans_le (omega_mul_le_of_le (Nat.cast_le.mpr hmn))
        simp only [h, hxlt, hylt, hzlt, ↓reduceIte]
        exact ⟨hzc, ht⟩

theorem no_T_roof_omega_sq (a b : Ordinal.{0}) : ¬ T a b (ω ^ 2) := by
  intro h
  obtain ⟨ab, bc, _⟩ := (unfold_T a b (ω ^ 2)).mp h
  obtain ⟨na, ka, rfl⟩ := decomp_lt_omega_sq (ab.trans bc)
  have hka : ka = 0 := decomp_limit_like (limit_like_of_T h).2
  subst hka; simp only [Nat.cast_zero, add_zero] at ab bc h
  obtain ⟨nb, kb, rfl⟩ := decomp_lt_omega_sq bc
  have hnext : ω * (nb : Ordinal.{0}) + (kb + 1 : ℕ) < ω ^ 2 :=
    omega_mul_add_nat_lt_omega_sq nb (kb + 1)
  have hlt : ω * (nb : Ordinal.{0}) + kb < ω * (nb : Ordinal.{0}) + (kb + 1 : ℕ) :=
    omega_mul_add_lt (Nat.lt_succ_self kb)
  have htd : T (ω * (na : Ordinal.{0})) (ω * (nb : Ordinal.{0}) + kb)
      (ω * (nb : Ordinal.{0}) + (kb + 1 : ℕ)) := top_down h hlt hnext
  obtain ⟨m, _, hmeq, hbeq, hceq⟩ := (T_lt_omega_sq_iff hnext).mp htd
  have hlt_c : ω * (nb : Ordinal.{0}) + (kb + 2 : ℕ) < ω ^ 2 :=
    omega_mul_add_nat_lt_omega_sq nb (kb + 2)
  have hlt2 : ω * (nb : Ordinal.{0}) + kb < ω * (nb : Ordinal.{0}) + (kb + 2 : ℕ) :=
    omega_mul_add_lt (by omega)
  have htd2 : T (ω * (na : Ordinal.{0})) (ω * (nb : Ordinal.{0}) + kb)
      (ω * (nb : Ordinal.{0}) + (kb + 2 : ℕ)) := top_down h hlt2 hlt_c
  obtain ⟨m2, _, _, hbeq2, hceq2⟩ := (T_lt_omega_sq_iff hlt_c).mp htd2
  have hm_eq : m2 = m := by
    have h1 : ω * (m : Ordinal.{0}) + 1 = ω * (m2 : Ordinal.{0}) + 1 := hbeq.symm.trans hbeq2
    have hmul : ω * (m : Ordinal.{0}) = ω * (m2 : Ordinal.{0}) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hg
      · have hlt_nat : m < m2 := by
          by_contra! hge; exact not_lt_of_ge (omega_mul_le_of_le (Nat.cast_le.mpr hge)) hl
        have hlt1 : ω * (m : Ordinal.{0}) + 1 < ω * ((m + 1 : ℕ) : Ordinal.{0}) := by
          simpa using omega_mul_add_nat_lt_mul_succ m 1
        have hle1 : ω * ((m + 1 : ℕ) : Ordinal.{0}) ≤ ω * (m2 : Ordinal.{0}) :=
          omega_mul_le_of_le (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt_nat))
        exact ne_of_lt ((hlt1.trans_le hle1).trans_le le_self_add) h1
      · have hlt_nat : m2 < m := by
          by_contra! hge; exact not_lt_of_ge (omega_mul_le_of_le (Nat.cast_le.mpr hge)) hg
        have hlt1 : ω * (m2 : Ordinal.{0}) + 1 < ω * ((m2 + 1 : ℕ) : Ordinal.{0}) := by
          simpa using omega_mul_add_nat_lt_mul_succ m2 1
        have hle1 : ω * ((m2 + 1 : ℕ) : Ordinal.{0}) ≤ ω * (m : Ordinal.{0}) :=
          omega_mul_le_of_le (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt_nat))
        exact ne_of_gt ((hlt1.trans_le hle1).trans_le le_self_add) h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · exact ne_of_gt (omega_mul_lt_of_lt (by exact_mod_cast hl)) hmul
    · exact ne_of_lt (omega_mul_lt_of_lt (by exact_mod_cast hg)) hmul
  rw [hm_eq] at hceq2
  have heq : ω * (nb : Ordinal.{0}) + (kb + 1 : ℕ) = ω * (nb : Ordinal.{0}) + (kb + 2 : ℕ) :=
    hceq.trans hceq2.symm
  have hbad : (kb + 1 : ℕ) = kb + 2 := by
    exact_mod_cast (add_left_cancel_iff.mp heq)
  omega

/-- No `T`-triple has middle point `ω ^ 2` with source strictly below `ω ^ 2`. -/
theorem no_T_ge_omega_sq_of_lt {x b y : Ordinal.{0}} (hx : x < ω ^ 2) (hb : ω ^ 2 ≤ b) : ¬ T x b y := by
  intro h
  obtain ⟨nx, kx, rfl⟩ := decomp_lt_omega_sq hx
  have hkx : kx = 0 := decomp_limit_like (limit_like_of_T h).2
  subst hkx; simp only [Nat.cast_zero, add_zero] at hx h
  have hnx1 : 1 ≤ nx := by
    by_contra! h0
    have : nx = 0 := by omega
    subst this; simp at h
    exact not_lt_of_ge (omega_le_of_T h) Ordinal.omega0_pos
  have h2_lt : ω * (nx : Ordinal.{0}) + 2 < ω ^ 2 := omega_mul_add_nat_lt_omega_sq nx 2
  have h2_lt_y : ω * (nx : Ordinal.{0}) + 2 < y := (h2_lt.trans_le hb).trans ((unfold_T _ _ _).mp h).2.1
  have ht0 : T (ω * (nx : Ordinal.{0})) (ω * (nx : Ordinal.{0}) + 1)
      (ω * (nx : Ordinal.{0}) + 2) :=
    (T_lt_omega_sq_iff h2_lt).mpr ⟨nx, hnx1, rfl, rfl, rfl⟩
  obtain ⟨_, _, r⟩ := (unfold_T _ _ _).mp h
  let F : Finset Ordinal.{0} :=
    if nx = 1 then
      {ω * (nx : Ordinal.{0}), ω * (nx : Ordinal.{0}) + 1, ω * (nx : Ordinal.{0}) + 2, b}
    else
      {ω * ((nx - 1 : ℕ) : Ordinal.{0}) + 2, ω * (nx : Ordinal.{0}),
       ω * (nx : Ordinal.{0}) + 1, ω * (nx : Ordinal.{0}) + 2, b}
  have hFlt : ∀ z ∈ F, z < y := by
    intro z hz
    have hwy : b < y := ((unfold_T _ _ _).mp h).2.1
    by_cases h1 : nx = 1
    · simp only [F, h1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ((omega_mul_lt_omega_sq 1).trans_le hb).trans hwy
      · have h11 : ω * ((1 : ℕ) : Ordinal.{0}) + 1 < ω ^ 2 := by simpa using omega_mul_add_nat_lt_omega_sq 1 1
        exact (h11.trans_le hb).trans hwy
      · exact ((omega_mul_add_nat_lt_omega_sq 1 2).trans_le hb).trans hwy
      · exact hwy
    · simp only [F, h1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ((omega_mul_add_nat_lt_omega_sq (nx - 1) 2).trans_le hb).trans hwy
      · exact ((omega_mul_lt_omega_sq nx).trans_le hb).trans hwy
      · have hx1 := omega_mul_add_nat_lt_omega_sq nx 1; simp only [Nat.cast_one] at hx1; exact (hx1.trans_le hb).trans hwy
      · exact ((omega_mul_add_nat_lt_omega_sq nx 2).trans_le hb).trans hwy
      · exact hwy
  obtain ⟨f, hm, hfix, hpin, _, hkeep⟩ := r F hFlt
  have m0 : ω * (nx : Ordinal.{0}) ∈ F := by by_cases h1 : nx = 1 <;> simp [F, h1]
  have m1 : ω * (nx : Ordinal.{0}) + 1 ∈ F := by by_cases h1 : nx = 1 <;> simp [F, h1]
  have m2 : ω * (nx : Ordinal.{0}) + 2 ∈ F := by by_cases h1 : nx = 1 <;> simp [F, h1]
  have mw : b ∈ F := by by_cases h1 : nx = 1 <;> simp [F, h1]
  have f2_lt : f (ω * (nx : Ordinal.{0}) + 2) < ω * (nx : Ordinal.{0}) :=
    (hm _ m2 _ mw (h2_lt.trans_le hb)).trans_eq (hpin mw)
  have f2_lt_sq : f (ω * (nx : Ordinal.{0}) + 2) < ω ^ 2 :=
    f2_lt.trans (omega_mul_lt_omega_sq nx)
  have ft : T (f (ω * (nx : Ordinal.{0}))) (f (ω * (nx : Ordinal.{0}) + 1))
      (f (ω * (nx : Ordinal.{0}) + 2)) :=
    (hkeep _ m0 _ m1 _ m2 ⟨h2_lt_y, ht0⟩).2
  obtain ⟨m, hm1, _, _, hmeq⟩ := (T_lt_omega_sq_iff f2_lt_sq).mp ft
  have hm_lt : m < nx := by
    have : ω * (m : Ordinal.{0}) < ω * (nx : Ordinal.{0}) :=
      (lt_add_of_pos_right _ (by norm_num : (0 : Ordinal.{0}) < 2)).trans (by simpa [hmeq] using f2_lt)
    by_contra! hge
    exact not_lt_of_ge (omega_mul_le_of_le (Nat.cast_le.mpr hge)) this
  by_cases h1 : nx = 1
  · omega
  · have mp : ω * ((nx - 1 : ℕ) : Ordinal.{0}) + 2 ∈ F := by simp [F, h1]
    have hplt : ω * ((nx - 1 : ℕ) : Ordinal.{0}) + 2 < ω * (nx : Ordinal.{0}) := by
      have := omega_mul_add_nat_lt_mul_succ (nx - 1) 2
      have heq : nx - 1 + 1 = nx := by omega
      rwa [heq] at this
    have hfp := hfix _ mp hplt
    have hf0_gt : ω * ((nx - 1 : ℕ) : Ordinal.{0}) + 2 < f (ω * (nx : Ordinal.{0})) := by
      have := hm _ mp _ m0 hplt; rwa [hfp] at this
    have hm_le : m ≤ nx - 1 := by omega
    have hle_m : ω * (m : Ordinal.{0}) + 2 ≤ ω * ((nx - 1 : ℕ) : Ordinal.{0}) + 2 :=
      add_le_add_left (omega_mul_le_of_le (Nat.cast_le.mpr hm_le)) 2
    have h02 : f (ω * (nx : Ordinal.{0})) < ω * (m : Ordinal.{0}) + 2 := by
      rw [← hmeq]; exact ((unfold_T _ _ _).mp ft).1.trans ((unfold_T _ _ _).mp ft).2.1
    exact not_lt_of_ge hle_m (hf0_gt.trans h02)

theorem no_T_mid_omega_sq {x y : Ordinal.{0}} (hx : x < ω ^ 2) : ¬ T x (ω ^ 2) y :=
  no_T_ge_omega_sq_of_lt hx le_rfl

/-! ## 3. Key `ω ^ 2` triples -/

private lemma find_omega_mul_bound (F : Finset Ordinal.{0}) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ x ∈ F, x < ω ^ 2 → x < ω * (N : Ordinal.{0}) := by
  classical
  let G := F.filter (fun x => x < ω ^ 2)
  let N : ℕ := max 1 (G.sup (fun x =>
    if h : ∃ n k : ℕ, x = ω * (n : Ordinal.{0}) + k then h.choose + 1 else 1))
  refine ⟨N, le_max_left _ _, ?_⟩
  intro x hx hlt
  have hxG : x ∈ G := Finset.mem_filter.mpr ⟨hx, hlt⟩
  have hex : ∃ n k : ℕ, x = ω * (n : Ordinal.{0}) + k := decomp_lt_omega_sq hlt
  have hle_sup := Finset.le_sup (f := fun x =>
    if h : ∃ n k : ℕ, x = ω * (n : Ordinal.{0}) + k then h.choose + 1 else 1) hxG
  have hleN : hex.choose + 1 ≤ N :=
    (by simpa [dif_pos hex] using hle_sup : hex.choose + 1 ≤ _).trans (le_max_right _ _)
  obtain ⟨k, hk⟩ := hex.choose_spec
  rw [hk]
  exact (omega_mul_add_nat_lt_mul_succ hex.choose k).trans_le
    (omega_mul_le_of_le (Nat.cast_le.mpr hleN))

private lemma wsq_add_lt {j k : ℕ} (h : j < k) :
    (ω : Ordinal.{0}) ^ 2 + (j : Ordinal.{0}) < (ω : Ordinal.{0}) ^ 2 + (k : Ordinal.{0}) :=
  (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr h)

private lemma wsq_add_lt_iff {j k : ℕ} :
    (ω : Ordinal.{0}) ^ 2 + (j : Ordinal.{0}) < (ω : Ordinal.{0}) ^ 2 + (k : Ordinal.{0}) ↔ j < k := by
  rw [add_lt_add_iff_left, Nat.cast_lt]

private lemma wsq_add_ne_of_ne {j k : ℕ} (h : j ≠ k) :
    (ω : Ordinal.{0}) ^ 2 + (j : Ordinal.{0}) ≠ (ω : Ordinal.{0}) ^ 2 + (k : Ordinal.{0}) := by
  rcases lt_or_gt_of_ne h with hl | hg
  · exact ne_of_lt (wsq_add_lt hl)
  · exact ne_of_gt (wsq_add_lt hg)

private lemma lt_wsq_add_nat_iff {k : ℕ} {x : Ordinal.{0}} :
    x < (ω : Ordinal.{0}) ^ 2 + (k : Ordinal.{0}) ↔
      x < (ω : Ordinal.{0}) ^ 2 ∨ ∃ j : ℕ, j < k ∧ x = (ω : Ordinal.{0}) ^ 2 + j := by
  constructor
  · intro h
    by_cases hx : x < (ω : Ordinal.{0}) ^ 2
    · exact Or.inl hx
    · push Not at hx
      right
      have hsub : x - (ω : Ordinal.{0}) ^ 2 < (k : Ordinal.{0}) := by
        by_contra! hge
        have : (ω : Ordinal.{0}) ^ 2 + k ≤ (ω : Ordinal.{0}) ^ 2 + (x - (ω : Ordinal.{0}) ^ 2) :=
          (add_le_add_iff_left _).mpr hge
        rw [Ordinal.add_sub_cancel_of_le hx] at this
        exact not_lt_of_ge this h
      obtain ⟨j, hj⟩ := Ordinal.lt_omega0.mp (hsub.trans (Ordinal.natCast_lt_omega0 k))
      refine ⟨j, ?_, by rw [← hj, Ordinal.add_sub_cancel_of_le hx]⟩
      rw [hj] at hsub
      exact Nat.cast_lt.mp hsub
  · rintro (hx | ⟨j, hj, rfl⟩)
    · exact hx.trans_le le_self_add
    · exact wsq_add_lt hj

private lemma no_T_wsq_add_lt_two {x y z : Ordinal.{0}}
    (hz1 : (ω : Ordinal.{0}) ^ 2 ≤ z) (hz2 : z < (ω : Ordinal.{0}) ^ 2 + 2) : ¬ T x y z := by
  intro h
  obtain ⟨xy, yz, _⟩ := (unfold_T x y z).mp h
  have hz2' : z < (ω : Ordinal.{0}) ^ 2 + ((2 : ℕ) : Ordinal.{0}) := by simpa using hz2
  rcases lt_wsq_add_nat_iff.mp hz2' with hlt | ⟨j, hj, rfl⟩
  · exact not_lt_of_ge hz1 hlt
  · have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · simp only [Nat.cast_zero, add_zero] at h
      exact no_T_roof_omega_sq x y h
    · simp only [Nat.cast_one] at h yz
      have hy_le : y ≤ (ω : Ordinal.{0}) ^ 2 := by
        rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at yz; exact yz
      rcases eq_or_lt_of_le hy_le with rfl | hylt
      · exact no_T_mid_omega_sq xy h
      · exact no_T_roof_omega_sq x y (top_down h hylt (lt_add_of_pos_right _ zero_lt_one))

private lemma wsq_limit_like_eq {x y z : Ordinal.{0}} (hx1 : (ω : Ordinal.{0}) ^ 2 ≤ x)
    (h : T x y z) {k : ℕ} (hx2 : x < (ω : Ordinal.{0}) ^ 2 + (k : Ordinal.{0})) :
    x = (ω : Ordinal.{0}) ^ 2 := by
  rcases lt_wsq_add_nat_iff.mp hx2 with hlt | ⟨j, _, rfl⟩
  · exact absurd hlt (not_lt_of_ge hx1)
  · have : j = 0 := by
      by_contra hj
      have hpred : (ω : Ordinal.{0}) ^ 2 + ((j - 1 : ℕ) : Ordinal.{0}) < (ω : Ordinal.{0}) ^ 2 + (j : Ordinal.{0}) :=
        wsq_add_lt (Nat.sub_lt (Nat.pos_of_ne_zero hj) Nat.one_pos)
      obtain ⟨w, hw1, hw2⟩ := (limit_like_of_T h).2 _ hpred
      have hs : Order.succ ((ω : Ordinal.{0}) ^ 2 + ((j - 1 : ℕ) : Ordinal.{0})) ≤ w := Order.succ_le_of_lt hw1
      rw [Order.succ_eq_add_one, add_assoc] at hs
      have heq : ((j - 1 : ℕ) : Ordinal.{0}) + 1 = (j : Ordinal.{0}) := by norm_cast; omega
      rw [heq] at hs
      exact not_lt_of_ge hs hw2
    subst this; simp

theorem T_omega_sq_add_1_2 : T ((ω : Ordinal.{0}) ^ 2) ((ω : Ordinal.{0}) ^ 2 + 1) ((ω : Ordinal.{0}) ^ 2 + 2) := by
  classical
  refine (unfold_T _ _ _).mpr ⟨lt_add_of_pos_right _ zero_lt_one,
    (add_lt_add_iff_left _).mpr (by norm_num : (1 : Ordinal.{0}) < 2), ?_⟩
  intro F hF
  obtain ⟨N, _, hN⟩ := find_omega_mul_bound F
  let h : Ordinal.{0} → Ordinal.{0} := fun x =>
    if x < (ω : Ordinal.{0}) ^ 2 then x
    else if x = (ω : Ordinal.{0}) ^ 2 + ((0 : ℕ) : Ordinal.{0}) then ω * (N : Ordinal.{0})
    else if x = (ω : Ordinal.{0}) ^ 2 + ((1 : ℕ) : Ordinal.{0}) then (ω : Ordinal.{0}) ^ 2
    else 0
  have heq0 : h ((ω : Ordinal.{0}) ^ 2 + ((0 : ℕ) : Ordinal.{0})) = ω * (N : Ordinal.{0}) := by
    simp [h]
  have heq1 : h ((ω : Ordinal.{0}) ^ 2 + ((1 : ℕ) : Ordinal.{0})) = (ω : Ordinal.{0}) ^ 2 := by
    have hn : ¬ (ω : Ordinal.{0}) ^ 2 + ((1 : ℕ) : Ordinal.{0}) < (ω : Ordinal.{0}) ^ 2 :=
      not_lt_of_ge le_self_add
    have hne : (ω : Ordinal.{0}) ^ 2 + ((1 : ℕ) : Ordinal.{0}) ≠ (ω : Ordinal.{0}) ^ 2 + ((0 : ℕ) : Ordinal.{0}) :=
      wsq_add_ne_of_ne (by decide)
    simp [h, hn, hne]
  have hF' : ∀ x ∈ F, x < (ω : Ordinal.{0}) ^ 2 + ((2 : ℕ) : Ordinal.{0}) := fun x hx => by
    simpa using hF x hx
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases lt_wsq_add_nat_iff.mp (hF' x hx) with hxlt | ⟨jx, hjx, rfl⟩
    · rcases lt_wsq_add_nat_iff.mp (hF' y hy) with hylt | ⟨jy, hjy, rfl⟩
      · simpa [h, hxlt, hylt] using hxy
      · simp only [h, hxlt, ↓reduceIte]
        have : jy = 0 ∨ jy = 1 := by omega
        rcases this with rfl | rfl
        · simp [not_lt_of_ge (le_self_add : (ω : Ordinal.{0}) ^ 2 ≤ _)]; exact hN x hx hxlt
        · simp [not_lt_of_ge (le_self_add : (ω : Ordinal.{0}) ^ 2 ≤ _), wsq_add_ne_of_ne]; exact hxlt
    · rcases lt_wsq_add_nat_iff.mp (hF' y hy) with hylt | ⟨jy, hjy, rfl⟩
      · exact absurd hxy (not_lt_of_ge (hylt.le.trans le_self_add))
      · have hlt : jx < jy := wsq_add_lt_iff.mp hxy
        have : jx = 0 ∧ jy = 1 := by omega
        rcases this with ⟨rfl, rfl⟩
        rw [heq0, heq1]; exact omega_mul_lt_omega_sq N
  · intro x _ hxlt; simp [h, hxlt]
  · intro _; simpa using heq1
  · intro x hx
    rcases lt_wsq_add_nat_iff.mp (hF' x hx) with hxlt | ⟨jx, hjx, rfl⟩
    · simp only [h, hxlt, ↓reduceIte]; exact hxlt.trans (lt_add_of_pos_right _ zero_lt_one)
    · have : jx = 0 ∨ jx = 1 := by omega
      rcases this with rfl | rfl
      · rw [show h ((ω : Ordinal.{0}) ^ 2 + ((0 : ℕ) : Ordinal.{0})) = ω * (N : Ordinal.{0}) from heq0]; exact (omega_mul_lt_omega_sq N).trans (lt_add_of_pos_right _ zero_lt_one)
      · rw [show h ((ω : Ordinal.{0}) ^ 2 + ((1 : ℕ) : Ordinal.{0})) = (ω : Ordinal.{0}) ^ 2 from heq1]; exact lt_add_of_pos_right _ zero_lt_one
  · intro x _ y _ z _ ⟨hzc, ht⟩
    by_cases hzlt : z < (ω : Ordinal.{0}) ^ 2
    · have hxlt : x < (ω : Ordinal.{0}) ^ 2 :=
        (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hzlt
      have hylt : y < (ω : Ordinal.{0}) ^ 2 := ((unfold_T _ _ _).mp ht).2.1.trans hzlt
      simp only [h, hxlt, hylt, hzlt, ↓reduceIte]
      exact ⟨hzc, ht⟩
    · exact absurd ht (no_T_wsq_add_lt_two (le_of_not_gt hzlt) hzc)

theorem T_omega_sq_add_3_4 : T ((ω : Ordinal.{0}) ^ 2) ((ω : Ordinal.{0}) ^ 2 + 3) ((ω : Ordinal.{0}) ^ 2 + 4) := by
  classical
  refine (unfold_T _ _ _).mpr ⟨lt_add_of_pos_right _ (by norm_num : (0 : Ordinal.{0}) < 3),
    (add_lt_add_iff_left _).mpr (by norm_num : (3 : Ordinal.{0}) < 4), ?_⟩
  intro F hF
  obtain ⟨N, hN1, hN⟩ := find_omega_mul_bound F
  let h : Ordinal.{0} → Ordinal.{0} := fun x =>
    if x < (ω : Ordinal.{0}) ^ 2 then x
    else if x = (ω : Ordinal.{0}) ^ 2 + ((0 : ℕ) : Ordinal.{0}) then ω * (N : Ordinal.{0})
    else if x = (ω : Ordinal.{0}) ^ 2 + ((1 : ℕ) : Ordinal.{0}) then ω * (N : Ordinal.{0}) + 1
    else if x = (ω : Ordinal.{0}) ^ 2 + ((2 : ℕ) : Ordinal.{0}) then ω * (N : Ordinal.{0}) + 2
    else if x = (ω : Ordinal.{0}) ^ 2 + ((3 : ℕ) : Ordinal.{0}) then (ω : Ordinal.{0}) ^ 2
    else 0
  have hval : ∀ j : ℕ, j < 4 → h ((ω : Ordinal.{0}) ^ 2 + (j : Ordinal.{0})) =
      match j with
      | 0 => ω * (N : Ordinal.{0})
      | 1 => ω * (N : Ordinal.{0}) + 1
      | 2 => ω * (N : Ordinal.{0}) + 2
      | _ => (ω : Ordinal.{0}) ^ 2 := by
    intro j hj
    interval_cases j
    · simp [h]
    · simp [h, not_lt_of_ge (le_self_add : (ω : Ordinal.{0}) ^ 2 ≤ _), wsq_add_ne_of_ne]
    · simp [h, not_lt_of_ge (le_self_add : (ω : Ordinal.{0}) ^ 2 ≤ _), wsq_add_ne_of_ne]
    · simp [h, not_lt_of_ge (le_self_add : (ω : Ordinal.{0}) ^ 2 ≤ _), wsq_add_ne_of_ne]
  have heq0 : h ((ω : Ordinal.{0}) ^ 2) = ω * (N : Ordinal.{0}) := by simpa using hval 0 (by decide)
  have heq1 : h ((ω : Ordinal.{0}) ^ 2 + 1) = ω * (N : Ordinal.{0}) + 1 := by simpa using hval 1 (by decide)
  have heq2 : h ((ω : Ordinal.{0}) ^ 2 + 2) = ω * (N : Ordinal.{0}) + 2 := by simpa using hval 2 (by decide)
  have heq3 : h ((ω : Ordinal.{0}) ^ 2 + 3) = (ω : Ordinal.{0}) ^ 2 := by simpa using hval 3 (by decide)
  have hF' : ∀ x ∈ F, x < (ω : Ordinal.{0}) ^ 2 + ((4 : ℕ) : Ordinal.{0}) := fun x hx => by
    simpa using hF x hx
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases lt_wsq_add_nat_iff.mp (hF' x hx) with hxlt | ⟨jx, hjx, rfl⟩
    · rcases lt_wsq_add_nat_iff.mp (hF' y hy) with hylt | ⟨jy, hjy, rfl⟩
      · simpa [h, hxlt, hylt] using hxy
      · simp only [h, hxlt, ↓reduceIte]
        have hxN : x < ω * (N : Ordinal.{0}) := hN x hx hxlt
        change x < h ((ω : Ordinal.{0}) ^ 2 + (jy : Ordinal.{0}))
        rw [hval jy hjy]
        interval_cases jy
        · exact hxN
        · exact hxN.trans_le le_self_add
        · exact hxN.trans_le le_self_add
        · exact hxlt
    · rcases lt_wsq_add_nat_iff.mp (hF' y hy) with hylt | ⟨jy, hjy, rfl⟩
      · exact absurd hxy (not_lt_of_ge (hylt.le.trans le_self_add))
      · have hlt : jx < jy := wsq_add_lt_iff.mp hxy
        rw [hval jx hjx, hval jy hjy]
        interval_cases jx <;> interval_cases jy <;> first | omega | skip
        · exact lt_add_of_pos_right (ω * (N : Ordinal.{0})) zero_lt_one
        · exact lt_add_of_pos_right (ω * (N : Ordinal.{0})) (by norm_num : (0 : Ordinal.{0}) < 2)
        · exact omega_mul_lt_omega_sq N
        · exact (add_lt_add_iff_left _).mpr (by norm_num : (1 : Ordinal.{0}) < 2)
        · simpa using omega_mul_add_nat_lt_omega_sq N 1
        · simpa using omega_mul_add_nat_lt_omega_sq N 2
  · intro x _ hxlt; simp [h, hxlt]
  · intro _; exact heq3
  · intro x hx
    rcases lt_wsq_add_nat_iff.mp (hF' x hx) with hxlt | ⟨jx, hjx, rfl⟩
    · simp only [h, hxlt, ↓reduceIte]
      exact hxlt.trans (lt_add_of_pos_right _ (by norm_num : (0 : Ordinal.{0}) < 3))
    · rw [hval jx hjx]
      interval_cases jx
      · exact (omega_mul_lt_omega_sq N).trans (lt_add_of_pos_right ((ω : Ordinal.{0}) ^ 2) (by norm_num : (0 : Ordinal.{0}) < 3))
      · exact (show ω * (N : Ordinal.{0}) + 1 < (ω : Ordinal.{0}) ^ 2 by simpa using omega_mul_add_nat_lt_omega_sq N 1).trans
          (lt_add_of_pos_right _ (by norm_num : (0 : Ordinal.{0}) < 3))
      · exact (show ω * (N : Ordinal.{0}) + 2 < (ω : Ordinal.{0}) ^ 2 by simpa using omega_mul_add_nat_lt_omega_sq N 2).trans
          (lt_add_of_pos_right _ (by norm_num : (0 : Ordinal.{0}) < 3))
      · exact lt_add_of_pos_right _ (by norm_num : (0 : Ordinal.{0}) < 3)
  · intro x _ y _ z _ ⟨hzc, ht⟩
    by_cases hzlt : z < (ω : Ordinal.{0}) ^ 2
    · have hxlt : x < (ω : Ordinal.{0}) ^ 2 :=
        (((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hzlt
      have hylt : y < (ω : Ordinal.{0}) ^ 2 := ((unfold_T _ _ _).mp ht).2.1.trans hzlt
      simp only [h, hxlt, hylt, hzlt, ↓reduceIte]
      exact ⟨hzc, ht⟩
    · have hge : (ω : Ordinal.{0}) ^ 2 ≤ z := le_of_not_gt hzlt
      have hzc' : z < (ω : Ordinal.{0}) ^ 2 + ((4 : ℕ) : Ordinal.{0}) := by simpa using hzc
      rcases lt_wsq_add_nat_iff.mp hzc' with hl | ⟨jz, hjz, rfl⟩
      · exact absurd hl hzlt
      · interval_cases jz
        · exact absurd ht (no_T_wsq_add_lt_two hge (by simpa using wsq_add_lt (by decide : 0 < 2)))
        · exact absurd ht (no_T_wsq_add_lt_two hge (by simpa using wsq_add_lt (by decide : 1 < 2)))
        · -- z = ω^2 + 2
          simp only [Nat.cast_ofNat] at ht hzc ⊢
          have hy_lt : y < (ω : Ordinal.{0}) ^ 2 + ((2 : ℕ) : Ordinal.{0}) :=
            by simpa using ((unfold_T _ _ _).mp ht).2.1
          by_cases hxlt : x < (ω : Ordinal.{0}) ^ 2
          · rcases lt_wsq_add_nat_iff.mp hy_lt with hylt | ⟨jy, _, rfl⟩
            · exact absurd (top_down ht hylt (lt_add_of_pos_right _ (by norm_num)))
                (no_T_roof_omega_sq x y)
            · exact absurd ht (no_T_ge_omega_sq_of_lt hxlt le_self_add)
          · have hxeq : x = (ω : Ordinal.{0}) ^ 2 :=
              wsq_limit_like_eq (le_of_not_gt hxlt) ht
                ((((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hzc')
            subst hxeq
            rcases lt_wsq_add_nat_iff.mp hy_lt with hylt | ⟨jy, hjy, rfl⟩
            · exact absurd ((unfold_T _ _ _).mp ht).1 (not_lt_of_ge hylt.le)
            · have : jy = 1 := by
                have := wsq_add_lt_iff.mp (by simpa using ((unfold_T _ _ _).mp ht).1 :
                  (ω : Ordinal.{0}) ^ 2 + ((0 : ℕ) : Ordinal.{0}) < (ω : Ordinal.{0}) ^ 2 + (jy : Ordinal.{0}))
                omega
              subst this
              simp only [Nat.cast_one]
              rw [heq0, heq1, heq2]
              have hltN : ω * (N : Ordinal.{0}) + 2 < (ω : Ordinal.{0}) ^ 2 := by
                simpa using omega_mul_add_nat_lt_omega_sq N 2
              exact ⟨hltN.trans (lt_add_of_pos_right _ (by norm_num : (0 : Ordinal.{0}) < 4)),
                (T_lt_omega_sq_iff hltN).mpr ⟨N, hN1, rfl, rfl, rfl⟩⟩
        · -- z = ω^2 + 3
          simp only [Nat.cast_ofNat] at ht hzc ⊢
          have hy_lt : y < (ω : Ordinal.{0}) ^ 2 + ((3 : ℕ) : Ordinal.{0}) :=
            by simpa using ((unfold_T _ _ _).mp ht).2.1
          by_cases hxlt : x < (ω : Ordinal.{0}) ^ 2
          · rcases lt_wsq_add_nat_iff.mp hy_lt with hylt | ⟨jy, _, rfl⟩
            · exact absurd (top_down ht hylt (lt_add_of_pos_right _ (by norm_num)))
                (no_T_roof_omega_sq x y)
            · exact absurd ht (no_T_ge_omega_sq_of_lt hxlt le_self_add)
          · have hxeq : x = (ω : Ordinal.{0}) ^ 2 :=
              wsq_limit_like_eq (le_of_not_gt hxlt) ht
                ((((unfold_T _ _ _).mp ht).1.trans ((unfold_T _ _ _).mp ht).2.1).trans hzc')
            subst hxeq
            rcases lt_wsq_add_nat_iff.mp hy_lt with hylt | ⟨jy, hjy, rfl⟩
            · exact absurd ((unfold_T _ _ _).mp ht).1 (not_lt_of_ge hylt.le)
            · have : jy = 1 ∨ jy = 2 := by
                have := wsq_add_lt_iff.mp (by simpa using ((unfold_T _ _ _).mp ht).1 :
                  (ω : Ordinal.{0}) ^ 2 + ((0 : ℕ) : Ordinal.{0}) < (ω : Ordinal.{0}) ^ 2 + (jy : Ordinal.{0}))
                omega
              rcases this with rfl | rfl
              · simp only [Nat.cast_one] at ht
                have := roof_eq_add_two_of_succ ht
                have hbad : (3 : Ordinal.{0}) = 2 := (add_left_cancel_iff.mp this)
                norm_num at hbad
              · obtain ⟨x', y', _, _, ht'⟩ := roof_of_chain T_omega_sq_add_1_2 (by simpa using ht)
                exact absurd ht' (no_T_roof_omega_sq x' y')

theorem not_T_omega_sq_add_2_3 : ¬ T ((ω : Ordinal.{0}) ^ 2) ((ω : Ordinal.{0}) ^ 2 + 2) ((ω : Ordinal.{0}) ^ 2 + 3) := by
  intro h
  obtain ⟨x, y, _, _, ht⟩ := roof_of_chain T_omega_sq_add_1_2 h
  exact no_T_roof_omega_sq x y ht

theorem not_T_omega_sq_add_3_5 : ¬ T ((ω : Ordinal.{0}) ^ 2) ((ω : Ordinal.{0}) ^ 2 + 3) ((ω : Ordinal.{0}) ^ 2 + 5) := by
  intro h
  obtain ⟨x, y, hx, _, _, ht⟩ := mid_of_two_roofs T_omega_sq_add_3_4 h
    ((add_lt_add_iff_left _).mpr (by norm_num : (4 : Ordinal.{0}) < 5))
  exact no_T_mid_omega_sq hx ht

/-! ## 4. Realizations of `{(1,2,3)}` and `{(0,2,3)}` on `Fin 4` in `Ordinal.{0}` -/

def realizes4 (v : Fin 4 → Ordinal.{0}) (t012 t013 t023 t123 : Bool) : Prop :=
  StrictMono v ∧
  (T (v 0) (v 1) (v 2) ↔ t012 = true) ∧
  (T (v 0) (v 1) (v 3) ↔ t013 = true) ∧
  (T (v 0) (v 2) (v 3) ↔ t023 = true) ∧
  (T (v 1) (v 2) (v 3) ↔ t123 = true)

theorem realizes_123 : realizes4 ![0, ω, ω + 1, ω + 2] false false false true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    exact Ordinal.omega0_pos.trans (lt_add_of_pos_right _ (by norm_num : (0 : Ordinal.{0}) < 2))
  · simp; intro h; exact not_lt_of_ge (omega_le_of_T h) Ordinal.omega0_pos
  · simp; intro h; exact not_lt_of_ge (omega_le_of_T h) Ordinal.omega0_pos
  · simp; intro h; exact not_lt_of_ge (omega_le_of_T h) Ordinal.omega0_pos
  · simp
    have hlt : ω + 2 < (ω : Ordinal.{0}) ^ 2 := by
      simpa using omega_mul_add_nat_lt_omega_sq 1 2
    exact (T_lt_omega_sq_iff hlt).mpr ⟨1, le_rfl, by simp, by simp, by simp⟩

theorem realizes_023 : realizes4 ![(ω : Ordinal.{0}) ^ 2, ω ^ 2 + 1, ω ^ 2 + 3, ω ^ 2 + 4]
    false false true false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all; norm_num
  · simp; intro h
    have := roof_eq_add_two_of_succ h
    have hbad : (3 : Ordinal.{0}) = 2 := add_left_cancel_iff.mp this
    norm_num at hbad
  · simp; intro h
    have := roof_eq_add_two_of_succ h
    have hbad : (4 : Ordinal.{0}) = 2 := add_left_cancel_iff.mp this
    norm_num at hbad
  · simp; exact T_omega_sq_add_3_4
  · simp; intro h
    obtain ⟨w, hw1, hw2⟩ := (limit_like_of_T h).2 ((ω : Ordinal.{0}) ^ 2) (lt_add_of_pos_right _ zero_lt_one)
    have hs : Order.succ ((ω : Ordinal.{0}) ^ 2) ≤ w := Order.succ_le_of_lt hw1
    rw [Order.succ_eq_add_one] at hs
    exact not_lt_of_ge hs hw2

/-! ## 5. Exact `ω ^ 2 < v 0` lower bounds for `(T,T,F,F)`, `(T,F,T,F)`, and `(T,T,T,F)` -/

theorem omega_sq_lt_of_chain {v : Fin 4 → Ordinal.{0}}
    (h012 : T (v 0) (v 1) (v 2)) (h023 : T (v 0) (v 2) (v 3)) :
    (ω : Ordinal.{0}) ^ 2 < v 0 := by
  obtain ⟨x, y, _, _, ht⟩ := roof_of_chain h012 h023
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at ht
    exact no_T_roof_omega_sq x y ht
  · obtain ⟨n, _, _, _, hceq⟩ := (T_lt_omega_sq_iff hlt).mp ht
    have hlim := (limit_like_of_T h012).2
    rw [hceq] at hlim
    have hpred : ω * (n : Ordinal.{0}) + 1 < ω * (n : Ordinal.{0}) + 2 :=
      by simpa using omega_mul_add_lt (by decide : 1 < 2)
    obtain ⟨w, hw1, hw2⟩ := hlim _ hpred
    have hs : Order.succ (ω * (n : Ordinal.{0}) + 1) ≤ w := Order.succ_le_of_lt hw1
    rw [Order.succ_eq_add_one, ← omega_mul_add_two_eq] at hs
    exact not_lt_of_ge hs hw2

theorem omega_sq_lt_of_two_roofs {v : Fin 4 → Ordinal.{0}} (hv : StrictMono v)
    (h012 : T (v 0) (v 1) (v 2)) (h013 : T (v 0) (v 1) (v 3)) :
    (ω : Ordinal.{0}) ^ 2 < v 0 := by
  obtain ⟨x, y, _, h0y, _, ht⟩ := mid_of_two_roofs h012 h013 (hv (by decide : (2 : Fin 4) < 3))
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at ht
    exact no_T_mid_omega_sq (by rw [← heq]; exact lt_of_lt_of_le (by assumption) le_rfl) ht
  · obtain ⟨n, k, hnk⟩ := decomp_lt_omega_sq hlt
    have hk : k = 0 := by
      have hlim := (limit_like_of_T h012).2
      rw [hnk] at hlim
      exact decomp_limit_like hlim
    subst hk; simp only [Nat.cast_zero, add_zero] at hnk
    rw [hnk] at ht h0y
    have hnext : ω * (n : Ordinal.{0}) + 1 < (ω : Ordinal.{0}) ^ 2 := by
      simpa using omega_mul_add_nat_lt_omega_sq n 1
    have hle_y : ω * (n : Ordinal.{0}) + 1 ≤ y := by
      have := Order.succ_le_of_lt h0y; rwa [Order.succ_eq_add_one] at this
    have htd : T x (ω * (n : Ordinal.{0})) (ω * (n : Ordinal.{0}) + 1) := by
      rcases eq_or_lt_of_le hle_y with rfl | hgt
      · exact ht
      · exact top_down ht (lt_add_of_pos_right _ zero_lt_one) hgt
    obtain ⟨m, _, _, hbeq, _⟩ := (T_lt_omega_sq_iff hnext).mp htd
    have hpred : ω * (m : Ordinal.{0}) < ω * (n : Ordinal.{0}) := by
      rw [hbeq]; exact lt_add_of_pos_right _ zero_lt_one
    obtain ⟨w, hw1, hw2⟩ := (limit_like_of_T h012).2 (ω * (m : Ordinal.{0})) (by rwa [hnk])
    rw [hnk, hbeq] at hw2
    have hs : Order.succ (ω * (m : Ordinal.{0})) ≤ w := Order.succ_le_of_lt hw1
    rw [Order.succ_eq_add_one] at hs
    exact not_lt_of_ge hs hw2

end LogicUnity.CrossRepo.TriplesFin4Realize
