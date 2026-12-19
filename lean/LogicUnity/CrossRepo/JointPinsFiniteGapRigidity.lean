import LogicUnity.CrossRepo.JointPinsSlidingDichotomy
import LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer
import R1Calculator.Correctness

/-!
# JOINTPINS (`E` side): Finite-Gap Contraction, Arbitrary-Position Rigidity, and Finite-Gap Upper Pinning

Advances active `ROADMAP.md` Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E` side: `S_E = C_E`).
All results are unconditional in ZFC (arbitrary well-order `Ω` with `[LinearOrder Ω] [WellFoundedLT Ω]`,
no normal measure or large-cardinal hypothesis). This file does **not** settle `S_E = C_E` or rule out
all successor candidates for `p*`; it establishes four structural ZFC laws for finite successor gaps
across arbitrary-width `E n`-rows:

1. **Finite successor distance (`IterSucc : ℕ → Ω → Ω → Prop`):**
   `IterSucc 0 a b ↔ a = b` and `IterSucc (k + 1) a b ↔ ∃ c, IterSucc k a c ∧ c ⋖ b`.
   We prove uniqueness (`iterSucc_unique_right`), additivity (`iterSucc_add`), monotonicity
   (`iterSucc_mono`, `iterSucc_strictMono`), finiteness of the `≤ k`-step cone (`iterSucc_finite`),
   exact open-interval cardinality characterization (`iterSucc_Ioo_card_le` and converse
   `exists_iterSucc_of_Ioo_card_le` in any well-founded linear order), and on `Ordinal`:
   `iterSucc_ordinal_iff : IterSucc k a b ↔ b = a + (k : Ordinal)`.

2. **Finite-gap contraction across arbitrary-width `E n`-rows:**
   - `gap_inj_of_E`: for any `E n x y` and `j < n`, every finite `s ⊆ (y j, y (j + 1))` injects
     into `(x j, x (j + 1))` via an `E n`-response.
   - `iterSucc_target_of_source`: if `E n x y`, `j < n`, and `IterSucc (k + 1) (x j) (x (j + 1))`,
     then `∃ k' ≤ k, IterSucc (k' + 1) (y j) (y (j + 1))`.
   - `covBy_target_of_covBy_source`: immediate-successor (`k = 0`) specialization
     `x j ⋖ x (j + 1) → y j ⋖ y (j + 1)`.
   - `not_iterSucc_last_of_isLimit_roof`: if `E n x y`, `0 < n`, and `y n` is a limit
     (`∀ t < y n, ∃ u, t < u ∧ u < y n`), then `¬ IterSucc k (x (n - 1)) (x n)` for every `k : ℕ`.

3. **Arbitrary-position fixed-coordinate finite-gap rigidity:**
   - `eq_of_eq_of_iterSucc` / `eq_of_eq_of_covBy`: if `E n x y`, `j < n`, `x j = y j`, and
     `IterSucc k (x j) (x (j + 1))`, then `x (j + 1) = y (j + 1)`.
   - `eq_of_eq_of_iterSucc_chain`: if `x j = y j` and every consecutive source step from `j` to
     `j + m` is a finite successor gap, then `x (j + t) = y (j + t)` for all `t ≤ m`.
   - `eq_of_eq_of_lt_add_omega_ordinal`: on `Ordinal`, if `E n x y`, `j < n`, `x j = y j`, and
     `x (j + 1) < x j + ω`, then `x (j + 1) = y (j + 1)`.

4. **Finite-gap upper pinning, `FixedParam` collapse, and `leastFailParam` / `w1Thresh` exclusion:**
   - `posCopy_maps_into_iterSucc`: if `E n x y` (with **any** roof `y n` in `Ω`, not restricted
     to `< a`), `j < n`, `x (j + 1) < p`, `y j < p`, `y (j + 1) = p`, and
     `IterSucc (k + 1) (x j) (x (j + 1))`, then every `PosCopy a p (rowSupport n x y) f` sends
     `p` into the finite set `{u | ∃ k' ≤ k, IterSucc (k' + 1) (y j) u}`.
   - `fixedParam_of_finiteGap_row`: under `[NoMaxOrder Ω]`, `∀ q < p, FixedParam a q`, and `p < a`,
     any such finite-gap witness row forces `FixedParam a p` (via
     `JointPinsSlidingDichotomy.fixedParam_of_finite_images`).
   - `not_finiteGap_row_at_leastFailParam`: at `S_E < C_E`, `p* = leastFailParam` cannot be
     `y (j + 1)` of ANY finite-gap `E n`-row anywhere in `Ω` with `x (j + 1) < p*` and `y j < p*`.
   - `E1_of_covBy_row` & `not_covBy_row_at_w1Thresh`: for `k = 0` (`x j ⋖ x (j + 1)`), any
     single-pair witness with `y n < b` directly yields `E 1 (p, a) (p, b)` (no `NoMaxOrder`),
     excluding such `covBy`-rows at `w1Thresh h` for every failing pair `a ≤ b`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.JointPinsFiniteGapRigidity

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer

set_option linter.unusedSectionVars false

universe u

/-! ## Part 1: Finite Successor Distance (`IterSucc`) -/

section IterSuccDefs

variable {Ω : Type u} [LinearOrder Ω]

/-- `IterSucc k a b` means `b` is reached from `a` by exactly `k` immediate-successor (`⋖`) steps. -/
def IterSucc : ℕ → Ω → Ω → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ c, IterSucc k a c ∧ c ⋖ b

theorem iterSucc_zero {a b : Ω} : IterSucc 0 a b ↔ a = b := Iff.rfl

theorem iterSucc_one {a b : Ω} : IterSucc 1 a b ↔ a ⋖ b :=
  ⟨fun ⟨_, h0, hcov⟩ => h0 ▸ hcov, fun hcov => ⟨a, rfl, hcov⟩⟩

theorem covBy_unique_right {a b₁ b₂ : Ω} (h₁ : a ⋖ b₁) (h₂ : a ⋖ b₂) : b₁ = b₂ := by
  rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
  · exact absurd hlt (h₂.2 h₁.lt)
  · exact heq
  · exact absurd hgt (h₁.2 h₂.lt)

theorem iterSucc_le : ∀ {k : ℕ} {a b : Ω}, IterSucc k a b → a ≤ b
  | 0, _, _, h => le_of_eq h
  | _ + 1, _, _, ⟨_, hk, hcov⟩ => (iterSucc_le hk).trans hcov.le

theorem iterSucc_lt_of_pos : ∀ {k : ℕ} {a b : Ω}, 0 < k → IterSucc k a b → a < b
  | 0, _, _, hpos, _ => absurd hpos (Nat.lt_irrefl 0)
  | _ + 1, _, _, _, ⟨_, hk, hcov⟩ => (iterSucc_le hk).trans_lt hcov.lt

theorem iterSucc_add : ∀ {k m : ℕ} {a c : Ω},
    IterSucc (k + m) a c ↔ ∃ b, IterSucc k a b ∧ IterSucc m b c
  | _, 0, _, _ => ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, hk, hm⟩ => hm ▸ hk⟩
  | k, m + 1, a, c => by
    constructor
    · rintro ⟨d, hkm, hdc⟩
      obtain ⟨b, hkb, hmbd⟩ := (iterSucc_add (k := k) (m := m)).mp hkm
      exact ⟨b, hkb, ⟨d, hmbd, hdc⟩⟩
    · rintro ⟨b, hkb, ⟨d, hmbd, hdc⟩⟩
      exact ⟨d, (iterSucc_add (k := k) (m := m)).mpr ⟨b, hkb, hmbd⟩, hdc⟩

theorem iterSucc_unique_right : ∀ {k : ℕ} {a b₁ b₂ : Ω},
    IterSucc k a b₁ → IterSucc k a b₂ → b₁ = b₂
  | 0, _, _, _, h₁, h₂ => h₁.symm.trans h₂
  | _ + 1, _, _, _, ⟨_, h₁, hc₁⟩, ⟨_, h₂, hc₂⟩ => by
    have heq := iterSucc_unique_right h₁ h₂
    subst heq
    exact covBy_unique_right hc₁ hc₂

theorem iterSucc_mono {k₁ k₂ : ℕ} {a b₁ b₂ : Ω}
    (hle : k₁ ≤ k₂) (h₁ : IterSucc k₁ a b₁) (h₂ : IterSucc k₂ a b₂) : b₁ ≤ b₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨b₁', hb₁', hm⟩ := iterSucc_add.mp h₂
  have heq := iterSucc_unique_right hb₁' h₁
  subst heq
  exact iterSucc_le hm

theorem iterSucc_strictMono {k₁ k₂ : ℕ} {a b₁ b₂ : Ω}
    (hlt : k₁ < k₂) (h₁ : IterSucc k₁ a b₁) (h₂ : IterSucc k₂ a b₂) : b₁ < b₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  have h2' : IterSucc (k₁ + (m + 1)) a b₂ := by
    simpa only [Nat.succ_add, Nat.add_succ] using h₂
  obtain ⟨b₁', hb₁', hm⟩ := iterSucc_add.mp h2'
  have heq := iterSucc_unique_right hb₁' h₁
  subst heq
  exact iterSucc_lt_of_pos (Nat.succ_pos m) hm

theorem iterSucc_finite : ∀ (k : ℕ) (a : Ω),
    Set.Finite {u : Ω | ∃ k' ≤ k, IterSucc k' a u}
  | 0, a => by
    refine (Set.finite_singleton a).subset ?_
    rintro u ⟨k', hk', hu⟩
    obtain rfl : k' = 0 := Nat.le_zero.mp hk'
    exact Set.mem_singleton_iff.mpr hu.symm
  | k + 1, a => by
    have hsub : Set.Finite {u : Ω | IterSucc (k + 1) a u} :=
      Set.Subsingleton.finite fun u hu v hv => iterSucc_unique_right hu hv
    refine ((iterSucc_finite k a).union hsub).subset ?_
    rintro u ⟨k', hk', hu⟩
    rcases Nat.le_succ_iff.mp hk' with hle | rfl
    · exact Or.inl ⟨k', hle, hu⟩
    · exact Or.inr hu

theorem iterSucc_Ioo_card_le : ∀ {k : ℕ} {a b : Ω},
    IterSucc (k + 1) a b →
    ∀ s : Finset Ω, (∀ u ∈ s, a < u ∧ u < b) → s.card ≤ k
  | 0, a, b, h1, s, hs => by
    have hcov : a ⋖ b := iterSucc_one.mp h1
    have hempty : s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      exact hcov.2 (hs u hu).1 (hs u hu).2
    simp [hempty]
  | k + 1, a, b, ⟨c, hk, hcb⟩, s, hs => by
    classical
    have herase : ∀ u ∈ s.erase c, a < u ∧ u < c := by
      intro u hu
      have hne : u ≠ c := (Finset.mem_erase.mp hu).1
      have hus : u ∈ s := (Finset.mem_erase.mp hu).2
      have hle : u ≤ c := by
        by_contra hgt
        exact hcb.2 (lt_of_not_ge hgt) (hs u hus).2
      exact ⟨(hs u hus).1, lt_of_le_of_ne hle hne⟩
    have hih : (s.erase c).card ≤ k := iterSucc_Ioo_card_le hk (s.erase c) herase
    by_cases hc : c ∈ s
    · have hcard : (s.erase c).card + 1 = s.card := Finset.card_erase_add_one hc
      omega
    · have hcard : (s.erase c).card = s.card := by simp [Finset.erase_eq_of_notMem hc]
      omega

theorem exists_iterSucc_of_Ioo_card_le [WellFoundedLT Ω] :
    ∀ (k : ℕ) {a b : Ω}, a < b →
    (∀ s : Finset Ω, (∀ u ∈ s, a < u ∧ u < b) → s.card ≤ k) →
    ∃ k' ≤ k, IterSucc (k' + 1) a b
  | 0, a, b, hab, hcard => by
    refine ⟨0, le_rfl, iterSucc_one.mpr ⟨hab, fun c hac hcb => ?_⟩⟩
    have h1 := hcard {c} (by intro u hu; simp only [Finset.mem_singleton] at hu; subst hu; exact ⟨hac, hcb⟩)
    simp at h1
  | k + 1, a, b, hab, hcard => by
    by_cases hne : ∃ u : Ω, a < u ∧ u < b
    · let S : Set Ω := {u : Ω | a < u ∧ u < b}
      let m : Ω := WellFounded.min wellFounded_lt S hne
      have hmS : m ∈ S := WellFounded.min_mem wellFounded_lt S hne
      have hmMin : ∀ u ∈ S, ¬ u < m := fun u hu => WellFounded.not_lt_min wellFounded_lt S hu
      have ham : a ⋖ m := ⟨hmS.1, fun u hau hum =>
        hmMin u ⟨hau, hum.trans hmS.2⟩ hum⟩
      have hmb : m < b := hmS.2
      have hcard_m : ∀ s : Finset Ω, (∀ u ∈ s, m < u ∧ u < b) → s.card ≤ k := by
        classical
        intro s hs
        have hm_not : m ∉ s := fun hms => lt_irrefl m (hs m hms).1
        have hins : (insert m s).card ≤ k + 1 := by
          refine hcard (insert m s) ?_
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hus
          · exact hmS
          · exact ⟨hmS.1.trans (hs u hus).1, (hs u hus).2⟩
        rw [Finset.card_insert_of_notMem hm_not] at hins
        omega
      obtain ⟨k', hk'le, hk'⟩ := exists_iterSucc_of_Ioo_card_le k hmb hcard_m
      refine ⟨k' + 1, Nat.succ_le_succ hk'le, ?_⟩
      have hsum : IterSucc (1 + (k' + 1)) a b :=
        iterSucc_add.mpr ⟨m, iterSucc_one.mpr ham, hk'⟩
      simpa only [Nat.add_comm 1 (k' + 1)] using hsum
    · push Not at hne
      exact ⟨0, Nat.zero_le _, iterSucc_one.mpr ⟨hab, fun c hac hcb =>
        (not_lt.mpr (hne c hac)) hcb⟩⟩

end IterSuccDefs

section IterSuccOrdinal

/-- On `Ordinal`, `IterSucc k a b` holds iff `b = a + (k : Ordinal)`. -/
theorem iterSucc_ordinal_iff : ∀ {k : ℕ} {a b : Ordinal.{u}},
    IterSucc k a b ↔ b = a + (k : Ordinal.{u})
  | 0, a, b => by
    simp [IterSucc, eq_comm]
  | k + 1, a, b => by
    constructor
    · rintro ⟨c, hk, hcb⟩
      have hc : c = a + (k : Ordinal.{u}) := iterSucc_ordinal_iff.mp hk
      subst hc
      have hsucc : b = Order.succ (a + (k : Ordinal.{u})) := by
        have hcov := Order.covBy_succ (a + (k : Ordinal.{u}))
        exact covBy_unique_right hcb hcov
      rw [hsucc, Order.succ_eq_add_one, Nat.cast_succ, add_assoc]
    · intro hb
      refine ⟨a + (k : Ordinal.{u}), iterSucc_ordinal_iff.mpr rfl, ?_⟩
      rw [hb, Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
      exact Order.covBy_succ (a + (k : Ordinal.{u}))

end IterSuccOrdinal

/-! ## Part 2: Finite-Gap Contraction Across Arbitrary-Width `E n`-Rows -/

section FiniteGapContraction

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Every finite subset of a target gap `(y j, y (j + 1))` injects into the corresponding
source gap `(x j, x (j + 1))` via an `E n`-response. -/
theorem gap_inj_of_E {n j : ℕ} {x y : ℕ → Ω} (hE : E n x y) (hj : j < n)
    (s : Finset Ω) (hs : ∀ u ∈ s, y j < u ∧ u < y (j + 1)) :
    ∃ g : Ω → Ω, Set.InjOn g s ∧ ∀ u ∈ s, x j < g u ∧ g u < x (j + 1) := by
  classical
  have hyj_lt : y j < y n := hE.shape.right j n hj le_rfl
  by_cases hjn : j + 1 < n
  · have hyj1_lt : y (j + 1) < y n := hE.shape.right (j + 1) n hjn le_rfl
    let F : Finset Ω := insert (y j) (insert (y (j + 1)) s)
    have hlow : ∀ z ∈ F, z < y n := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hyj_lt
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hyj1_lt
        · exact (hs z hz).2.trans hyj1_lt
    obtain ⟨g, rg⟩ := hE.respond F hlow
    have hpinj : g (y j) = x j := rg.pin j (le_of_lt hj) (by simp [F])
    have hpinj1 : g (y (j + 1)) = x (j + 1) := rg.pin (j + 1) (Nat.succ_le_of_lt hj) (by simp [F])
    have hsF : ∀ u ∈ s, u ∈ F := fun u hu =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
    refine ⟨g, ?_, ?_⟩
    · intro u hu v hv hgv
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact absurd hgv (ne_of_lt (rg.mono u (hsF u hu) v (hsF v hv) hlt))
      · rfl
      · exact absurd hgv (ne_of_gt (rg.mono v (hsF v hv) u (hsF u hu) hgt))
    · intro u hu
      refine ⟨?_, ?_⟩
      · rw [← hpinj]
        exact rg.mono (y j) (by simp [F]) u (hsF u hu) (hs u hu).1
      · rw [← hpinj1]
        exact rg.mono u (hsF u hu) (y (j + 1)) (by simp [F]) (hs u hu).2
  · have hjeq : j + 1 = n := by omega
    let F : Finset Ω := insert (y j) s
    have hlow : ∀ z ∈ F, z < y n := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hyj_lt
      · simpa only [hjeq] using (hs z hz).2
    obtain ⟨g, rg⟩ := hE.respond F hlow
    have hpinj : g (y j) = x j := rg.pin j (le_of_lt hj) (by simp [F])
    have hsF : ∀ u ∈ s, u ∈ F := fun u hu => Finset.mem_insert_of_mem hu
    refine ⟨g, ?_, ?_⟩
    · intro u hu v hv hgv
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact absurd hgv (ne_of_lt (rg.mono u (hsF u hu) v (hsF v hv) hlt))
      · rfl
      · exact absurd hgv (ne_of_gt (rg.mono v (hsF v hv) u (hsF u hu) hgt))
    · intro u hu
      refine ⟨?_, ?_⟩
      · rw [← hpinj]
        exact rg.mono (y j) (by simp [F]) u (hsF u hu) (hs u hu).1
      · simpa only [hjeq] using rg.bound u (hsF u hu)

/-- **Finite-gap contraction across arbitrary-width `E n`-rows:**
if `E n x y`, `j < n`, and the source gap `(x j, x (j + 1))` has finite successor length `k + 1`,
then the target gap `(y j, y (j + 1))` has finite successor length `k' + 1 ≤ k + 1`. -/
theorem iterSucc_target_of_source {n j k : ℕ} {x y : ℕ → Ω}
    (hE : E n x y) (hj : j < n) (hgap : IterSucc (k + 1) (x j) (x (j + 1))) :
    ∃ k' ≤ k, IterSucc (k' + 1) (y j) (y (j + 1)) := by
  classical
  have hy_lt : y j < y (j + 1) := hE.shape.right j (j + 1) (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj)
  refine exists_iterSucc_of_Ioo_card_le k hy_lt ?_
  intro s hs
  obtain ⟨g, hinj, hmem⟩ := gap_inj_of_E hE hj s hs
  have hcard_eq : (s.image g).card = s.card := Finset.card_image_of_injOn hinj
  rw [← hcard_eq]
  refine iterSucc_Ioo_card_le hgap (s.image g) ?_
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  exact hmem u hu

/-- **Immediate-successor (`⋖`) preservation across arbitrary-width `E n`-rows:**
if `E n x y`, `j < n`, and `x j ⋖ x (j + 1)`, then `y j ⋖ y (j + 1)`. -/
theorem covBy_target_of_covBy_source {n j : ℕ} {x y : ℕ → Ω}
    (hE : E n x y) (hj : j < n) (hcov : x j ⋖ x (j + 1)) :
    y j ⋖ y (j + 1) := by
  obtain ⟨k', hk', hiter⟩ := iterSucc_target_of_source hE hj (iterSucc_one.mpr hcov)
  obtain rfl : k' = 0 := Nat.le_zero.mp hk'
  exact iterSucc_one.mp hiter

/-- **Limit-roof finite-gap exclusion:** if `E n x y` has `0 < n` and limit roof `y n`
(`∀ t < y n, ∃ u, t < u ∧ u < y n`), then the last source gap `(x (n - 1), x n)` is never a
finite successor gap. -/
theorem not_iterSucc_last_of_isLimit_roof {n : ℕ} {x y : ℕ → Ω}
    (hE : E n x y) (hn : 0 < n) (hlim : ∀ t < y n, ∃ u, t < u ∧ u < y n) :
    ∀ k : ℕ, ¬ IterSucc k (x (n - 1)) (x n) := by
  intro k hgap
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hj : n - 1 < n := Nat.sub_lt hn Nat.zero_lt_one
  rcases k with _ | k
  · have hlt : x (n - 1) < x n := hE.shape.left (n - 1) n hj le_rfl
    exact lt_irrefl _ (hgap ▸ hlt)
  · have hgap' : IterSucc (k + 1) (x (n - 1)) (x (n - 1 + 1)) := by
      simpa only [hsub] using hgap
    obtain ⟨k', _, hiter⟩ := iterSucc_target_of_source hE hj hgap'
    rw [hsub] at hiter
    obtain ⟨c, _, hcov⟩ := hiter
    obtain ⟨u, hcu, huyn⟩ := hlim c hcov.lt
    exact hcov.2 hcu huyn

end FiniteGapContraction

/-! ## Part 3: Arbitrary-Position Fixed-Coordinate Finite-Gap Rigidity -/

section FixedCoordRigidity

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Arbitrary-position fixed-coordinate finite-gap rigidity:**
if `E n x y`, `j < n`, `x j = y j`, and `IterSucc k (x j) (x (j + 1))`, then `x (j + 1) = y (j + 1)`. -/
theorem eq_of_eq_of_iterSucc {n j k : ℕ} {x y : ℕ → Ω}
    (hE : E n x y) (hj : j < n) (heq : x j = y j)
    (hgap : IterSucc k (x j) (x (j + 1))) :
    x (j + 1) = y (j + 1) := by
  rcases k with _ | k
  · have hlt : x j < x (j + 1) :=
      hE.shape.left j (j + 1) (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj)
    exact absurd hgap (ne_of_lt hlt)
  · obtain ⟨k', hk'le, hiter⟩ := iterSucc_target_of_source hE hj hgap
    rw [← heq] at hiter
    have hle1 : y (j + 1) ≤ x (j + 1) :=
      iterSucc_mono (Nat.succ_le_succ hk'le) hiter hgap
    have hle2 : x (j + 1) ≤ y (j + 1) := hE.shape.le (j + 1) (Nat.succ_le_of_lt hj)
    exact le_antisymm hle2 hle1

/-- Immediate-successor (`⋖`) case of arbitrary-position fixed-coordinate rigidity. -/
theorem eq_of_eq_of_covBy {n j : ℕ} {x y : ℕ → Ω}
    (hE : E n x y) (hj : j < n) (heq : x j = y j) (hcov : x j ⋖ x (j + 1)) :
    x (j + 1) = y (j + 1) :=
  eq_of_eq_of_iterSucc hE hj heq (iterSucc_one.mpr hcov)

/-- **Finite-gap chain rigidity:** if `E n x y`, `j + m ≤ n`, `x j = y j`, and every source step
from `j` to `j + m` is a finite successor gap, then `x (j + t) = y (j + t)` for all `t ≤ m`. -/
theorem eq_of_eq_of_iterSucc_chain {n j m : ℕ} {x y : ℕ → Ω}
    (hE : E n x y) (hjm : j + m ≤ n) (heq : x j = y j)
    (hchain : ∀ t < m, ∃ k : ℕ, IterSucc k (x (j + t)) (x (j + t + 1))) :
    ∀ t ≤ m, x (j + t) = y (j + t) := by
  intro t ht
  induction t with
  | zero => simpa using heq
  | succ t ih =>
    have ht_lt : t < m := Nat.lt_of_succ_le ht
    have hprev : x (j + t) = y (j + t) := ih (le_of_lt ht_lt)
    obtain ⟨k, hk⟩ := hchain t ht_lt
    have hstep : j + t < n := by omega
    simpa only [Nat.add_assoc] using eq_of_eq_of_iterSucc hE hstep hprev hk

/-- On `Ordinal`, if `E n x y`, `j < n`, `x j = y j`, and `x (j + 1) < x j + ω`, then
`x (j + 1) = y (j + 1)`. -/
theorem eq_of_eq_of_lt_add_omega_ordinal {n j : ℕ} {x y : ℕ → Ordinal.{u}}
    (hE : E n x y) (hj : j < n) (heq : x j = y j)
    (hlt : x (j + 1) < x j + Ordinal.omega0) :
    x (j + 1) = y (j + 1) := by
  have hx_lt : x j < x (j + 1) :=
    hE.shape.left j (j + 1) (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj)
  have hsub : x (j + 1) - x j < Ordinal.omega0 := by
    by_contra hge
    rw [not_lt] at hge
    have hle : x j + Ordinal.omega0 ≤ x j + (x (j + 1) - x j) := add_le_add_right hge (x j)
    rw [Ordinal.add_sub_cancel_of_le hx_lt.le] at hle
    exact not_lt_of_ge hle hlt
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hsub
  have hadd : x (j + 1) = x j + (k : Ordinal.{u}) := by
    rw [← hk, Ordinal.add_sub_cancel_of_le hx_lt.le]
  exact eq_of_eq_of_iterSucc hE hj heq (iterSucc_ordinal_iff.mpr hadd)

end FixedCoordRigidity

/-! ## Part 4: Finite-Gap Upper Pinning, `FixedParam` Collapse, and `leastFailParam` / `w1Thresh` Exclusion -/

section FiniteGapUpperPinning

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Finite support of an `E n`-row `(x, y)` (all coordinates `x i, y i` for `i ≤ n`). -/
noncomputable def rowSupport (n : ℕ) (x y : ℕ → Ω) : Finset Ω := by
  classical
  exact (Finset.range (n + 1)).image x ∪ (Finset.range (n + 1)).image y

theorem mem_rowSupport_left {n i : ℕ} {x y : ℕ → Ω} (hi : i ≤ n) :
    x i ∈ rowSupport n x y := by
  classical
  unfold rowSupport
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem mem_rowSupport_right {n i : ℕ} {x y : ℕ → Ω} (hi : i ≤ n) :
    y i ∈ rowSupport n x y := by
  classical
  unfold rowSupport
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem rowSupport_lt_of_roof_lt {n : ℕ} {x y : ℕ → Ω} {b : Ω}
    (hE : E n x y) (hyn : y n < b) :
    ∀ z ∈ rowSupport n x y, z < b := by
  classical
  intro z hz
  unfold rowSupport at hz
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hle : x i ≤ y n :=
      (hE.shape.le i hin).trans (by
        rcases hin.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (hE.shape.right i n hlt le_rfl).le)
    exact hle.trans_lt hyn
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases hin.eq_or_lt with rfl | hlt
    · exact hyn
    · exact (hE.shape.right i n hlt le_rfl).trans hyn

/-- **Finite-gap `PosCopy` image confinement (unrestricted roof `y n`):**
if `E n x y`, `j < n`, `x (j + 1) < p`, `y j < p`, `y (j + 1) = p`, and
`IterSucc (k + 1) (x j) (x (j + 1))`, then every `PosCopy a p (rowSupport n x y) f` maps `p`
into `{u | ∃ k' ≤ k, IterSucc (k' + 1) (y j) u}`. -/
theorem posCopy_maps_into_iterSucc {a p : Ω} {n j k : ℕ} {x y : ℕ → Ω}
    (hE : E n x y) (hj : j < n) (hxp : x (j + 1) < p) (hyjp : y j < p) (hyp : y (j + 1) = p)
    (hgap : IterSucc (k + 1) (x j) (x (j + 1)))
    {f : Ω → Ω} (hf : PosCopy a p (rowSupport n x y) f) :
    ∃ k' ≤ k, IterSucc (k' + 1) (y j) (f p) := by
  have hE' : E n (f ∘ x) (f ∘ y) :=
    hf.keep n x y hE (fun i hi => ⟨mem_rowSupport_left hi, mem_rowSupport_right hi⟩)
  have hxj_lt : x j < p :=
    (hE.shape.left j (j + 1) (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj)).trans hxp
  have hfxj : (f ∘ x) j = x j :=
    hf.fix (x j) (mem_rowSupport_left (le_of_lt hj)) hxj_lt
  have hfxj1 : (f ∘ x) (j + 1) = x (j + 1) :=
    hf.fix (x (j + 1)) (mem_rowSupport_left (Nat.succ_le_of_lt hj)) hxp
  have hfyj : (f ∘ y) j = y j :=
    hf.fix (y j) (mem_rowSupport_right (le_of_lt hj)) hyjp
  have hgap' : IterSucc (k + 1) ((f ∘ x) j) ((f ∘ x) (j + 1)) := by
    rw [hfxj, hfxj1]; exact hgap
  obtain ⟨k', hk'le, hiter⟩ := iterSucc_target_of_source hE' hj hgap'
  rw [hfyj] at hiter
  refine ⟨k', hk'le, ?_⟩
  simpa only [Function.comp_apply, hyp] using hiter

/-- **Finite-gap `FixedParam` collapse:** under `[NoMaxOrder Ω]`, `∀ q < p, FixedParam a q`,
and `p < a`, if `p` is `y (j + 1)` of ANY finite-gap `E n`-row in `Ω` with `x (j + 1) < p` and
`y j < p`, then `FixedParam a p` holds. -/
theorem fixedParam_of_finiteGap_row [NoMaxOrder Ω] {a p : Ω}
    (hprev : ∀ q < p, FixedParam a q) (hpa : p < a)
    {n j k : ℕ} {x y : ℕ → Ω}
    (hE : E n x y) (hj : j < n) (hxp : x (j + 1) < p) (hyjp : y j < p) (hyp : y (j + 1) = p)
    (hgap : IterSucc k (x j) (x (j + 1))) :
    FixedParam a p := by
  rcases k with _ | k
  · have hlt : x j < x (j + 1) :=
      hE.shape.left j (j + 1) (Nat.lt_succ_self j) (Nat.succ_le_of_lt hj)
    exact absurd hgap (ne_of_lt hlt)
  · refine fixedParam_of_finite_images hprev ⟨y j, hyjp⟩ hpa (rowSupport n x y) ?_
    refine (iterSucc_finite (k + 1) (y j)).subset ?_
    rintro u ⟨f, hf, rfl⟩
    obtain ⟨k', hk'le, hiter⟩ := posCopy_maps_into_iterSucc hE hj hxp hyjp hyp hgap hf
    exact ⟨k' + 1, Nat.succ_le_succ hk'le, hiter⟩

/-- **`leastFailParam` finite-gap exclusion:** when `S_E < C_E`, `p* = leastFailParam` cannot be
`y (j + 1)` of ANY finite-gap `E n`-row anywhere in `Ω` with `x (j + 1) < p*` and `y j < p*`. -/
theorem not_finiteGap_row_at_leastFailParam [NoMaxOrder Ω] (hreg : OmegaRegular Ω)
    (hgap_se : (iterCore hreg 1).1 < coreLimit hreg)
    {n j k : ℕ} {x y : ℕ → Ω}
    (hE : E n x y) (hj : j < n)
    (hxp : x (j + 1) < leastFailParam hreg hgap_se)
    (hyjp : y j < leastFailParam hreg hgap_se)
    (hyp : y (j + 1) = leastFailParam hreg hgap_se) :
    ¬ IterSucc k (x j) (x (j + 1)) := fun hfg =>
  leastFailParam_not_fixedParam hreg hgap_se
    (fixedParam_of_finiteGap_row
      (fun _ hq => fixedParam_of_lt_leastFailParam hreg hgap_se hq)
      (leastFailParam_lt_stageOne hreg hgap_se)
      hE hj hxp hyjp hyp hfg)

/-- **Single-pair immediate-successor (`covBy`) row pinning (no `NoMaxOrder`):**
for ANY single pair `a ≤ b` and `p < a`, if `E 1 (q, a) (q, b)` holds for all `q < p` and
`E n x y` has `y n < b`, `j < n`, `x j ⋖ x (j + 1)`, `x (j + 1) < p`, `y j < p`, `y (j + 1) = p`,
then `E 1 (p, a) (p, b)` holds directly. -/
theorem E1_of_covBy_row {a b p : Ω} (hab : a ≤ b) (hpa : p < a)
    (hbelow : ∀ q < p, E 1 (cons q (fun _ => a)) (cons q (fun _ => b)))
    {n j : ℕ} {x y : ℕ → Ω}
    (hE : E n x y) (hyn : y n < b) (hj : j < n)
    (hcov : x j ⋖ x (j + 1)) (hxp : x (j + 1) < p) (hyjp : y j < p) (hyp : y (j + 1) = p) :
    E 1 (cons p (fun _ => a)) (cons p (fun _ => b)) := by
  classical
  have hycov : y j ⋖ p := hyp ▸ covBy_target_of_covBy_source hE hj hcov
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F low => ?_⟩
  · intro i i' hii' hi'
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := by omega
    exact hpa
  · intro i i' hii' hi'
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := by omega
    exact hpa.trans_le hab
  · rintro (_ | i) hi
    exacts [le_rfl, hab]
  · let G : Finset Ω := F ∪ rowSupport n x y
    have hFG : F ⊆ G := Finset.subset_union_left
    have hSG : rowSupport n x y ⊆ G := Finset.subset_union_right
    have hGb : ∀ z ∈ G, z < b := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · simpa [cons] using low z hz
      · exact rowSupport_lt_of_roof_lt hE hyn z hz
    let L : Finset Ω := G.filter (· < p)
    have hL : L.Nonempty := ⟨y j, Finset.mem_filter.mpr ⟨hSG (mem_rowSupport_right (le_of_lt hj)), hyjp⟩⟩
    let q : Ω := L.max' hL
    have hqp : q < p := (Finset.mem_filter.mp (L.max'_mem hL)).2
    obtain ⟨g, rg⟩ := (hbelow q hqp).respond G (fun z hz => by simpa [cons] using hGb z hz)
    have hfix_lt : ∀ z ∈ G, z < p → g z = z := by
      intro z hz hzp
      have hzq : z ≤ q := L.le_max' z (Finset.mem_filter.mpr ⟨hz, hzp⟩)
      rcases hzq.lt_or_eq with hlt | rfl
      · exact rg.fix z hz hlt
      · exact rg.pin 0 (by decide) hz
    have hE' : E n (g ∘ x) (g ∘ y) :=
      rg.keep n x y hE (fun i hi => ⟨hSG (mem_rowSupport_left hi), hSG (mem_rowSupport_right hi)⟩)
    have hxj_lt : x j < p := hcov.lt.trans hxp
    have hgxj : (g ∘ x) j = x j :=
      hfix_lt (x j) (hSG (mem_rowSupport_left (le_of_lt hj))) hxj_lt
    have hgxj1 : (g ∘ x) (j + 1) = x (j + 1) :=
      hfix_lt (x (j + 1)) (hSG (mem_rowSupport_left (Nat.succ_le_of_lt hj))) hxp
    have hgyj : (g ∘ y) j = y j :=
      hfix_lt (y j) (hSG (mem_rowSupport_right (le_of_lt hj))) hyjp
    have hcov' : (g ∘ x) j ⋖ (g ∘ x) (j + 1) := by
      rw [hgxj, hgxj1]; exact hcov
    have hgycov : y j ⋖ g p := by
      have h := covBy_target_of_covBy_source hE' hj hcov'
      rw [hgyj] at h
      simpa only [Function.comp_apply, hyp] using h
    have hgp : g p = p := covBy_unique_right hgycov hycov
    refine ⟨g, fun u hu v hv huv => rg.mono u (hFG hu) v (hFG hv) huv,
      fun u hu hup => hfix_lt u (hFG hu) hup, ?_,
      fun u hu => rg.bound u (hFG hu),
      fun m u v hEuv hmem => rg.keep m u v hEuv (fun i hi => ⟨hFG (hmem i hi).1, hFG (hmem i hi).2⟩)⟩
    intro i hi hmem
    rcases i with _ | i
    · simpa [cons] using hgp
    · have hb : b < b := by simpa [cons] using low _ hmem
      exact absurd hb (lt_irrefl b)

/-- **`w1Thresh` exclusion for `covBy`-rows:** for ANY failing pair `a ≤ b` (`HasFailParam a b`),
`w1Thresh h` cannot be `y (j + 1)` of any `E n`-row with `y n < b`, `x j ⋖ x (j + 1)`,
`x (j + 1) < w1Thresh h`, and `y j < w1Thresh h`. -/
theorem not_covBy_row_at_w1Thresh {a b : Ω} (hab : a ≤ b) (h : HasFailParam a b)
    {n j : ℕ} {x y : ℕ → Ω}
    (hE : E n x y) (hyn : y n < b) (hj : j < n)
    (hcov : x j ⋖ x (j + 1))
    (hxp : x (j + 1) < w1Thresh h) (hyjp : y j < w1Thresh h) (hyp : y (j + 1) = w1Thresh h) :
    False := by
  have hE1 : E 1 (cons (w1Thresh h) (fun _ => a)) (cons (w1Thresh h) (fun _ => b)) :=
    E1_of_covBy_row hab (w1Thresh_lt_left h)
      (fun q hq => E1_of_lt_w1Thresh h hq)
      hE hyn hj hcov hxp hyjp hyp
  exact w1Thresh_not_E1 h hE1

end FiniteGapUpperPinning

/-! ## Part 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd oZero 1 oZero
private def oTwo : ONote := ONote.oadd oZero 2 oZero
private def oThree : ONote := ONote.oadd oZero 3 oZero
private def oOmega : ONote := ONote.oadd oOne 1 oZero
private def oOmegaPlusOne : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPlusTwo : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaSq : ONote := ONote.oadd oTwo 1 oZero
private def oOmegaSqPlusOne : ONote := ONote.oadd oTwo 1 oOne
private def oOmegaSqPlusTwo : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaCube : ONote := ONote.oadd oThree 1 oZero
private def oOmegaCubePlusThree : ONote := ONote.oadd oThree 1 oThree
private def oOmegaCubePlusFour : ONote := ONote.oadd oThree 1 (ONote.oadd oZero 4 oZero)

/-- Concrete `< ε₀` finite-gap / successor-rigidity checks via `R1Calculator.endpoint` and
`R1Calculator.intervalCheck` (`by decide`):
- Successor fixed-gap endpoints: `endpoint (ω + 1) = ω + 1` and `endpoint (ω^2 + 1) = ω^2 + 1`
  (any successor reaches nothing above itself);
- Finite-gap reach at limit bases: `endpoint ω = ω + 1`, `endpoint (ω^2) = ω^2 + 2`,
  `endpoint (ω^3) = ω^3 + 3`, with `intervalCheck` confirming exact sharp cutoffs at `+1`, `+2`, `+3`. -/
theorem r1calc_finite_gap_checks :
    endpoint oOmegaPlusOne = oOmegaPlusOne ∧
    intervalCheck ⟨oOmegaPlusOne, by decide⟩ ⟨oOmegaPlusTwo, by decide⟩ = false ∧
    endpoint oOmegaSqPlusOne = oOmegaSqPlusOne ∧
    intervalCheck ⟨oOmegaSqPlusOne, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = false ∧
    endpoint oOmega = oOmegaPlusOne ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaPlusOne, by decide⟩ = true ∧
    endpoint oOmegaCube = oOmegaCubePlusThree ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubePlusThree, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaCube, by decide⟩ ⟨oOmegaCubePlusFour, by decide⟩ = false := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.JointPinsFiniteGapRigidity

open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms iterSucc_zero
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms iterSucc_one
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms covBy_unique_right
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms iterSucc_le
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms iterSucc_lt_of_pos
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms iterSucc_add
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms iterSucc_unique_right
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms iterSucc_mono
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms iterSucc_strictMono
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms iterSucc_finite
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms iterSucc_Ioo_card_le
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms exists_iterSucc_of_Ioo_card_le
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms iterSucc_ordinal_iff
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms gap_inj_of_E
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms iterSucc_target_of_source
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms covBy_target_of_covBy_source
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms not_iterSucc_last_of_isLimit_roof
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms eq_of_eq_of_iterSucc
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms eq_of_eq_of_covBy
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms eq_of_eq_of_iterSucc_chain
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms eq_of_eq_of_lt_add_omega_ordinal
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms posCopy_maps_into_iterSucc
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms fixedParam_of_finiteGap_row
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms not_finiteGap_row_at_leastFailParam
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms E1_of_covBy_row
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms not_covBy_row_at_w1Thresh
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity in
#print axioms r1calc_finite_gap_checks
