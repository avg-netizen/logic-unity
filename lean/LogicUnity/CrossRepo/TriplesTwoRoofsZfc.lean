import LogicUnity.CrossRepo.RoadmapTriples
import Mathlib.Order.Cofinal
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# `TRIPLES` — Unconditional ZFC Realization of `(T, T, F, F)`, `ω₁` Reflection Club, and Cofinal-Roof Necessary Laws

For `ROADMAP.md` active target `TRIPLES` (explicitly excluding the shelved 4-point clique
`(T, T, T, T)`), this standalone module proves unconditionally in ZFC (`Ordinal.{0}`):

1. **Cofinal necessary laws** (on any well-order `Ω`):
   - `cofinal_mid_of_two_roofs`: `T a b c → T a b d → c < d → ∀ p < a, ∃ x y, p < x ∧ x < a ∧ a < y ∧ y < b ∧ T x a y`.
   - `cofinal_roof_of_chain`: `T a b c → T a c d → ∀ p < a, ∃ x y, p < x ∧ x < y ∧ y < a ∧ T x y a`.
   - `two_roofs_below_of_chain`: on `Ordinal.{0}`, any realization of `T a b c ∧ T a c d`
     (such as tables `#6 (T, F, T, F)` or `#7 (T, T, T, F)`) forces a limit-roof triple `T x y a`
     and hence a two-roof configuration `T x y z ∧ T x y w` (`z < w < a`) strictly below `a`.
2. **`ω₁` reflection-club theorem** (`κ := (Cardinal.aleph 1).ord`):
   - `exists_isReflPt_above` and `isReflPt_iSup_of_strictMono`: the set `IsReflPt` of countable
     limit ordinals `α < ω₁` closed under neg-witnesses for `¬ T x y ω₁` and finite
     `{<, T, R, U}`-diagram reflection is closed and unbounded (a club) in `ω₁`.
   - `T_alpha_kappa_succ2`: every `α` with `IsReflPt α` satisfies `T α ω₁ (ω₁ + 2)` (and hence
     `T α ω₁ (ω₁ + 1)`).
   - `T_alpha_beta_succ1`: every `α < β` in `IsReflPt` satisfies `T α β (β + 1)`.
   - `exists_arbitrary_long_succ1_chain`: for every `n : ℕ`, there exists a strictly increasing
     `v : Fin n → Ordinal.{0}` with `∀ i < j, T (v i) (v j) (v j + 1)`.
3. **Unconditional ZFC realization of `(T, T, F, F)` (`{(0, 1, 2), (0, 1, 3)}`)**:
   - `realizes_TTFF_exists`: via a dichotomy on whether any limit ordinal in `Ordinal.{0}` is a
     roof of a `T`-triple (using the least limit roof in Case A and `![α, ω₁, ω₁ + 1, ω₁ + 2]`
     in Case B), `(T, T, F, F)` is realized in `Ordinal.{0}` with zero large-cardinal assumptions.
   - `six_realized_fin4_inter_closed`: all 6 currently realized `Fin 4` tables are closed under
     pairwise intersection.
-/

namespace LogicUnity.CrossRepo.TriplesTwoRoofsZfc

open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open LogicUnity.CrossRepo.RoadmapTriples
open Ordinal Cardinal

private abbrev O := Ordinal.{0}

/-! ## 1. General reflection necessary laws -/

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

theorem isSuccLimit_of_T {a b c : O} (h : T a b c) : Order.IsSuccLimit a := by
  obtain ⟨⟨z, hz⟩, hlim⟩ := limit_like_of_T h
  rw [Ordinal.isSuccLimit_iff]
  refine ⟨ne_of_gt (lt_of_le_of_lt zero_le hz), ?_⟩
  rw [Order.isSuccPrelimit_iff_succ_lt]
  intro x hx
  obtain ⟨y, xy, ya⟩ := hlim x hx
  exact (Order.succ_le_of_lt xy).trans_lt ya

/-- Any two-roof configuration `T a b c ∧ T a b d` (`c < d`) forces cofinally many `x < a`
to witness `T x a y` for some `y ∈ (a, b)`. -/
theorem cofinal_mid_of_two_roofs {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c d : Ω} (h1 : T a b c) (h2 : T a b d) (cd : c < d) :
    ∀ p < a, ∃ x y, p < x ∧ x < a ∧ a < y ∧ y < b ∧ T x a y := by
  classical
  intro p pa
  obtain ⟨ab, bc, _⟩ := (unfold_T a b c).mp h1
  obtain ⟨_, bd, r⟩ := (unfold_T a b d).mp h2
  obtain ⟨f, hm, hfix, hpin, hbd, hkeep⟩ := r {p, a, b, c} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [pa.trans ((ab.trans bc).trans cd), (ab.trans bc).trans cd, bd, cd])
  have hfp : f p = p := hfix p (by simp) pa
  have hfb : f b = a := hpin (by simp)
  have hpx : p < f a := hfp ▸ hm p (by simp) a (by simp) pa
  have hfa : f a < a := (hm a (by simp) b (by simp) ab).trans_eq hfb
  have hfc1 : a < f c := hfb ▸ hm b (by simp) c (by simp) bc
  have hfc2 : f c < b := hbd c (by simp)
  have ht : T (f a) (f b) (f c) :=
    (hkeep a (by simp) b (by simp) c (by simp) ⟨cd, h1⟩).2
  rw [hfb] at ht
  exact ⟨f a, f c, hpx, hfa, hfc1, hfc2, ht⟩

/-- Any chain `T a b c ∧ T a c d` forces `a` to be the roof of cofinally many earlier
`T`-triples `T x y a` (`p < x < y < a`). -/
theorem cofinal_roof_of_chain {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    {a b c d : Ω} (h1 : T a b c) (h2 : T a c d) :
    ∀ p < a, ∃ x y, p < x ∧ x < y ∧ y < a ∧ T x y a := by
  classical
  intro p pa
  obtain ⟨ab, bc, _⟩ := (unfold_T a b c).mp h1
  obtain ⟨_, cd, r⟩ := (unfold_T a c d).mp h2
  obtain ⟨f, hm, hfix, hpin, _, hkeep⟩ := r {p, a, b, c} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [pa.trans ((ab.trans bc).trans cd), (ab.trans bc).trans cd, bc.trans cd, cd])
  have hfp : f p = p := hfix p (by simp) pa
  have hfc : f c = a := hpin (by simp)
  have hpx : p < f a := hfp ▸ hm p (by simp) a (by simp) pa
  have hfa : f a < f b := hm a (by simp) b (by simp) ab
  have hfb : f b < a := (hm b (by simp) c (by simp) bc).trans_eq hfc
  have ht : T (f a) (f b) (f c) :=
    (hkeep a (by simp) b (by simp) c (by simp) ⟨cd, h1⟩).2
  rw [hfc] at ht
  exact ⟨f a, f b, hpx, hfa, hfb, ht⟩

/-- On `Ordinal.{0}`, any chain `T a b c ∧ T a c d` (hence any realization of tables `#6` or `#7`)
forces a limit-roof triple `T x y a` and a two-roof configuration strictly below `a`. -/
theorem two_roofs_below_of_chain {a b c d : O} (h1 : T a b c) (h2 : T a c d) :
    ∃ x y z w : O, x < y ∧ y < z ∧ z < w ∧ w < a ∧ T x y z ∧ T x y w := by
  have hlim : Order.IsSuccLimit a := isSuccLimit_of_T h1
  obtain ⟨x, y, _, hxy, hya, ht⟩ := cofinal_roof_of_chain h1 h2 0 hlim.bot_lt
  have hy1 : y + 1 < a := by
    rw [← Order.succ_eq_add_one]
    exact hlim.succ_lt hya
  have hy2 : y + 2 < a := by
    have : y + 2 = Order.succ (y + 1) := by
      rw [Order.succ_eq_add_one, add_assoc]
      norm_num
    rw [this]
    exact hlim.succ_lt hy1
  have hlt1 : y < y + 1 := lt_add_one y
  have hlt2 : y + 1 < y + 2 := by
    have : y + 2 = (y + 1) + 1 := by rw [add_assoc]; norm_num
    rw [this]; exact lt_add_one (y + 1)
  exact ⟨x, y, y + 1, y + 2, hxy, hlt1, hlt2, hy2,
    top_down ht hlt1 hy1, top_down ht (hlt1.trans hlt2) hy2⟩

/-! ## 2. The `ω₁` reflection club for `T` in ZFC -/

/-- `ω₁` as an ordinal in `Ordinal.{0}`. -/
noncomputable abbrev kappa1 : O := (Cardinal.aleph 1 : Cardinal.{0}).ord

private lemma kappa1_isRegular : (Cardinal.aleph 1 : Cardinal.{0}).IsRegular :=
  Cardinal.isRegular_aleph_one

private lemma aleph0_lt_aleph1 : (ℵ₀ : Cardinal.{0}) < Cardinal.aleph 1 := by
  rw [← Cardinal.aleph_zero]
  exact Cardinal.aleph_lt_aleph.mpr zero_lt_one

private lemma kappa1_isSuccLimit : Order.IsSuccLimit kappa1 :=
  Cardinal.isSuccLimit_ord (le_of_lt aleph0_lt_aleph1)

private lemma countable_Iio_of_lt_kappa1 {γ : O} (hγ : γ < kappa1) : Countable (Set.Iio γ) := by
  have hlt : γ.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hγ
  have hle : γ.card ≤ ℵ₀ := by
    rw [← Cardinal.aleph_zero]
    exact Order.le_of_lt_succ (by simpa [Order.succ_eq_add_one] using hlt)
  have hmk : #(Set.Iio γ) ≤ Cardinal.lift.{1, 0} ℵ₀ := by
    rw [Cardinal.mk_Iio_ordinal]
    exact Cardinal.lift_le.mpr hle
  exact Cardinal.mk_le_aleph0_iff.mp (by simpa using hmk)

private lemma small_of_countable' (ι : Type*) [Countable ι] : Small.{0} ι :=
  small_of_injective (Countable.exists_injective_nat ι).choose_spec

private lemma iSup_lt_kappa1 {ι : Type*} [Countable ι] (f : ι → O) (hf : ∀ i, f i < kappa1) :
    ⨆ i, f i < kappa1 := by
  haveI : Small.{0} ι := small_of_countable' ι
  let e : ι ≃ Shrink.{0} ι := equivShrink ι
  have heq : (⨆ i, f i) = ⨆ j : Shrink.{0} ι, f (e.symm j) := by
    apply le_antisymm
    · exact ciSup_le' (fun i => by
        have : f i = f (e.symm (e i)) := by simp [e]
        rw [this]
        exact Ordinal.le_iSup (fun j => f (e.symm j)) (e i))
    · exact ciSup_le' (fun j => Ordinal.le_iSup f (e.symm j))
  rw [heq]
  haveI : Countable (Shrink.{0} ι) := Countable.of_equiv ι e
  apply Ordinal.lift_iSup_lt_of_lt_cof
  · rw [Ordinal.lift_id, kappa1_isRegular.cof_ord]
    simp [Cardinal.mk_le_aleph0.trans_lt aleph0_lt_aleph1]
  · intro j
    exact hf (e.symm j)

private lemma add_omega_lt_kappa1 {γ : O} (hγ : γ < kappa1) : γ + ω < kappa1 := by
  have hEq : γ + ω = ⨆ n : ℕ, (γ + (n : O)) := by
    rw [← Ordinal.iSup_natCast, Ordinal.add_iSup]
  rw [hEq]
  apply iSup_lt_kappa1
  intro n
  induction n with
  | zero => simpa using hγ
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← Order.succ_eq_add_one]
    exact kappa1_isSuccLimit.succ_lt ih

/-- Auxiliary binary and unary predicates recording `T`-triples at roof `ω₁` and `ω₁ + 1`. -/
def Rω₁ (x y : O) : Prop := T x y kappa1
def Uω₁ (x : O) : Prop := T x kappa1 (kappa1 + 1)

/-- A countable limit ordinal `α < ω₁` closed under neg-witnesses for `¬ T x y ω₁` and
finite `{<, T, Rω₁, Uω₁}`-diagram reflection. -/
def IsReflPt (α : O) : Prop :=
  α < kappa1 ∧
  Order.IsSuccLimit α ∧
  (∀ x < α, ∀ y < α, x < y → ¬ T x y kappa1 → ∃ w < α, y < w ∧ ¬ T x y w) ∧
  (∀ F : Finset O, (∀ z ∈ F, z < kappa1) →
    ∃ h : O → O,
      (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, x < α → h x = x) ∧
      (∀ x ∈ F, h x < α) ∧
      (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, T x y z → T (h x) (h y) (h z)) ∧
      (∀ x ∈ F, ∀ y ∈ F, Rω₁ x y → Rω₁ (h x) (h y)) ∧
      (∀ x ∈ F, Uω₁ x → Uω₁ (h x)))

/-- Finite `{<, T, Rω₁, Uω₁}`-diagram schemas with designated parameter positions. -/
private abbrev DiagSchema :=
  Σ n : ℕ, (Fin n → Bool) × (Fin n × Fin n × Fin n → Bool) × (Fin n × Fin n → Bool) × (Fin n → Bool)

private def SchemaHolds (s : DiagSchema) (p : Fin s.1 → O) (w : Fin s.1 → O) : Prop :=
  StrictMono w ∧
  (∀ i, w i < kappa1) ∧
  (∀ i, s.2.1 i = true → w i = p i) ∧
  (∀ i j k, s.2.2.1 (i, j, k) = true → T (w i) (w j) (w k)) ∧
  (∀ i j, s.2.2.2.1 (i, j) = true → Rω₁ (w i) (w j)) ∧
  (∀ i, s.2.2.2.2 i = true → Uω₁ (w i))

private lemma exists_neg_witness_lt_kappa1 {x y : O} (hxy : x < y) (hy : y < kappa1)
    (hnot : ¬ T x y kappa1) : ∃ w < kappa1, y < w ∧ ¬ T x y w := by
  by_contra hall
  push Not at hall
  apply hnot
  refine top_cofinal hxy hy (fun q hq => ?_)
  let w := max (y + 1) (q + 1)
  have hw_lt : w < kappa1 := by
    apply max_lt
    · rw [← Order.succ_eq_add_one]; exact kappa1_isSuccLimit.succ_lt hy
    · rw [← Order.succ_eq_add_one]; exact kappa1_isSuccLimit.succ_lt hq
  have hqw : q < w := (lt_add_one q).trans_le (le_max_right _ _)
  have hyw : y < w := (lt_add_one y).trans_le (le_max_left _ _)
  exact ⟨w, hqw, hw_lt, hall w hw_lt hyw⟩

open scoped Classical in
private noncomputable def negBound (γ : O) (p : Set.Iio γ × Set.Iio γ) : O :=
  if h : p.1.1 < p.2.1 ∧ p.2.1 < kappa1 ∧ ¬ T p.1.1 p.2.1 kappa1 then
    (Classical.choose (exists_neg_witness_lt_kappa1 h.1 h.2.1 h.2.2)) + 1
  else 0

private lemma negBound_lt_kappa1 {γ : O} (p : Set.Iio γ × Set.Iio γ) : negBound γ p < kappa1 := by
  classical
  unfold negBound
  split_ifs with h
  · rw [← Order.succ_eq_add_one]
    exact kappa1_isSuccLimit.succ_lt (Classical.choose_spec (exists_neg_witness_lt_kappa1 h.1 h.2.1 h.2.2)).1
  · exact kappa1_isSuccLimit.bot_lt

open scoped Classical in
private noncomputable def diagBound (γ : O) (q : Σ s : DiagSchema, Fin s.1 → Set.Iio γ) : O :=
  if h : ∃ w : Fin q.1.1 → O, SchemaHolds q.1 (fun i => (q.2 i).1) w then
    (⨆ i : Fin q.1.1, Classical.choose h i) + 1
  else 0

private lemma diagBound_lt_kappa1 {γ : O} (q : Σ s : DiagSchema, Fin s.1 → Set.Iio γ) :
    diagBound γ q < kappa1 := by
  classical
  unfold diagBound
  split_ifs with h
  · rw [← Order.succ_eq_add_one]
    apply kappa1_isSuccLimit.succ_lt
    apply iSup_lt_kappa1
    intro i
    exact (Classical.choose_spec h).2.1 i
  · exact kappa1_isSuccLimit.bot_lt

private noncomputable def reflStep (γ : O) : O :=
  max (γ + ω) (max (⨆ p : Set.Iio γ × Set.Iio γ, negBound γ p)
                   (⨆ q : Σ s : DiagSchema, Fin s.1 → Set.Iio γ, diagBound γ q))

private lemma reflStep_lt_kappa1 {γ : O} (hγ : γ < kappa1) : reflStep γ < kappa1 := by
  haveI : Countable (Set.Iio γ) := countable_Iio_of_lt_kappa1 hγ
  unfold reflStep
  apply max_lt
  · exact add_omega_lt_kappa1 hγ
  · apply max_lt
    · exact iSup_lt_kappa1 _ (fun p => negBound_lt_kappa1 p)
    · exact iSup_lt_kappa1 _ (fun q => diagBound_lt_kappa1 q)

private lemma lt_reflStep (γ : O) : γ < reflStep γ :=
  (lt_add_of_pos_right γ Ordinal.omega0_pos).trans_le (le_max_left _ _)

private lemma add_omega_le_reflStep (γ : O) : γ + ω ≤ reflStep γ :=
  le_max_left _ _

/-- `IsReflPt` is unbounded in `ω₁`. -/
theorem exists_isReflPt_above (β : O) (hβ : β < kappa1) : ∃ α, β < α ∧ IsReflPt α := by
  classical
  let seq : ℕ → O := Nat.rec (β + 1) (fun _ prev => reflStep prev)
  have hseq_lt : ∀ m, seq m < kappa1 := by
    intro m
    induction m with
    | zero =>
      change β + 1 < kappa1
      rw [← Order.succ_eq_add_one]
      exact kappa1_isSuccLimit.succ_lt hβ
    | succ m ih => exact reflStep_lt_kappa1 ih
  have hseq_mono : StrictMono seq :=
    strictMono_nat_of_lt_succ (fun m => lt_reflStep (seq m))
  let α : O := ⨆ m : ℕ, seq m
  have hα_lt : α < kappa1 := iSup_lt_kappa1 seq hseq_lt
  have hβα : β < α :=
    (lt_add_one β).trans_le (Ordinal.le_iSup seq 0)
  have hα_lim : Order.IsSuccLimit α := by
    rw [Ordinal.isSuccLimit_iff]
    refine ⟨ne_of_gt (lt_of_le_of_lt zero_le hβα), ?_⟩
    rw [Order.isSuccPrelimit_iff_succ_lt]
    intro x hx
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hx
    have h1 : Order.succ x < seq m + ω :=
      (Order.succ_le_of_lt hm).trans_lt (lt_add_of_pos_right (seq m) Ordinal.omega0_pos)
    have h2 : seq m + ω ≤ seq (m + 1) := add_omega_le_reflStep (seq m)
    exact (h1.trans_le h2).trans_le (Ordinal.le_iSup seq (m + 1))
  refine ⟨α, hβα, hα_lt, hα_lim, ?_, ?_⟩
  · -- Neg-witness closure
    intro x hx y hy hxy hnot
    obtain ⟨m1, hm1⟩ := Ordinal.lt_iSup_iff.mp hx
    obtain ⟨m2, hm2⟩ := Ordinal.lt_iSup_iff.mp hy
    let m := max m1 m2
    have hxm : x < seq m := hm1.trans_le (hseq_mono.monotone (le_max_left _ _))
    have hym : y < seq m := hm2.trans_le (hseq_mono.monotone (le_max_right _ _))
    haveI : Countable (Set.Iio (seq m)) := countable_Iio_of_lt_kappa1 (hseq_lt m)
    haveI : Small.{0} (Set.Iio (seq m) × Set.Iio (seq m)) := small_of_countable' _
    have hcond : x < y ∧ y < kappa1 ∧ ¬ T x y kappa1 := ⟨hxy, hy.trans hα_lt, hnot⟩
    let w := Classical.choose (exists_neg_witness_lt_kappa1 hcond.1 hcond.2.1 hcond.2.2)
    have hw_spec := Classical.choose_spec (exists_neg_witness_lt_kappa1 hcond.1 hcond.2.1 hcond.2.2)
    have hw_le : w + 1 ≤ seq (m + 1) := by
      have hnb : negBound (seq m) (⟨x, hxm⟩, ⟨y, hym⟩) = w + 1 := by
        unfold negBound
        rw [dif_pos hcond]
      calc w + 1 = negBound (seq m) (⟨x, hxm⟩, ⟨y, hym⟩) := hnb.symm
        _ ≤ ⨆ p : Set.Iio (seq m) × Set.Iio (seq m), negBound (seq m) p :=
            Ordinal.le_iSup _ _
        _ ≤ max (⨆ p : Set.Iio (seq m) × Set.Iio (seq m), negBound (seq m) p)
                (⨆ q : Σ s : DiagSchema, Fin s.1 → Set.Iio (seq m), diagBound (seq m) q) :=
            le_max_left _ _
        _ ≤ reflStep (seq m) := le_max_right _ _
    exact ⟨w, (lt_add_one w).trans_le (hw_le.trans (Ordinal.le_iSup seq (m + 1))),
      hw_spec.2.1, hw_spec.2.2⟩
  · -- Finite `{<, T, Rω₁, Uω₁}`-diagram reflection
    intro F hF
    let Flo := F.filter (· < α)
    have hex_m : ∃ m : ℕ, ∀ x ∈ Flo, x < seq m := by
      by_cases hne : Flo.Nonempty
      · let mx := Flo.max' hne
        have hmx : mx < α := (Finset.mem_filter.mp (Finset.max'_mem Flo hne)).2
        obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hmx
        exact ⟨m, fun x hx => (Finset.le_max' Flo x hx).trans_lt hm⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, fun x hx => by simp [hne] at hx⟩
    obtain ⟨m, hm⟩ := hex_m
    haveI : Countable (Set.Iio (seq m)) := countable_Iio_of_lt_kappa1 (hseq_lt m)
    haveI : Small.{0} (Σ s' : DiagSchema, Fin s'.1 → Set.Iio (seq m)) := small_of_countable' _
    let e := F.orderIsoOfFin rfl
    let v : Fin F.card → O := fun i => (e i).1
    let idx (x : O) (hx : x ∈ F) : Fin F.card := e.symm ⟨x, hx⟩
    have hv_idx (x : O) (hx : x ∈ F) : v (idx x hx) = x :=
      congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    let s : DiagSchema :=
      ⟨F.card,
       fun i => decide (v i < α),
       fun t => decide (T (v t.1) (v t.2.1) (v t.2.2)),
       fun t => decide (Rω₁ (v t.1) (v t.2)),
       fun i => decide (Uω₁ (v i))⟩
    have h0m : (0 : O) < seq m :=
      lt_of_le_of_lt zero_le ((lt_add_one β).trans_le (hseq_mono.monotone (Nat.zero_le m)))
    let p : Fin F.card → Set.Iio (seq m) := fun i =>
      if h : v i < α then
        ⟨v i, hm (v i) (Finset.mem_filter.mpr ⟨(e i).2, h⟩)⟩
      else ⟨0, h0m⟩
    have hex_w : ∃ w : Fin s.1 → O, SchemaHolds s (fun i => (p i).1) w := by
      refine ⟨v, e.strictMono, fun i => hF (v i) (e i).2, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hlt : v i < α := of_decide_eq_true hi
        simp [p, hlt]
      · intro i j k h; exact of_decide_eq_true h
      · intro i j h; exact of_decide_eq_true h
      · intro i h; exact of_decide_eq_true h
    let w := Classical.choose hex_w
    have hw_spec : SchemaHolds s (fun i => (p i).1) w := Classical.choose_spec hex_w
    have hw_lt_α : ∀ i : Fin F.card, w i < α := by
      intro i
      have hdb : diagBound (seq m) ⟨s, p⟩ = (⨆ j : Fin F.card, w j) + 1 := by
        unfold diagBound
        rw [dif_pos hex_w]
      have hle : (⨆ j : Fin F.card, w j) + 1 ≤ seq (m + 1) := by
        calc (⨆ j : Fin F.card, w j) + 1
            = diagBound (seq m) ⟨s, p⟩ := hdb.symm
          _ ≤ ⨆ q : Σ s' : DiagSchema, Fin s'.1 → Set.Iio (seq m), diagBound (seq m) q :=
              Ordinal.le_iSup _ _
          _ ≤ max (⨆ p' : Set.Iio (seq m) × Set.Iio (seq m), negBound (seq m) p')
                  (⨆ q : Σ s' : DiagSchema, Fin s'.1 → Set.Iio (seq m), diagBound (seq m) q) :=
              le_max_right _ _
          _ ≤ reflStep (seq m) := le_max_right _ _
      exact ((Ordinal.le_iSup w i).trans_lt (lt_add_one _)).trans_le
        (hle.trans (Ordinal.le_iSup seq (m + 1)))
    let h : O → O := fun x => if hx : x ∈ F then w (idx x hx) else 0
    have hh (x : O) (hx : x ∈ F) : h x = w (idx x hx) := dif_pos hx
    refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [hh x hx, hh y hy]
      exact hw_spec.1 (e.symm.strictMono hxy)
    · intro x hx hxα
      rw [hh x hx]
      have hdec : s.2.1 (idx x hx) = true := by
        simp [s, hv_idx x hx, hxα]
      have hEq := hw_spec.2.2.1 (idx x hx) hdec
      simpa [p, hv_idx x hx, hxα] using hEq
    · intro x hx
      rw [hh x hx]
      exact hw_lt_α (idx x hx)
    · intro x hx y hy z hz hT
      rw [hh x hx, hh y hy, hh z hz]
      apply hw_spec.2.2.2.1
      simp [s, hv_idx x hx, hv_idx y hy, hv_idx z hz, hT]
    · intro x hx y hy hR
      rw [hh x hx, hh y hy]
      apply hw_spec.2.2.2.2.1
      simp [s, hv_idx x hx, hv_idx y hy, hR]
    · intro x hx hU
      rw [hh x hx]
      apply hw_spec.2.2.2.2.2
      simp [s, hv_idx x hx, hU]

/-- `IsReflPt` is closed under countable strictly increasing limits (hence a club in `ω₁`). -/
theorem isReflPt_iSup_of_strictMono {f : ℕ → O} (hmono : StrictMono f)
    (hrefl : ∀ n, IsReflPt (f n)) : IsReflPt (⨆ n, f n) := by
  classical
  let α := ⨆ n, f n
  have hα_lt : α < kappa1 := iSup_lt_kappa1 f (fun n => (hrefl n).1)
  have hα_lim : Order.IsSuccLimit α := by
    rw [Ordinal.isSuccLimit_iff]
    refine ⟨ne_of_gt ((hrefl 0).2.1.bot_lt.trans_le (Ordinal.le_iSup f 0)), ?_⟩
    rw [Order.isSuccPrelimit_iff_succ_lt]
    intro x hx
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx
    exact ((hrefl n).2.1.succ_lt hn).trans_le (Ordinal.le_iSup f n)
  refine ⟨hα_lt, hα_lim, ?_, ?_⟩
  · intro x hx y hy hxy hnot
    obtain ⟨n1, hn1⟩ := Ordinal.lt_iSup_iff.mp hx
    obtain ⟨n2, hn2⟩ := Ordinal.lt_iSup_iff.mp hy
    let n := max n1 n2
    have hxn : x < f n := hn1.trans_le (hmono.monotone (le_max_left _ _))
    have hyn : y < f n := hn2.trans_le (hmono.monotone (le_max_right _ _))
    obtain ⟨w, hw1, hw2, hw3⟩ := (hrefl n).2.2.1 x hxn y hyn hxy hnot
    exact ⟨w, hw1.trans_le (Ordinal.le_iSup f n), hw2, hw3⟩
  · intro F hF
    let Flo := F.filter (· < α)
    have hex_n : ∃ n : ℕ, ∀ x ∈ Flo, x < f n := by
      by_cases hne : Flo.Nonempty
      · let mx := Flo.max' hne
        have hmx : mx < α := (Finset.mem_filter.mp (Finset.max'_mem Flo hne)).2
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hmx
        exact ⟨n, fun x hx => (Finset.le_max' Flo x hx).trans_lt hn⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, fun x hx => by simp [hne] at hx⟩
    obtain ⟨n, hn⟩ := hex_n
    obtain ⟨h, hm, hfix, hbd, hT, hR, hU⟩ := (hrefl n).2.2.2 F hF
    refine ⟨h, hm, ?_, ?_, hT, hR, hU⟩
    · intro x hx hxα
      exact hfix x hx (hn x (Finset.mem_filter.mpr ⟨hx, hxα⟩))
    · intro x hx
      exact (hbd x hx).trans_le (Ordinal.le_iSup f n)

/-! ## 3. `T`-theorems on the `ω₁` reflection club -/

theorem T_kappa_of_T_alpha {α x y : O} (hα : IsReflPt α)
    (hx : x < α) (hy : y < α) (hT : T x y α) : T x y kappa1 := by
  have hxy : x < y := ((unfold_T x y α).mp hT).1
  by_contra hnot
  obtain ⟨w, hwα, hyw, hnotw⟩ := hα.2.2.1 x hx y hy hxy hnot
  exact hnotw (top_down hT hyw hwα)

theorem T_u_alpha_of_T_u_kappa {α u : O} (hα : IsReflPt α)
    (hu : u < α) (hT : T u kappa1 (kappa1 + 1)) : T u α (α + 1) := by
  classical
  obtain ⟨_, _, r⟩ := (unfold_T u kappa1 (kappa1 + 1)).mp hT
  refine (unfold_T u α (α + 1)).mpr ⟨hu, lt_add_one α, ?_⟩
  intro G hG
  let F := G.erase α
  have hF_lt_α : ∀ x ∈ F, x < α := by
    intro x hx
    have hne : x ≠ α := (Finset.mem_erase.mp hx).1
    have hle : x ≤ α := Order.lt_succ_iff.mp (by rw [Order.succ_eq_add_one]; exact hG x (Finset.mem_erase.mp hx).2)
    exact lt_of_le_of_ne hle hne
  let F' := insert kappa1 F
  have hF'_lt : ∀ x ∈ F', x < kappa1 + 1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact lt_add_one kappa1
    · exact ((hF_lt_α x hx).trans hα.1).trans (lt_add_one kappa1)
  obtain ⟨g, gm, gfix, gpin, _, gkeep⟩ := r F' hF'_lt
  have hF_sub : ∀ x ∈ F, x ∈ F' := fun x hx => Finset.mem_insert_of_mem hx
  have hκ_mem : kappa1 ∈ F' := Finset.mem_insert_self _ _
  have hg_lt_u : ∀ x ∈ F, g x < u := by
    intro x hx
    have hlt : x < kappa1 := (hF_lt_α x hx).trans hα.1
    simpa only [gpin hκ_mem] using gm x (hF_sub x hx) kappa1 hκ_mem hlt
  let h : O → O := fun x => if x = α then u else g x
  have hh_α : h α = u := if_pos rfl
  have hh_F (x : O) (hx : x ∈ F) : h x = g x := if_neg (Finset.mem_erase.mp hx).1
  have hG_cases : ∀ x ∈ G, x ∈ F ∨ x = α := fun x hx =>
    if e : x = α then Or.inr e else Or.inl (Finset.mem_erase.mpr ⟨e, hx⟩)
  refine ⟨h, ?_, ?_, fun _ => hh_α, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases hG_cases x hx with hxF | hxα
    · rcases hG_cases y hy with hyF | hyα
      · rw [hh_F x hxF, hh_F y hyF]
        exact gm x (hF_sub x hxF) y (hF_sub y hyF) hxy
      · subst hyα
        rw [hh_F x hxF, hh_α]
        exact hg_lt_u x hxF
    · subst hxα
      rcases hG_cases y hy with hyF | hyα
      · exact (lt_asymm hxy (hF_lt_α y hyF)).elim
      · subst hyα; exact (lt_irrefl _ hxy).elim
  · intro x hx hxu
    have hxne : x ≠ α := ne_of_lt (hxu.trans hu)
    have hxF : x ∈ F := Finset.mem_erase.mpr ⟨hxne, hx⟩
    rw [hh_F x hxF]
    exact gfix x (hF_sub x hxF) hxu
  · intro x hx
    rcases hG_cases x hx with hxF | hxα
    · rw [hh_F x hxF]; exact (hg_lt_u x hxF).trans hu
    · subst hxα; rw [hh_α]; exact hu
  · intro x hx y hy z hz old
    rcases hG_cases z hz with hzF | hzα
    · have hxz : x < z := ((unfold_T x y z).mp old.2).1.trans ((unfold_T x y z).mp old.2).2.1
      have hyz : y < z := ((unfold_T x y z).mp old.2).2.1
      have hxF : x ∈ F := Finset.mem_erase.mpr ⟨ne_of_lt (hxz.trans (hF_lt_α z hzF)), hx⟩
      have hyF : y ∈ F := Finset.mem_erase.mpr ⟨ne_of_lt (hyz.trans (hF_lt_α z hzF)), hy⟩
      rw [hh_F x hxF, hh_F y hyF, hh_F z hzF]
      have hz_lt : z < kappa1 + 1 := ((hF_lt_α z hzF).trans hα.1).trans (lt_add_one kappa1)
      exact ⟨((hg_lt_u z hzF).trans hu).trans (lt_add_one α),
        (gkeep x (hF_sub x hxF) y (hF_sub y hyF) z (hF_sub z hzF) ⟨hz_lt, old.2⟩).2⟩
    · subst z
      have hxy : x < y := ((unfold_T x y α).mp old.2).1
      have hyα : y < α := ((unfold_T x y α).mp old.2).2.1
      have hxF : x ∈ F := Finset.mem_erase.mpr ⟨ne_of_lt (hxy.trans hyα), hx⟩
      have hyF : y ∈ F := Finset.mem_erase.mpr ⟨ne_of_lt hyα, hy⟩
      have hTκ : T x y kappa1 := T_kappa_of_T_alpha hα (hxy.trans hyα) hyα old.2
      rw [hh_F x hxF, hh_F y hyF, hh_α]
      have hres := (gkeep x (hF_sub x hxF) y (hF_sub y hyF) kappa1 hκ_mem
        ⟨lt_add_one kappa1, hTκ⟩).2
      rw [gpin hκ_mem] at hres
      exact ⟨hu.trans (lt_add_one α), hres⟩

/-- Every `α` in the `ω₁` reflection club satisfies `T α ω₁ (ω₁ + 2)`. -/
theorem T_alpha_kappa_succ2 {α : O} (hα : IsReflPt α) : T α kappa1 (kappa1 + 2) := by
  classical
  have hκ12 : kappa1 + 2 = (kappa1 + 1) + 1 := by rw [add_assoc]; norm_num
  have hκ_lt_2 : kappa1 < kappa1 + 2 :=
    (lt_add_one kappa1).trans (by rw [hκ12]; exact lt_add_one (kappa1 + 1))
  refine (unfold_T α kappa1 (kappa1 + 2)).mpr ⟨hα.1, hκ_lt_2, ?_⟩
  intro G hG
  let F := (G.erase (kappa1 + 1)).erase kappa1
  have hF_lt : ∀ x ∈ F, x < kappa1 := by
    intro x hx
    have hne1 : x ≠ kappa1 := (Finset.mem_erase.mp hx).1
    have hx' := (Finset.mem_erase.mp hx).2
    have hne2 : x ≠ kappa1 + 1 := (Finset.mem_erase.mp hx').1
    have hxG := (Finset.mem_erase.mp hx').2
    have hle1 : x ≤ kappa1 + 1 :=
      Order.lt_succ_iff.mp (by rw [Order.succ_eq_add_one]; exact hκ12 ▸ hG x hxG)
    have hlt1 : x < kappa1 + 1 := lt_of_le_of_ne hle1 hne2
    exact lt_of_le_of_ne
      (Order.lt_succ_iff.mp (by rw [Order.succ_eq_add_one]; exact hlt1)) hne1
  obtain ⟨h₀, hm₀, hfix₀, hbd₀, hT₀, hR₀, hU₀⟩ := hα.2.2.2 F hF_lt
  let h : O → O := fun x =>
    if x = kappa1 then α else if x = kappa1 + 1 then α + 1 else h₀ x
  have hh_κ : h kappa1 = α := if_pos rfl
  have hh_κ1 : h (kappa1 + 1) = α + 1 := by
    have hne : kappa1 + 1 ≠ kappa1 := ne_of_gt (lt_add_one kappa1)
    change (if kappa1 + 1 = kappa1 then α else if kappa1 + 1 = kappa1 + 1 then α + 1 else h₀ (kappa1 + 1)) = α + 1
    rw [if_neg hne, if_pos rfl]
  have hh_F (x : O) (hx : x ∈ F) : h x = h₀ x := by
    have hlt : x < kappa1 := hF_lt x hx
    have hne1 : x ≠ kappa1 := ne_of_lt hlt
    have hne2 : x ≠ kappa1 + 1 := ne_of_lt (hlt.trans (lt_add_one kappa1))
    change (if x = kappa1 then α else if x = kappa1 + 1 then α + 1 else h₀ x) = h₀ x
    rw [if_neg hne1, if_neg hne2]
  have hG_cases : ∀ x ∈ G, x ∈ F ∨ x = kappa1 ∨ x = kappa1 + 1 := fun x hx =>
    if e1 : x = kappa1 then Or.inr (Or.inl e1)
    else if e2 : x = kappa1 + 1 then Or.inr (Or.inr e2)
    else Or.inl (Finset.mem_erase.mpr ⟨e1, Finset.mem_erase.mpr ⟨e2, hx⟩⟩)
  have hα1_lt_κ : α + 1 < kappa1 := by
    rw [← Order.succ_eq_add_one]
    exact kappa1_isSuccLimit.succ_lt hα.1
  refine ⟨h, ?_, ?_, fun _ => hh_κ, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases hG_cases x hx with hxF | hx1 | hx2
    · rcases hG_cases y hy with hyF | hy1 | hy2
      · rw [hh_F x hxF, hh_F y hyF]; exact hm₀ x hxF y hyF hxy
      · subst hy1; rw [hh_F x hxF, hh_κ]; exact hbd₀ x hxF
      · subst hy2; rw [hh_F x hxF, hh_κ1]; exact (hbd₀ x hxF).trans (lt_add_one α)
    · subst hx1
      rcases hG_cases y hy with hyF | hy1 | hy2
      · exact (lt_asymm hxy (hF_lt y hyF)).elim
      · subst hy1; exact (lt_irrefl _ hxy).elim
      · subst hy2; rw [hh_κ, hh_κ1]; exact lt_add_one α
    · subst hx2
      rcases hG_cases y hy with hyF | hy1 | hy2
      · exact (lt_asymm hxy ((hF_lt y hyF).trans (lt_add_one kappa1))).elim
      · subst hy1; exact (lt_asymm hxy (lt_add_one kappa1)).elim
      · subst hy2; exact (lt_irrefl _ hxy).elim
  · intro x hx hxα
    have hlt : x < kappa1 := hxα.trans hα.1
    have hxF : x ∈ F := Finset.mem_erase.mpr
      ⟨ne_of_lt hlt, Finset.mem_erase.mpr ⟨ne_of_lt (hlt.trans (lt_add_one kappa1)), hx⟩⟩
    rw [hh_F x hxF]
    exact hfix₀ x hxF hxα
  · intro x hx
    rcases hG_cases x hx with hxF | hx1 | hx2
    · rw [hh_F x hxF]; exact (hbd₀ x hxF).trans hα.1
    · subst hx1; rw [hh_κ]; exact hα.1
    · subst hx2; rw [hh_κ1]; exact hα1_lt_κ
  · intro x hx y hy z hz old
    have hxy : x < y := ((unfold_T x y z).mp old.2).1
    have hyz : y < z := ((unfold_T x y z).mp old.2).2.1
    rcases hG_cases z hz with hzF | hz1 | hz2
    · have hzlt : z < kappa1 := hF_lt z hzF
      have hxF : x ∈ F := Finset.mem_erase.mpr
        ⟨ne_of_lt ((hxy.trans hyz).trans hzlt),
         Finset.mem_erase.mpr ⟨ne_of_lt (((hxy.trans hyz).trans hzlt).trans (lt_add_one kappa1)), hx⟩⟩
      have hyF : y ∈ F := Finset.mem_erase.mpr
        ⟨ne_of_lt (hyz.trans hzlt),
         Finset.mem_erase.mpr ⟨ne_of_lt ((hyz.trans hzlt).trans (lt_add_one kappa1)), hy⟩⟩
      rw [hh_F x hxF, hh_F y hyF, hh_F z hzF]
      exact ⟨((hbd₀ z hzF).trans hα.1).trans hκ_lt_2, hT₀ x hxF y hyF z hzF old.2⟩
    · subst hz1
      have hxF : x ∈ F := Finset.mem_erase.mpr
        ⟨ne_of_lt (hxy.trans hyz),
         Finset.mem_erase.mpr ⟨ne_of_lt ((hxy.trans hyz).trans (lt_add_one kappa1)), hx⟩⟩
      have hyF : y ∈ F := Finset.mem_erase.mpr
        ⟨ne_of_lt hyz,
         Finset.mem_erase.mpr ⟨ne_of_lt (hyz.trans (lt_add_one kappa1)), hy⟩⟩
      rw [hh_F x hxF, hh_F y hyF, hh_κ]
      have hR : Rω₁ (h₀ x) (h₀ y) := hR₀ x hxF y hyF old.2
      exact ⟨hα.1.trans hκ_lt_2, top_down hR (hbd₀ y hyF) hα.1⟩
    · subst hz2
      rcases hG_cases y hy with hyF | hy1 | hy2
      · have hylt : y < kappa1 := hF_lt y hyF
        have hxF : x ∈ F := Finset.mem_erase.mpr
          ⟨ne_of_lt (hxy.trans hylt),
           Finset.mem_erase.mpr ⟨ne_of_lt ((hxy.trans hylt).trans (lt_add_one kappa1)), hx⟩⟩
        rw [hh_F x hxF, hh_F y hyF, hh_κ1]
        have hR : Rω₁ (h₀ x) (h₀ y) := hR₀ x hxF y hyF (top_down old.2 hylt (lt_add_one kappa1))
        exact ⟨hα1_lt_κ.trans hκ_lt_2,
          top_down hR ((hbd₀ y hyF).trans (lt_add_one α)) hα1_lt_κ⟩
      · subst hy1
        have hxF : x ∈ F := Finset.mem_erase.mpr
          ⟨ne_of_lt hxy,
           Finset.mem_erase.mpr ⟨ne_of_lt (hxy.trans (lt_add_one kappa1)), hx⟩⟩
        rw [hh_F x hxF, hh_κ, hh_κ1]
        have hU : Uω₁ (h₀ x) := hU₀ x hxF old.2
        exact ⟨hα1_lt_κ.trans hκ_lt_2, T_u_alpha_of_T_u_kappa hα (hbd₀ x hxF) hU⟩
      · subst hy2; exact (lt_irrefl _ hyz).elim

theorem T_alpha_kappa_succ1 {α : O} (hα : IsReflPt α) : T α kappa1 (kappa1 + 1) :=
  top_down (T_alpha_kappa_succ2 hα) (lt_add_one kappa1)
    (by rw [show kappa1 + 2 = (kappa1 + 1) + 1 by rw [add_assoc]; norm_num]; exact lt_add_one _)

theorem T_alpha_beta_succ1 {α β : O} (hα : IsReflPt α) (hβ : IsReflPt β) (hαβ : α < β) :
    T α β (β + 1) :=
  T_u_alpha_of_T_u_kappa hβ hαβ (T_alpha_kappa_succ1 hα)

/-- Unconditionally in ZFC, there exist arbitrarily long finite increasing chains
`v 0 < v 1 < ... < v (n-1)` in `Ordinal.{0}` with `T (v i) (v j) (v j + 1)` for all `i < j`. -/
theorem exists_arbitrary_long_succ1_chain (n : ℕ) :
    ∃ v : Fin n → O, StrictMono v ∧ ∀ i j : Fin n, i < j → T (v i) (v j) (v j + 1) := by
  let f : ℕ → { α : O // IsReflPt α } := Nat.rec
    ⟨Classical.choose (exists_isReflPt_above 0 kappa1_isSuccLimit.bot_lt),
     (Classical.choose_spec (exists_isReflPt_above 0 kappa1_isSuccLimit.bot_lt)).2⟩
    (fun _ prev =>
      ⟨Classical.choose (exists_isReflPt_above prev.1 prev.2.1),
       (Classical.choose_spec (exists_isReflPt_above prev.1 prev.2.1)).2⟩)
  have hf_mono : StrictMono (fun k => (f k).1) :=
    strictMono_nat_of_lt_succ (fun k =>
      (Classical.choose_spec (exists_isReflPt_above (f k).1 (f k).2.1)).1)
  refine ⟨fun i => (f i.val).1, fun i j hij => hf_mono hij, fun i j hij => ?_⟩
  exact T_alpha_beta_succ1 (f i.val).2 (f j.val).2 (hf_mono hij)

/-! ## 4. Unconditional ZFC realization of `(T, T, F, F)` in `Ordinal.{0}` -/

/-- Table `#3` of the 9 `fourLaws`-closed `Fin 4` tables: `(T, T, F, F)` = `{(0, 1, 2), (0, 1, 3)}`. -/
def tableTTFF (i j k : Fin 4) : Prop :=
  (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3)

private lemma realizes_TTFF_of_pair {a b c d : O}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h012 : T a b c) (h013 : T a b d)
    (hnot023 : ¬ T a c d) (hnot123 : ¬ T b c d) :
    ∃ v : Fin 4 → O, StrictMono v ∧ ∀ i j k, tableTTFF i j k ↔ T (v i) (v j) (v k) := by
  let v : Fin 4 → O := ![a, b, c, d]
  have hmono : StrictMono v := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [v]
    · exact hab.trans hbc
    · exact (hab.trans hbc).trans hcd
    · exact hbc.trans hcd
  refine ⟨v, hmono, fun i j k => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [tableTTFF, v]
  all_goals
    try exact iff_of_true (by simp) h012
    try exact iff_of_true (by simp) h013
    try exact iff_of_false (by simp) hnot023
    try exact iff_of_false (by simp) hnot123
    try exact iff_of_false (by simp) (fun h =>
      let ⟨h1, h2, _⟩ := (unfold_T _ _ _).mp h
      by
        first
        | exact lt_irrefl _ h1
        | exact lt_irrefl _ h2
        | exact lt_asymm hab h1
        | exact lt_asymm hab h2
        | exact lt_asymm hbc h1
        | exact lt_asymm hbc h2
        | exact lt_asymm hcd h1
        | exact lt_asymm hcd h2
        | exact lt_asymm (hab.trans hbc) h1
        | exact lt_asymm (hab.trans hbc) h2
        | exact lt_asymm (hbc.trans hcd) h1
        | exact lt_asymm (hbc.trans hcd) h2
        | exact lt_asymm ((hab.trans hbc).trans hcd) h1
        | exact lt_asymm ((hab.trans hbc).trans hcd) h2)

/-- Case A: if any limit ordinal is a roof of a `T`-triple, its least witness yields an exact
realization of `(T, T, F, F)`. -/
theorem realizes_TTFF_of_exists_limit_roof
    (hex : ∃ γ : O, Order.IsSuccLimit γ ∧ ∃ x y, T x y γ) :
    ∃ v : Fin 4 → O, StrictMono v ∧ ∀ i j k, tableTTFF i j k ↔ T (v i) (v j) (v k) := by
  let P : O → Prop := fun γ => Order.IsSuccLimit γ ∧ ∃ x y, T x y γ
  let γ := wellFounded_lt.min { γ : O | P γ } hex
  have hγ : P γ := wellFounded_lt.min_mem { γ : O | P γ } hex
  have hmin : ∀ δ < γ, ¬ P δ := fun δ hδ hP =>
    wellFounded_lt.not_lt_min { γ : O | P γ } hP hδ
  obtain ⟨hγ_lim, x, y, hT⟩ := hγ
  obtain ⟨hxy, hyγ, _⟩ := (unfold_T x y γ).mp hT
  have hy1 : y + 1 < γ := by
    rw [← Order.succ_eq_add_one]; exact hγ_lim.succ_lt hyγ
  have hy2 : y + 2 < γ := by
    have : y + 2 = Order.succ (y + 1) := by rw [Order.succ_eq_add_one, add_assoc]; norm_num
    rw [this]; exact hγ_lim.succ_lt hy1
  have hlt1 : y < y + 1 := lt_add_one y
  have hlt2 : y + 1 < y + 2 := by
    rw [show y + 2 = (y + 1) + 1 by rw [add_assoc]; norm_num]; exact lt_add_one _
  have h012 : T x y (y + 1) := top_down hT hlt1 hy1
  have h013 : T x y (y + 2) := top_down hT (hlt1.trans hlt2) hy2
  have hnot023 : ¬ T x (y + 1) (y + 2) := by
    intro h023
    have hx_lim : Order.IsSuccLimit x := isSuccLimit_of_T hT
    obtain ⟨u, w, _, _, _, huw⟩ := cofinal_roof_of_chain h012 h023 0 hx_lim.bot_lt
    exact hmin x (hxy.trans hyγ) ⟨hx_lim, u, w, huw⟩
  have hnot123 : ¬ T y (y + 1) (y + 2) := fun h123 =>
    hnot023 (fuse_at_roof h012 h123)
  exact realizes_TTFF_of_pair hxy hlt1 hlt2 h012 h013 hnot023 hnot123

/-- Case B: if no limit ordinal is a roof of any `T`-triple, then any `α` in the `ω₁` reflection
club yields `![α, ω₁, ω₁ + 1, ω₁ + 2]` realizing `(T, T, F, F)`. -/
theorem realizes_TTFF_of_no_limit_roof
    (hno : ∀ γ : O, Order.IsSuccLimit γ → ∀ x y, ¬ T x y γ) :
    ∃ v : Fin 4 → O, StrictMono v ∧ ∀ i j k, tableTTFF i j k ↔ T (v i) (v j) (v k) := by
  obtain ⟨α, _, hα⟩ := exists_isReflPt_above 0 kappa1_isSuccLimit.bot_lt
  have hlt1 : kappa1 < kappa1 + 1 := lt_add_one kappa1
  have hlt2 : kappa1 + 1 < kappa1 + 2 := by
    rw [show kappa1 + 2 = (kappa1 + 1) + 1 by rw [add_assoc]; norm_num]; exact lt_add_one _
  have h012 : T α kappa1 (kappa1 + 1) := T_alpha_kappa_succ1 hα
  have h013 : T α kappa1 (kappa1 + 2) := T_alpha_kappa_succ2 hα
  have hnot023 : ¬ T α (kappa1 + 1) (kappa1 + 2) := by
    intro h023
    obtain ⟨u, w, _, _, _, huw⟩ := cofinal_roof_of_chain h012 h023 0 hα.2.1.bot_lt
    exact hno α hα.2.1 u w huw
  have hnot123 : ¬ T kappa1 (kappa1 + 1) (kappa1 + 2) := fun h123 =>
    hnot023 (fuse_at_roof h012 h123)
  exact realizes_TTFF_of_pair hα.1 hlt1 hlt2 h012 h013 hnot023 hnot123

/-- **Unconditional ZFC realization of `(T, T, F, F)` (`{(0, 1, 2), (0, 1, 3)}`) in `Ordinal.{0}`.** -/
theorem realizes_TTFF_exists :
    ∃ v : Fin 4 → O, StrictMono v ∧ ∀ i j k, tableTTFF i j k ↔ T (v i) (v j) (v k) := by
  by_cases hex : ∃ γ : O, Order.IsSuccLimit γ ∧ ∃ x y, T x y γ
  · exact realizes_TTFF_of_exists_limit_roof hex
  · push Not at hex
    exact realizes_TTFF_of_no_limit_roof hex

/-! ## 5. Pairwise intersection closure of the 6 realized `Fin 4` tables -/

/-- The 6 `Fin 4` tables now proved realizable in `Ordinal.{0}` (coded by their 4 bits
`(012, 013, 023, 123)`). -/
def realizedSix : Finset (Bool × Bool × Bool × Bool) :=
  {(false, false, false, false),
   (true,  false, false, false),
   (true,  true,  false, false),
   (false, false, true,  false),
   (false, false, false, true),
   (false, false, true,  true)}

/-- Pairwise intersection on the 4-bit encoding of `Fin 4` tables. -/
def bitInter (a b : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  (a.1 && b.1, a.2.1 && b.2.1, a.2.2.1 && b.2.2.1, a.2.2.2 && b.2.2.2)

theorem six_realized_fin4_inter_closed :
    ∀ a ∈ realizedSix, ∀ b ∈ realizedSix, bitInter a b ∈ realizedSix := by
  decide

end LogicUnity.CrossRepo.TriplesTwoRoofsZfc

#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.limit_like_of_T
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.isSuccLimit_of_T
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.cofinal_mid_of_two_roofs
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.cofinal_roof_of_chain
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.two_roofs_below_of_chain
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.exists_isReflPt_above
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.isReflPt_iSup_of_strictMono
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.T_kappa_of_T_alpha
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.T_u_alpha_of_T_u_kappa
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.T_alpha_kappa_succ2
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.T_alpha_kappa_succ1
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.T_alpha_beta_succ1
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.exists_arbitrary_long_succ1_chain
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.realizes_TTFF_of_exists_limit_roof
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.realizes_TTFF_of_no_limit_roof
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.realizes_TTFF_exists
#print axioms LogicUnity.CrossRepo.TriplesTwoRoofsZfc.six_realized_fin4_inter_closed
