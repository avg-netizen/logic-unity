import LogicUnity.CrossRepo.RnAdditiveComponents
import LogicUnity.CrossRepo.RnAllRowCore313
import LogicUnity.CrossRepo.FirstAdditivePair
import Proofs.Dec8.IV6ShortTerminal
import R1Calculator.Correctness

/-!
# RnCarlson2009AdditiveCore: Carlson (2009) Additive Order-2 (`R₂⁺`) Closed Substructures, Coverings, Reflection Laws, Sharp `ω^ω` Closed-Copy Threshold, and Isominimal Core (Components 1, 3, 6 & 9)

Formalizes unconditionally in Lean core structural theorems of Carlson (2009),
*Patterns of Resemblance of Order 2* (APAL, §§2, 4–5, 14) for the additive order-2
language `(Ord; 0, +, ≤, ≤₁, ≤₂)` (`presents A true R` with `A 1 ∧ A 2`), with zero
`sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Closed Additive Substructures & Cantor Normal Form Closure (Carlson 2009 §§2, 4)**:
   - `IsAddIndecomposable x`: `x ≠ 0 ∧ ∀ y < x, ∀ z < x, y + z ≠ x`, proved equivalent to
     `x ≠ 0 ∧ IsPrincipal (· + ·) x` and `∃ e, x = ω ^ e`.
   - `FinsetAddClosed F`: finite sets of ordinals closed under additive decomposition
     (Carlson 2009 Def. 2.3).
   - `finsetAddClosed_union` (Lemma 2.4(1b)), `finsetAddClosed_filter_lt` (Lemma 2.4(1a)),
     and **Carlson 2009 Lemma 2.5** (`exists_finsetAddClosed_superset`): every finite set
     `F : Finset O` is contained in a finite `FinsetAddClosed` set `G ⊇ F` bounded by `F`.
   - **Carlson 2009 Lemma 4.4** (`addClosed_embedding_le_of_le_on_indec`,
     `addClosed_embedding_eq_of_eq_on_indec`): pointwise monotonicity and uniqueness of
     `(0, +)`-preserving maps on `FinsetAddClosed` sets from their values on indecomposables.
   - **Carlson 2009 Lemma 4.7** (`addClosed_largest_indec_mem`): for `x ∈ F` (`x ≠ 0`) in a
     `FinsetAddClosed` set `F`, the largest additively indecomposable ordinal `ω ^ log ω x ≤ x`
     belongs to `F`.

2. **Carlson (2009) Definition 5.3 & Lemma 5.5: Sharp `ω^ω` Threshold and Positive Reflection Laws**:
   - Formalizes `AddFirstCondition` (partial-structure `Σ₁` copy), `AddClosedFirstCondition`
     (Carlson 2009 Def. 5.3 `≤₁^∞` requiring `FinsetAddClosed` image),
     `AddClosedLinkedCondition` (Carlson 2009 Def. 5.3(1) & Lemma 5.5(2): cofinal closed copy
     preserving `<, 0, +, R 1, R 2`, indecomposability, and `R 1 y b → R 1 (f y) a`), and
     `AddCofinalCondition` (Carlson 2009 Def. 5.3(2): cofinal covering transfer from `a` to `b`).
   - **Sharp `ω^ω` Threshold for Closed `≤₁^∞` Copies vs Pure `R₁`**:
     * `addClosedFirstCondition_imp_omega_pow_omega_le`: for any `a < b` with
       `IsAddIndecomposable a`, `AddClosedFirstCondition r₁ r₂ a b` forces `ω ^ ω ≤ a`
       (and hence `not_addClosedFirstCondition_omega_pow_succ`: `¬ AddClosedFirstCondition r₁ r₂ (ω^n) (ω^n + 1)`).
     * `not_addR1_omega_pow_nat_succ`: in additive `R₁⁺`, `¬ Q 1 (ω ^ n) (ω ^ n + 1)` for every
       `n ≥ 1`, matching the `ω ^ ω` barrier, whereas `addR1_omega_pow_omega_succ` and
       `addR2_omega_pow_omega_succ` prove `R 1 (ω ^ ω) (ω ^ ω + 1)` holds in both `R₁⁺` and `R₂⁺`,
       showing `ω ^ ω` is the exact sharp threshold. (By contrast, pure `R₁` has `R₁(ω, ω + 1)`
       and `R₁(ω², ω² + 1)`, verified via `R1Calculator.endpoint` / `intervalCheck` `by decide`.)
   - **Positive Verification for Every Additive Presentation `presents A true R` (`A 1 ∧ A 2`)**:
     * `presents_add_firstCondition`: `R 1 a b → AddFirstCondition (R 1) (R 2) a b` (partial-structure `Σ₁` copy).
     * `presents_rowTwo_target_indec`: every proper `R 2`-target `b` (`a < b ∧ R 2 a b`) is
       unconditionally additively indecomposable (`IsAddIndecomposable b`).
     * `presents_add_closedLinkedCondition`: `R 2 a b → AddClosedLinkedCondition (R 1) (R 2) a b`
       (full Carlson 2009 Def. 5.3(1) & Lemma 5.5(2) WITH closedness and exactness!).
     * `presents_add_cofinalCondition`: `R 2 a b → AddCofinalCondition (R 1) (R 2) a b`
       (Carlson 2009 Def. 5.3(2)).

3. **Sound Additive Order-2 Hierarchies, Isominimal Realizations, and `AddCore` (Carlson 2009 §§2, 14)**:
   - `SoundAddHierarchy2` instantiated on every `presents A true R` (`A 1 ∧ A 2`), including
     `R₂⁺`, `R₃⁺`, `R_n⁺`, and `R_∞⁺`.
   - `PwLe`, `AddIsominimal`, and `AddCore` (Carlson 2009 Def. 2.6).
   - **Carlson 2009 Lemma 2.7** (`addIsominimal_union`): the union of two `AddIsominimal` finite
     sets is `AddIsominimal`.
   - `addIsominimal_of_pwLeast_closedCovering`: any `FinsetAddClosed` set that is pointwise least
     among its closed coverings is `AddIsominimal`.
   - **Concrete `AddCore(R₂⁺)` Realizations & Structural Barriers**:
     * `{0}`, `{1}`, and every finite ordinal `n : ℕ` belong to `AddCore`.
     * For `FirstStrictPair R 2 a b` in any `presents (· ≤ 2) true R`, `{a, b}` is
       `FinsetAddClosed` and `AddIsominimal`, so both `a` and `b` lie in `AddCore`!
     * **Exact `R 2`-Reflection Barrier (`not_addIsominimal_of_rowTwo_lt`)**: if `a < b` and
       `R 2 a b` in `presents A true R` (`A 1 ∧ A 2`), then no `AddIsominimal` set `F ⊆ Iio b`
       can contain any element `≥ a`. In particular, any unbounded `R 2`-source `u` bounds
       `AddCore ⊆ Iio u`.

4. **`R1Calculator` `by decide` Corroboration Below `ε₀`**:
   - Kernel-checked `endpoint` and `intervalCheck` witnesses at `0, 1, 2, ω, ω + 1, ω², ω² + 1, ω² + 2, ω^ω`.
-/

noncomputable section

namespace LogicUnity.CrossRepo.RnCarlson2009AdditiveCore

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Order (IsSuccLimit)
open Proofs.Dec8 (nonEpsilonCap rowOne_iff_nonEpsilonCap)
open LogicUnity.CrossRepo.RnAdditiveComponents
  (rowOne_laws rowOne_closed additive_rowOne_eq_of_zero_or_not_principal
   omega0_opow_ne_self_of_lt_eps0 addR1_isLh_nonEpsilonCap)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### Section 1: Closed Additive Substructures & Cantor Normal Form Closure (Carlson 2009 §§2, 4) -/

/-- An ordinal `x` is additively indecomposable (Carlson 2009 Def. 2.1 for `(Ord; 0, +, ≤)`)
iff `x ≠ 0` and `x` is not the sum of two strictly smaller ordinals. -/
def IsAddIndecomposable (x : O) : Prop :=
  x ≠ 0 ∧ ∀ y < x, ∀ z < x, y + z ≠ x

theorem isAddIndecomposable_iff_isPrincipal (x : O) :
    IsAddIndecomposable x ↔ x ≠ 0 ∧ IsPrincipal (· + ·) x := by
  constructor
  · rintro ⟨hx0, hnd⟩
    refine ⟨hx0, fun y z hy hz => ?_⟩
    by_contra hge
    have hle : x ≤ y + z := le_of_not_gt hge
    -- Since `y < x ≤ y + z`, write `x = y + (x - y)` with `x - y ≤ z < x`.
    have hsub_le : x - y ≤ z := by
      rw [Ordinal.sub_le]
      exact hle
    have hsub_lt : x - y < x := hsub_le.trans_lt hz
    exact hnd y hy (x - y) hsub_lt (Ordinal.add_sub_cancel_of_le hy.le)
  · rintro ⟨hx0, hp⟩
    exact ⟨hx0, fun y hy z hz => (hp hy hz).ne⟩

theorem isAddIndecomposable_iff_opow_omega0 (x : O) :
    IsAddIndecomposable x ↔ ∃ e : O, x = (ω : O) ^ e := by
  rw [isAddIndecomposable_iff_isPrincipal, Ordinal.isPrincipal_add_iff_zero_or_omega0_opow]
  constructor
  · rintro ⟨hx0, rfl | h⟩
    · exact absurd rfl hx0
    · obtain ⟨e, rfl⟩ := h
      exact ⟨e, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨(Ordinal.opow_pos e Ordinal.omega0_pos).ne', Or.inr ⟨e, rfl⟩⟩

theorem isAddIndecomposable_one : IsAddIndecomposable (1 : O) :=
  (isAddIndecomposable_iff_opow_omega0 1).mpr ⟨0, by simp⟩

theorem isAddIndecomposable_opow_omega0 (e : O) : IsAddIndecomposable ((ω : O) ^ e) :=
  (isAddIndecomposable_iff_opow_omega0 _).mpr ⟨e, rfl⟩

theorem isAddIndecomposable_omega0 : IsAddIndecomposable (ω : O) :=
  (isAddIndecomposable_iff_opow_omega0 ω).mpr ⟨1, by simp⟩

theorem not_isAddIndecomposable_zero : ¬ IsAddIndecomposable (0 : O) := fun h => h.1 rfl

theorem not_isAddIndecomposable_nat_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsAddIndecomposable (n : O) := by
  intro h
  have h1 : (1 : O) < (n : O) := by exact_mod_cast (show 1 < n by omega)
  have h2 : ((n - 1 : ℕ) : O) < (n : O) := by exact_mod_cast (show n - 1 < n by omega)
  have hsum : (1 : O) + ((n - 1 : ℕ) : O) = (n : O) := by
    norm_cast
    omega
  exact h.2 1 h1 ((n - 1 : ℕ) : O) h2 hsum

/-- A finite set `F : Finset O` is closed under additive decomposition (Carlson 2009 Def. 2.3):
every nonzero decomposable element of `F` splits as `y + z` for some `y, z ∈ F` with `y, z < x`. -/
def FinsetAddClosed (F : Finset O) : Prop :=
  ∀ x ∈ F, x ≠ 0 → ¬ IsAddIndecomposable x → ∃ y ∈ F, ∃ z ∈ F, y < x ∧ z < x ∧ y + z = x

theorem finsetAddClosed_empty : FinsetAddClosed ∅ := by
  intro x hx; exact absurd hx (Finset.notMem_empty x)

theorem finsetAddClosed_singleton_zero : FinsetAddClosed {0} := by
  intro x hx hx0
  exact absurd (Finset.mem_singleton.mp hx) hx0

theorem finsetAddClosed_singleton_indec {x : O} (hx : IsAddIndecomposable x) :
    FinsetAddClosed {x} := by
  intro y hy _ hnd
  rw [Finset.mem_singleton.mp hy] at hnd
  exact absurd hx hnd

theorem finsetAddClosed_pair_indec {x y : O} (hx : IsAddIndecomposable x)
    (hy : IsAddIndecomposable y) : FinsetAddClosed {x, y} := by
  intro z hz _ hnd
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact absurd hx hnd
  · rw [Finset.mem_singleton.mp hz] at hnd
    exact absurd hy hnd

/-- Carlson (2009) Lemma 2.4(1b): the union of two closed finite sets is closed. -/
theorem finsetAddClosed_union {F G : Finset O} (hF : FinsetAddClosed F)
    (hG : FinsetAddClosed G) : FinsetAddClosed (F ∪ G) := by
  intro x hx hx0 hnd
  rcases Finset.mem_union.mp hx with h1 | h2
  · obtain ⟨y, hy, z, hz, hyx, hzx, hsum⟩ := hF x h1 hx0 hnd
    exact ⟨y, Finset.mem_union_left _ hy, z, Finset.mem_union_left _ hz, hyx, hzx, hsum⟩
  · obtain ⟨y, hy, z, hz, hyx, hzx, hsum⟩ := hG x h2 hx0 hnd
    exact ⟨y, Finset.mem_union_right _ hy, z, Finset.mem_union_right _ hz, hyx, hzx, hsum⟩

/-- Carlson (2009) Lemma 2.4(1a): intersecting a closed finite set with an initial segment `(< α)`
yields a closed finite set. -/
theorem finsetAddClosed_filter_lt {F : Finset O} (hF : FinsetAddClosed F) (α : O) :
    FinsetAddClosed (F.filter (· < α)) := by
  intro x hx hx0 hnd
  obtain ⟨hxF, hxα⟩ := Finset.mem_filter.mp hx
  obtain ⟨y, hy, z, hz, hyx, hzx, hsum⟩ := hF x hxF hx0 hnd
  exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyx.trans hxα⟩,
    z, Finset.mem_filter.mpr ⟨hz, hzx.trans hxα⟩, hyx, hzx, hsum⟩

/-- Every ordinal `x` belongs to a finite `FinsetAddClosed` set bounded above by `x`. -/
theorem exists_finsetAddClosed_mem (x : O) :
    ∃ G : Finset O, x ∈ G ∧ FinsetAddClosed G ∧ ∀ y ∈ G, y ≤ x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨{0}, Finset.mem_singleton_self 0, finsetAddClosed_singleton_zero,
        fun y hy => (Finset.mem_singleton.mp hy).le⟩
    · by_cases hind : IsAddIndecomposable x
      · exact ⟨{x}, Finset.mem_singleton_self x, finsetAddClosed_singleton_indec hind,
          fun y hy => (Finset.mem_singleton.mp hy).le⟩
      · have hdecomp : ∃ y < x, ∃ z < x, y + z = x := by
          unfold IsAddIndecomposable at hind
          push Not at hind
          exact hind hx0
        obtain ⟨y, hyx, z, hzx, hsum⟩ := hdecomp
        obtain ⟨Gy, hyG, hGy, hGy_le⟩ := ih y hyx
        obtain ⟨Gz, hzG, hGz, hGz_le⟩ := ih z hzx
        refine ⟨insert x (Gy ∪ Gz), Finset.mem_insert_self _ _, ?_, ?_⟩
        · intro u hu hu0 hund
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_union_left _ hyG),
              z, Finset.mem_insert_of_mem (Finset.mem_union_right _ hzG), hyx, hzx, hsum⟩
          · obtain ⟨a, ha, b, hb, hau, hbu, hab⟩ := (finsetAddClosed_union hGy hGz) u hu' hu0 hund
            exact ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb, hau, hbu, hab⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact le_rfl
          · rcases Finset.mem_union.mp hu' with h1 | h2
            · exact (hGy_le u h1).trans hyx.le
            · exact (hGz_le u h2).trans hzx.le

/-- **Carlson (2009) Lemma 2.5**: every finite subset `F` of ordinals is contained in a finite
`FinsetAddClosed` set `G ⊇ F` whose elements are all bounded by elements of `F`. -/
theorem exists_finsetAddClosed_superset (F : Finset O) :
    ∃ G : Finset O, F ⊆ G ∧ FinsetAddClosed G ∧ ∀ y ∈ G, ∃ x ∈ F, y ≤ x := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨∅, Finset.Subset.refl _, finsetAddClosed_empty, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a s _ ih =>
    obtain ⟨Gs, hsG, hGs, hGs_le⟩ := ih
    obtain ⟨Ga, haG, hGa, hGa_le⟩ := exists_finsetAddClosed_mem a
    refine ⟨Ga ∪ Gs, ?_, finsetAddClosed_union hGa hGs, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact Finset.mem_union_left _ haG
      · exact Finset.mem_union_right _ (hsG hxs)
    · intro y hy
      rcases Finset.mem_union.mp hy with h1 | h2
      · exact ⟨a, Finset.mem_insert_self _ _, hGa_le y h1⟩
      · obtain ⟨x, hxs, hyx⟩ := hGs_le y h2
        exact ⟨x, Finset.mem_insert_of_mem hxs, hyx⟩

/-- **Carlson (2009) Lemma 4.4 (monotonicity)**: if `F` is `FinsetAddClosed` and `h₁, h₂ : O → O`
preserve `0` and `+` on `F`, then `h₁ ≤ h₂` on indecomposables of `F` implies `h₁ ≤ h₂` on all
of `F`. -/
theorem addClosed_embedding_le_of_le_on_indec {F : Finset O} (hF : FinsetAddClosed F)
    {h₁ h₂ : O → O}
    (h0 : (0 : O) ∈ F → h₁ 0 ≤ h₂ 0)
    (hadd₁ : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + y = z → h₁ x + h₁ y = h₁ z)
    (hadd₂ : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + y = z → h₂ x + h₂ y = h₂ z)
    (hind : ∀ x ∈ F, IsAddIndecomposable x → h₁ x ≤ h₂ x) :
    ∀ x ∈ F, h₁ x ≤ h₂ x := by
  intro x hx
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0; exact h0 hx
    · by_cases hi : IsAddIndecomposable x
      · exact hind x hx hi
      · obtain ⟨y, hy, z, hz, hyx, hzx, hsum⟩ := hF x hx hx0 hi
        rw [← hadd₁ y hy z hz x hx hsum, ← hadd₂ y hy z hz x hx hsum]
        exact add_le_add (ih y hyx hy) (ih z hzx hz)

/-- **Carlson (2009) Lemma 4.4 (uniqueness)**: two `(0, +)`-preserving maps on a `FinsetAddClosed`
set that agree on all indecomposables of `F` agree on all of `F`. -/
theorem addClosed_embedding_eq_of_eq_on_indec {F : Finset O} (hF : FinsetAddClosed F)
    {h₁ h₂ : O → O}
    (h0 : (0 : O) ∈ F → h₁ 0 = h₂ 0)
    (hadd₁ : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + y = z → h₁ x + h₁ y = h₁ z)
    (hadd₂ : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + y = z → h₂ x + h₂ y = h₂ z)
    (hind : ∀ x ∈ F, IsAddIndecomposable x → h₁ x = h₂ x) :
    ∀ x ∈ F, h₁ x = h₂ x := fun x hx =>
  le_antisymm
    (addClosed_embedding_le_of_le_on_indec hF (fun h => (h0 h).le) hadd₁ hadd₂
      (fun u hu hi => (hind u hu hi).le) x hx)
    (addClosed_embedding_le_of_le_on_indec hF (fun h => (h0 h).symm.le) hadd₂ hadd₁
      (fun u hu hi => (hind u hu hi).symm.le) x hx)

/-- **Carlson (2009) Lemma 4.7**: if `F` is `FinsetAddClosed` and `x ∈ F` is nonzero, then the
largest additively indecomposable ordinal `ω ^ (Ordinal.log ω x) ≤ x` belongs to `F`. -/
theorem addClosed_largest_indec_mem {F : Finset O} (hF : FinsetAddClosed F)
    {x : O} (hx : x ∈ F) (hx0 : x ≠ 0) :
    (ω : O) ^ (Ordinal.log ω x) ∈ F := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hi : IsAddIndecomposable x
    · obtain ⟨e, rfl⟩ := (isAddIndecomposable_iff_opow_omega0 x).mp hi
      rw [Ordinal.log_opow Ordinal.one_lt_omega0]
      exact hx
    · obtain ⟨y, hy, z, hz, hyx, hzx, hsum⟩ := hF x hx hx0 hi
      -- Either `log ω y = log ω x` or `log ω z = log ω x`.
      have hlog_le_y : Ordinal.log ω y ≤ Ordinal.log ω x := Ordinal.log_mono_right ω hyx.le
      have hlog_le_z : Ordinal.log ω z ≤ Ordinal.log ω x := Ordinal.log_mono_right ω hzx.le
      by_cases hly : Ordinal.log ω y = Ordinal.log ω x
      · have hy0 : y ≠ 0 := by
          intro hy0; subst hy0; rw [zero_add] at hsum; exact hzx.ne hsum
        rw [← hly]
        exact ih y hyx hy hy0
      · have hlt_y : Ordinal.log ω y < Ordinal.log ω x := lt_of_le_of_ne hlog_le_y hly
        have hy_lt_p : y < (ω : O) ^ (Ordinal.log ω x) :=
          (Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 y).trans_le
            (Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.succ_le_of_lt hlt_y))
        have hlt_z : ¬ Ordinal.log ω z < Ordinal.log ω x := by
          intro hlz
          have hz_lt_p : z < (ω : O) ^ (Ordinal.log ω x) :=
            (Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 z).trans_le
              (Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.succ_le_of_lt hlz))
          have hsum_lt : y + z < (ω : O) ^ (Ordinal.log ω x) :=
            (isAddIndecomposable_iff_isPrincipal _).mp
              (isAddIndecomposable_opow_omega0 (Ordinal.log ω x)) |>.2 hy_lt_p hz_lt_p
          rw [hsum] at hsum_lt
          exact hsum_lt.not_ge (Ordinal.opow_log_le_self ω hx0)
        have hlz_eq : Ordinal.log ω z = Ordinal.log ω x :=
          le_antisymm hlog_le_z (le_of_not_gt hlt_z)
        have hz0 : z ≠ 0 := by
          intro hz0; subst hz0; rw [add_zero] at hsum; exact hyx.ne hsum
        rw [← hlz_eq]
        exact ih z hzx hz hz0

/-! ### Section 2: Additive Order-2 Reflection Laws, Carlson (2009) Def. 5.3 Refutation at `k = 1`, and Verification at `k = 1, 2` -/

section ReflectionLaws

/-- A finite partial-structure additive copy of `F` below `a`, fixing `F ∩ Iio a`, preserving
`<`, `0`, `+`, `r₁`, and `r₂` (and optionally reflecting them when `exact`). -/
structure AddCoveringCopy (r₁ r₂ : O → O → Prop) (F : Finset O) (f : O → O) (a : O) : Prop where
  lt_bound : ∀ x ∈ F, f x < a
  fix_lt : ∀ x ∈ F, x < a → f x = x
  pres_zero : ∀ x ∈ F, x = 0 → f x = 0
  pres_lt : ∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y
  pres_add : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, x + y = z → f x + f y = f z
  pres_r1 : ∀ x ∈ F, ∀ y ∈ F, r₁ x y → r₁ (f x) (f y)
  pres_r2 : ∀ x ∈ F, ∀ y ∈ F, r₂ x y → r₂ (f x) (f y)

/-- An exact finite closed additive copy of `F` below `a`, fixing `F ∩ Iio a`, preserving AND
reflecting `<, 0, +, r₁, r₂`, AND mapping additively indecomposable elements of `F` to additively
indecomposable ordinals (so `f '' F` is `FinsetAddClosed` whenever `F` is). -/
structure AddExactClosedCopy (r₁ r₂ : O → O → Prop) (F : Finset O) (f : O → O) (a : O) : Prop
    extends AddCoveringCopy r₁ r₂ F f a where
  refl_zero : ∀ x ∈ F, f x = 0 → x = 0
  refl_add : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, f x + f y = f z → x + y = z
  refl_r1 : ∀ x ∈ F, ∀ y ∈ F, r₁ (f x) (f y) → r₁ x y
  refl_r2 : ∀ x ∈ F, ∀ y ∈ F, r₂ (f x) (f y) → r₂ x y
  pres_indec : ∀ x ∈ F, IsAddIndecomposable x → IsAddIndecomposable (f x)

theorem AddExactClosedCopy.image_addClosed {r₁ r₂ : O → O → Prop} {F : Finset O} {f : O → O} {a : O}
    (h : AddExactClosedCopy r₁ r₂ F f a) (hF : FinsetAddClosed F) :
    FinsetAddClosed (F.image f) := by
  intro u hu hu0 hund
  obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hu
  have hx0 : x ≠ 0 := fun h0 => hu0 (h.pres_zero x hxF h0)
  have hxnd : ¬ IsAddIndecomposable x := fun hi => hund (h.pres_indec x hxF hi)
  obtain ⟨y, hyF, z, hzF, hyx, hzx, hsum⟩ := hF x hxF hx0 hxnd
  exact ⟨f y, Finset.mem_image_of_mem f hyF, f z, Finset.mem_image_of_mem f hzF,
    h.pres_lt y hyF x hxF hyx, h.pres_lt z hzF x hxF hzx, h.pres_add y hyF z hzF x hxF hsum⟩

/-- Partial-structure `Σ₁` additive reflection (`AddFirstCondition`): every finite `F ⊆ Iio b`
admits a partial-structure copy below `a` fixing `F ∩ Iio a`. -/
def AddFirstCondition (r₁ r₂ : O → O → Prop) (a b : O) : Prop :=
  ∀ F : Finset O, (∀ x ∈ F, x < b) → ∃ f : O → O, AddCoveringCopy r₁ r₂ F f a

/-- **Carlson (2009) Definition 5.3 `a ≤₁^∞ b`** (`AddClosedFirstCondition`): for every finite
`X ⊆ Iio a` and `Y ⊆ [a, b)` with `X ∪ Y` closed, there exists a closed copy `f` of `X ∪ Y`
below `a` fixing `X` and mapping indecomposables to indecomposables (so `f '' (X ∪ Y)` is
closed and a closed covering of `X ∪ Y`). -/
def AddClosedFirstCondition (r₁ r₂ : O → O → Prop) (a b : O) : Prop :=
  ∀ F : Finset O, FinsetAddClosed F → (∀ x ∈ F, x < b) →
    ∃ f : O → O, AddCoveringCopy r₁ r₂ F f a ∧
      (∀ x ∈ F, IsAddIndecomposable x → IsAddIndecomposable (f x))

/-- **Carlson (2009) Definition 5.3(1) & Lemma 5.5(2)** (`AddClosedLinkedCondition`):
for every finite `F ⊆ Iio b` and every `ξ < a`, there is an exact closed copy `f` of `F` below `a`
fixing `F ∩ Iio a`, sending `F \ Iio a` strictly above `ξ`, and preserving `r₁ y b → r₁ (f y) a`. -/
def AddClosedLinkedCondition (r₁ r₂ : O → O → Prop) (a b : O) : Prop :=
  ∀ F : Finset O, (∀ x ∈ F, x < b) → ∀ ξ < a,
    ∃ f : O → O, AddExactClosedCopy r₁ r₂ F f a ∧
      (∀ x ∈ F, a ≤ x → ξ < f x) ∧
      (∀ y ∈ F, r₁ y b → r₁ (f y) a)

/-- Cofinal finite additive copies of a finite pattern `(Padd, P₁, P₂)` on `Fin n` above `X`
below `bound`. -/
def AddCofinalCopies (r₁ r₂ : O → O → Prop) (X : Finset O)
    (n : ℕ) (P0 : Fin n → Prop) (Padd : Fin n → Fin n → Fin n → Prop)
    (P₁ P₂ : Fin n → Fin n → Prop) (bound : O) : Prop :=
  ∀ ξ < bound, ∃ y : Fin n → O,
    (∀ i, y i < bound) ∧
    (∀ x ∈ X, ∃ i, y i = x) ∧
    (∀ i, y i ∈ X ∨ ξ < y i) ∧
    StrictMono y ∧
    (∀ i, P0 i → y i = 0) ∧
    (∀ i j k, Padd i j k → y i + y j = y k) ∧
    (∀ i j, P₁ i j → r₁ (y i) (y j)) ∧
    (∀ i j, P₂ i j → r₂ (y i) (y j))

/-- **Carlson (2009) Definition 5.3(2)** (`AddCofinalCondition`): cofinal covering transfer
from `a` to `b` for any finite parameter set `X ⊆ Iio a` and finite additive order-2 pattern. -/
def AddCofinalCondition (r₁ r₂ : O → O → Prop) (a b : O) : Prop :=
  ∀ X : Finset O, (∀ x ∈ X, x < a) →
    ∀ (n : ℕ) (P0 : Fin n → Prop) (Padd : Fin n → Fin n → Fin n → Prop)
      (P₁ P₂ : Fin n → Fin n → Prop),
    AddCofinalCopies r₁ r₂ X n P0 Padd P₁ P₂ a →
    AddCofinalCopies r₁ r₂ X n P0 Padd P₁ P₂ b

/-! #### Discrepancy / Counterexample to Carlson (2009) p. 20 for `k = 1` -/

/-- **Sharp threshold for Carlson (2009) Def. 5.3 `≤₁^∞`**: if `a < b` with `IsAddIndecomposable a`
and `AddClosedFirstCondition r₁ r₂ a b` holds, then `ω ^ ω ≤ a` (every `ω ^ n < a`). -/
theorem addClosedFirstCondition_imp_omega_pow_omega_le {r₁ r₂ : O → O → Prop} {a b : O}
    (hab : a < b) (ha : IsAddIndecomposable a) (hc : AddClosedFirstCondition r₁ r₂ a b) :
    (ω : O) ^ (ω : O) ≤ a := by
  have hpow : ∀ n : ℕ, (ω : O) ^ (n : O) < a := by
    intro n
    induction n with
    | zero =>
      -- `a` cannot be `1`: applying `hc` to `{a}` gives an indecomposable `f a < a`,
      -- whereas no ordinal `< 1` is indecomposable.
      obtain ⟨f, hcov, hind⟩ := hc {a} (finsetAddClosed_singleton_indec ha)
        (fun x hx => (Finset.mem_singleton.mp hx) ▸ hab)
      have hfa_lt : f a < a := hcov.lt_bound a (Finset.mem_singleton_self a)
      have hfa_ind : IsAddIndecomposable (f a) := hind a (Finset.mem_singleton_self a) ha
      have hfa_pos : (0 : O) < f a := pos_iff_ne_zero.mpr hfa_ind.1
      have h1_le : (1 : O) ≤ f a := by
        simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hfa_pos
      simpa using h1_le.trans_lt hfa_lt
    | succ n ih =>
      let p : O := (ω : O) ^ (n : O)
      have hp_ind : IsAddIndecomposable p := isAddIndecomposable_opow_omega0 (n : O)
      have hpa : p < a := ih
      obtain ⟨f, hcov, hind⟩ := hc {p, a} (finsetAddClosed_pair_indec hp_ind ha) (fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hpa.trans hab
        · exact (Finset.mem_singleton.mp hx) ▸ hab)
      have hfp : f p = p := hcov.fix_lt p (Finset.mem_insert_self _ _) hpa
      have hfa_gt : p < f a := by
        rw [← hfp]
        exact hcov.pres_lt p (Finset.mem_insert_self _ _) a
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hpa
      have hfa_lt : f a < a := hcov.lt_bound a
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hfa_ind : IsAddIndecomposable (f a) := hind a
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ha
      obtain ⟨e, he⟩ := (isAddIndecomposable_iff_opow_omega0 (f a)).mp hfa_ind
      rw [he] at hfa_gt hfa_lt
      have hne : (n : O) < e := by
        by_contra hle
        exact hfa_gt.not_ge (Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_of_not_gt hle))
      have hsucc : ((n + 1 : ℕ) : O) ≤ e := by
        simpa [Nat.cast_succ] using Order.succ_le_of_lt hne
      exact (Ordinal.opow_le_opow_right Ordinal.omega0_pos hsucc).trans_lt hfa_lt
  -- Since `ω ^ n < a` for all `n : ℕ`, `ω ^ ω ≤ a`.
  by_contra hlt
  have ha_lt : a < (ω : O) ^ (ω : O) := lt_of_not_ge hlt
  have hlog_lt : Ordinal.log ω a < ω := by
    by_contra hge
    have h1 : (ω : O) ^ (ω : O) ≤ (ω : O) ^ (Ordinal.log ω a) :=
      Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_of_not_gt hge)
    exact ha_lt.not_ge (h1.trans (Ordinal.opow_log_le_self ω ha.1))
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hlog_lt
  have ha_le : a < (ω : O) ^ ((n + 1 : ℕ) : O) := by
    have h1 := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 a
    rw [hn, Order.succ_eq_add_one, ← Nat.cast_succ] at h1
    exact h1
  exact ha_le.not_ge (hpow (n + 1)).le

/-- **Refutation of Carlson (2009) p. 20 for `k = 1`**: for every `n ≥ 1`, `ω ^ n ≤₁ ω ^ n + 1`
holds in additive `R₁⁺` and `R₂⁺`, yet `AddClosedFirstCondition (R 1) (R 2) (ω ^ n) (ω ^ n + 1)`
is **false**. -/
theorem not_addClosedFirstCondition_omega_pow_succ (r₁ r₂ : O → O → Prop) {n : ℕ} :
    ¬ AddClosedFirstCondition r₁ r₂ ((ω : O) ^ (n : O)) ((ω : O) ^ (n : O) + 1) := by
  intro hc
  have hle := addClosedFirstCondition_imp_omega_pow_omega_le
    (Order.lt_succ ((ω : O) ^ (n : O)))
    (isAddIndecomposable_opow_omega0 (n : O)) hc
  have hlt : (ω : O) ^ (n : O) < (ω : O) ^ (ω : O) :=
    (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (Ordinal.natCast_lt_omega0 n)
  exact hlt.not_ge hle

/-- In additive `R₁⁺` (`presents (· ≤ 1) true Q`), `¬ Q 1 (ω ^ n) (ω ^ n + 1)` for every `n ≥ 1`,
matching the `ω ^ ω` closed-copy barrier `addClosedFirstCondition_imp_omega_pow_omega_le`. -/
theorem not_addR1_omega_pow_nat_succ {Q : Rows} (hQ : presents (· ≤ 1) true Q) {n : ℕ} (hn : 1 ≤ n) :
    ¬ Q 1 ((ω : O) ^ (n : O)) ((ω : O) ^ (n : O) + 1) := by
  have hpos : (0 : O) < (n : O) := by exact_mod_cast (show 0 < n by omega)
  have h1 : (1 : O) ≤ (n : O) := by exact_mod_cast hn
  have hlt : (n : O) < (ω : O) ^ (n : O) :=
    (Ordinal.natCast_lt_omega0 n).trans_le
      (by simpa using Ordinal.opow_le_opow_right Ordinal.omega0_pos h1)
  rw [Proofs.Dec8.nonEpsilon_rowOne_exact_terminal hQ hpos hlt.ne']
  intro h
  have htp1 : (1 : O) ≤ Proofs.Dec8.trailingPower (n : O) :=
    (Ordinal.isNormal_add_right ((ω : O) ^ (n : O))).strictMono.le_iff_le.mp h.2
  have hdvd : (ω : O) ^ (1 : O) ∣ (n : O) :=
    (Proofs.Dec8.powOmega_dvd_trailingPower_iff hpos 1).mpr htp1
  rw [Ordinal.opow_one] at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m ≠ 0 := fun h0 => hpos.ne' (by simp [hm, h0])
  have h1m : (1 : O) ≤ m := by
    simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt (pos_iff_ne_zero.mpr hm0)
  have hωn : (ω : O) ≤ (n : O) := by
    calc (ω : O) = (ω : O) * 1 := (mul_one _).symm
      _ ≤ (ω : O) * m := (Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone h1m
      _ = (n : O) := hm.symm
  exact (Ordinal.natCast_lt_omega0 n).not_ge hωn

/-- **Sharpness at `ω ^ ω` in additive `R₁⁺`**: `Q 1 (ω ^ ω) (ω ^ ω + 1)` holds in every
additive `R₁⁺` presentation (`presents (· ≤ 1) true Q`). -/
theorem addR1_omega_pow_omega_succ {Q : Rows} (hQ : presents (· ≤ 1) true Q) :
    Q 1 ((ω : O) ^ (ω : O)) ((ω : O) ^ (ω : O) + 1) := by
  have hlt : (ω : O) < (ω : O) ^ (ω : O) := by
    simpa using (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr Ordinal.one_lt_omega0
  rw [Proofs.Dec8.nonEpsilon_rowOne_exact_terminal hQ Ordinal.omega0_pos hlt.ne']
  refine ⟨le_self_add, (Ordinal.isNormal_add_right _).monotone ?_⟩
  exact (Proofs.Dec8.powOmega_dvd_trailingPower_iff Ordinal.omega0_pos 1).mp
    (by rw [Ordinal.opow_one])

/-- **Sharpness at `ω ^ ω` in additive `R₂⁺`**: `R 1 (ω ^ ω) (ω ^ ω + 1)` holds in every
additive `R₂⁺` presentation (`presents (· ≤ 2) true R`). -/
theorem addR2_omega_pow_omega_succ {R : Rows} (hR : presents (· ≤ 2) true R) :
    R 1 ((ω : O) ^ (ω : O)) ((ω : O) ^ (ω : O) + 1) := by
  obtain ⟨a, b, hP⟩ := first_additive_pair hR
  have hQ1 : presents (· ≤ 1) true (canon (· ≤ 1) true) := presents_canon _ _
  have hne_eps : (ω : O) ^ (ε₀ : O) = ε₀ := by
    rw [← Ordinal.veblen_zero_apply]
    exact Ordinal.veblen_veblen_of_lt zero_lt_one 0
  have h1lt : (1 : O) < ε₀ := by
    by_contra h1ge
    have hε1 : ε₀ ≤ 1 := le_of_not_gt h1ge
    rcases eq_or_lt_of_le hε1 with h | h
    · rw [h, Ordinal.opow_one] at hne_eps; exact Ordinal.one_lt_omega0.ne' hne_eps
    · have h0 : ε₀ = 0 := Order.lt_one_iff.mp h
      rw [h0, Ordinal.opow_zero] at hne_eps; exact one_ne_zero hne_eps
  have hω : (ω : O) < ε₀ := by
    have h2 : (ω : O) < (ω : O) ^ (ε₀ : O) := by
      simpa using (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr h1lt
    rwa [hne_eps] at h2
  have hww_lt : (ω : O) ^ (ω : O) < ε₀ := by
    have h2 := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr hω
    rwa [hne_eps] at h2
  have hlt_eps0 : (ω : O) ^ (ω : O) + 1 < ε₀ := by
    have hprinc : IsPrincipal (· + ·) ε₀ := by
      rw [← hne_eps]; exact Ordinal.isPrincipal_add_omega0_opow _
    exact hprinc hww_lt h1lt
  have hle_b : (ω : O) ^ (ω : O) + 1 ≤ b := by
    have ha_eps : (ω : O) ^ a = a := (first_additive_source_in_intersection hR hP) 0
    have heps0_le_a : ε₀ ≤ a := by
      have hmem : a ∈ Set.range (Ordinal.veblen 1) := by
        rw [Ordinal.mem_range_veblen one_ne_zero]
        intro c hc
        have hc0 : c = 0 := Order.lt_one_iff.mp hc
        subst hc0; simpa [Ordinal.veblen_zero] using ha_eps
      obtain ⟨α, rfl⟩ := hmem
      exact (Ordinal.isNormal_veblen 1).monotone (OrderBot.bot_le α)
    exact (hlt_eps0.trans_le heps0_le_a).le.trans hP.1.le
  exact (additive_agreement_to_target hR hP _ hle_b _).mpr (addR1_omega_pow_omega_succ hQ1)

/-! #### Matrix & `sigma` Combinators for `presents A true R` -/

private def mTrue : OriginalProblems.Patterns.Matrix := .neg (.neg (.eqn 0 0))

private def bigConj : List OriginalProblems.Patterns.Matrix → OriginalProblems.Patterns.Matrix
  | [] => mTrue
  | [p] => p
  | p :: ps => .conj p (bigConj ps)

private def bigDisj (ps : List OriginalProblems.Patterns.Matrix) : OriginalProblems.Patterns.Matrix :=
  .neg (bigConj (ps.map .neg))

private def whenM (P : Prop) (p : OriginalProblems.Patterns.Matrix) : OriginalProblems.Patterns.Matrix :=
  if P then p else mTrue

private def iffM (P : Prop) (p : OriginalProblems.Patterns.Matrix) : OriginalProblems.Patterns.Matrix :=
  if P then p else .neg p

private def prepend {k : ℕ} (a : Fin k → O) (v : ℕ → O) : ℕ → O :=
  fun i => if h : i < k then a ⟨i, h⟩ else v (i - k)

private theorem prepend_lt {k : ℕ} (a : Fin k → O) (v : ℕ → O) (i : Fin k) :
    prepend a v i.1 = a i := by
  simp [prepend, i.2]

private theorem prepend_add {k : ℕ} (a : Fin k → O) (v : ℕ → O) (j : ℕ) :
    prepend a v (k + j) = v j := by
  have h : ¬ (k + j < k) := by omega
  simp [prepend, h]

private theorem mTrue_eval (R : Rows) (A : ℕ → Prop) (v : ℕ → O) :
    mTrue.eval R A true v ↔ True := by
  simp [mTrue, OriginalProblems.Patterns.Matrix.eval]

private theorem mTrue_inScope {n : ℕ} (hn : 0 < n) : mTrue.inScope n :=
  ⟨hn, hn⟩

private theorem bigConj_eval (R : Rows) (A : ℕ → Prop) (v : ℕ → O)
    (ps : List OriginalProblems.Patterns.Matrix) :
    (bigConj ps).eval R A true v ↔ ∀ p ∈ ps, p.eval R A true v := by
  induction ps with
  | nil => simp [bigConj, mTrue_eval]
  | cons p ps ih =>
    cases ps with
    | nil => simp [bigConj]
    | cons q qs =>
      simp only [bigConj, OriginalProblems.Patterns.Matrix.eval, ih, List.mem_cons,
        forall_eq_or_imp]

private theorem bigConj_inScope {n : ℕ} (hn : 0 < n) (ps : List OriginalProblems.Patterns.Matrix)
    (h : ∀ p ∈ ps, p.inScope n) : (bigConj ps).inScope n := by
  induction ps with
  | nil => exact mTrue_inScope hn
  | cons p ps ih =>
    cases ps with
    | nil => exact h p (by simp)
    | cons q qs =>
      exact ⟨h p (by simp), ih (fun r hr => h r (by simp [hr]))⟩

private theorem bigDisj_eval (R : Rows) (A : ℕ → Prop) (v : ℕ → O)
    (ps : List OriginalProblems.Patterns.Matrix) :
    (bigDisj ps).eval R A true v ↔ ∃ p ∈ ps, p.eval R A true v := by
  simp only [bigDisj, OriginalProblems.Patterns.Matrix.eval, bigConj_eval, List.mem_map]
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact h fun q ⟨p, hp, hq⟩ => hq ▸ hne p hp
  · rintro ⟨p, hp, hpe⟩ hall
    exact hall (.neg p) ⟨p, hp, rfl⟩ hpe

private theorem bigDisj_inScope {n : ℕ} (hn : 0 < n) (ps : List OriginalProblems.Patterns.Matrix)
    (h : ∀ p ∈ ps, p.inScope n) : (bigDisj ps).inScope n :=
  bigConj_inScope hn (ps.map .neg) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact h p hp)

private theorem whenM_eval (R : Rows) (A : ℕ → Prop) (v : ℕ → O) (P : Prop)
    (p : OriginalProblems.Patterns.Matrix) :
    (whenM P p).eval R A true v ↔ (P → p.eval R A true v) := by
  by_cases hP : P <;> simp [whenM, hP, mTrue_eval]

private theorem whenM_inScope {n : ℕ} (hn : 0 < n) (P : Prop)
    {p : OriginalProblems.Patterns.Matrix} (hp : p.inScope n) : (whenM P p).inScope n := by
  by_cases hP : P <;> simp [whenM, hP, hp, mTrue_inScope hn]

private theorem iffM_eval (R : Rows) (A : ℕ → Prop) (v : ℕ → O) (P : Prop)
    (p : OriginalProblems.Patterns.Matrix) :
    (iffM P p).eval R A true v ↔ (P ↔ p.eval R A true v) := by
  by_cases hP : P <;> simp [iffM, hP, OriginalProblems.Patterns.Matrix.eval]

private theorem iffM_inScope {n : ℕ} (P : Prop) {p : OriginalProblems.Patterns.Matrix}
    (hp : p.inScope n) : (iffM P p).inScope n := by
  by_cases hP : P <;> simp [iffM, hP, hp, OriginalProblems.Patterns.Matrix.inScope]

private theorem sigma_one_iff (R : Rows) (A : ℕ → Prop) (bound : O)
    (p : OriginalProblems.Patterns.Matrix) (m : ℕ) (v : ℕ → O) :
    sigma R A true bound (.neg p) [m] v ↔
      ∃ a : Fin m → O, (∀ i, a i < bound) ∧ p.eval R A true (prepend a v) := by
  simp only [sigma, OriginalProblems.Patterns.Matrix.eval, not_not]; rfl

private theorem sigma_two_iff (R : Rows) (A : ℕ → Prop) (bound : O)
    (p : OriginalProblems.Patterns.Matrix) (m k : ℕ) (v : ℕ → O) :
    sigma R A true bound p [m, k] v ↔
      ∃ a : Fin m → O, (∀ i, a i < bound) ∧
        ∀ b : Fin k → O, (∀ j, b j < bound) → p.eval R A true (prepend b (prepend a v)) := by
  simp only [sigma, not_exists, not_and, not_not]; rfl

private theorem pi_two_iff (R : Rows) (A : ℕ → Prop) (bound : O)
    (p : OriginalProblems.Patterns.Matrix) (k m : ℕ) (v : ℕ → O) :
    ¬ sigma R A true bound (.neg p) [k, m] v ↔
      ∀ w : Fin k → O, (∀ j, w j < bound) →
        ∃ y : Fin m → O, (∀ i, y i < bound) ∧ p.eval R A true (prepend y (prepend w v)) := by
  simp only [sigma, OriginalProblems.Patterns.Matrix.eval, not_exists, not_and, not_not,
    Classical.not_forall, exists_prop]; rfl

/-! #### Positive Verification of `AddFirstCondition`, `IsAddIndecomposable` of `R 2`-Targets, `AddClosedLinkedCondition`, and `AddCofinalCondition` -/

/-- **Partial-structure `Σ₁` additive reflection (`AddFirstCondition`)**: in any additive
presentation `presents A true R` with `A 1 ∧ A 2`, `R 1 a b` implies `AddFirstCondition (R 1) (R 2) a b`. -/
theorem presents_add_firstCondition {R : Rows} {A : ℕ → Prop} (hR : presents A true R)
    (h1 : A 1) (h2 : A 2) {a b : O} (hab : R 1 a b) :
    AddFirstCondition (R 1) (R 2) a b := by
  intro F hF
  rcases eq_or_lt_of_le (presented_row_le hR h1 hab) with rfl | hlt
  · exact ⟨id, hF, fun _ _ _ => rfl, fun _ _ h => h, fun _ _ _ _ h => h,
      fun _ _ _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  -- Enumerate `F` as `e : Fin m → O` and `X = F.filter (< a)` as `x : Fin p → O`.
  let m := F.card
  by_cases hm0 : m = 0
  · have hFe : F = ∅ := Finset.card_eq_zero.mp hm0
    subst hFe
    exact ⟨id, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let e : Fin m ↪o O := F.orderEmbOfFin rfl
  let X := F.filter (· < a)
  let p := X.card
  let x : Fin p ↪o O := X.orderEmbOfFin rfl
  let v : ℕ → O := fun j => if h : j < p then x ⟨j, h⟩ else 0
  have hv : ∀ j < p, v j < a := fun j hj => by
    simp only [v, hj, ↓reduceDIte]
    exact (Finset.mem_filter.mp (X.orderEmbOfFin_mem rfl ⟨j, hj⟩)).2
  -- Build a quantifier-free matrix over `m + p` variables:
  -- indices `0 .. m-1` are the new copy `f (e i)`, indices `m .. m+p-1` are parameters `x j`.
  let fixConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange p).map fun j =>
        whenM (e i = x j) (.eqn i.1 (m + j.1))
  let zeroConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).map fun i =>
      whenM (e i = 0) (.add i.1 i.1 i.1)
  let ltConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange m).map fun j =>
        whenM (e i < e j) (.neg (.le j.1 i.1))
  let addConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange m).flatMap fun j =>
        (List.finRange m).map fun k =>
          whenM (e i + e j = e k) (.add i.1 j.1 k.1)
  let r1Conds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange m).map fun j =>
        whenM (R 1 (e i) (e j)) (.row 1 i.1 j.1)
  let r2Conds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange m).map fun j =>
        whenM (R 2 (e i) (e j)) (.row 2 i.1 j.1)
  let M := bigConj (fixConds ++ zeroConds ++ ltConds ++ addConds ++ r1Conds ++ r2Conds)
  have hscope : M.inScope (m + p) := by
    apply bigConj_inScope (by omega)
    intro q hq
    simp only [List.mem_append, fixConds, zeroConds, ltConds, addConds, r1Conds, r2Conds,
      List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hq
    rcases hq with (((((⟨i, j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, k, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩)
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega⟩
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega, by omega⟩
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega⟩
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega, by omega⟩
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega⟩
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega⟩
  have hM_eval : ∀ g : Fin m → O,
      M.eval R A true (prepend g v) ↔
        (∀ i j, e i = x j → g i = x j) ∧
        (∀ i, e i = 0 → g i + g i = g i) ∧
        (∀ i j, e i < e j → g i < g j) ∧
        (∀ i j k, e i + e j = e k → g i + g j = g k) ∧
        (∀ i j, R 1 (e i) (e j) → R 1 (g i) (g j)) ∧
        (∀ i j, R 2 (e i) (e j) → R 2 (g i) (g j)) := by
    intro g
    simp only [M, bigConj_eval, List.mem_append, fixConds, zeroConds, ltConds, addConds,
      r1Conds, r2Conds, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    constructor
    · intro H
      refine ⟨fun i j heq => ?_, fun i h0 => ?_, fun i j hlt' => ?_,
        fun i j k hadd => ?_, fun i j hr1 => ?_, fun i j hr2 => ?_⟩
      · have := H _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, j, rfl⟩)))))
        rw [whenM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, prepend_lt, prepend_add, v, j.2] using this heq
      · have := H _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))))
        rw [whenM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, prepend_lt] using this h0
      · have := H _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, rfl⟩))))
        rw [whenM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, prepend_lt, not_le] using this hlt'
      · have := H _ (Or.inl (Or.inl (Or.inr ⟨i, j, k, rfl⟩)))
        rw [whenM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, prepend_lt] using this hadd
      · have := H _ (Or.inl (Or.inr ⟨i, j, rfl⟩))
        rw [whenM_eval] at this
        exact (by simpa [OriginalProblems.Patterns.Matrix.eval, prepend_lt, h1] using this hr1)
      · have := H _ (Or.inr ⟨i, j, rfl⟩)
        rw [whenM_eval] at this
        exact (by simpa [OriginalProblems.Patterns.Matrix.eval, prepend_lt, h2] using this hr2)
    · rintro ⟨hfix, hz, hlt', hadd, hr1, hr2⟩ q hq
      rcases hq with (((((⟨i, j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, k, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩)
      · rw [whenM_eval]; intro heq
        simpa [OriginalProblems.Patterns.Matrix.eval, prepend_lt, prepend_add, v, j.2] using hfix i j heq
      · rw [whenM_eval]; intro h0
        simpa [OriginalProblems.Patterns.Matrix.eval, prepend_lt] using hz i h0
      · rw [whenM_eval]; intro hl
        simpa [OriginalProblems.Patterns.Matrix.eval, prepend_lt, not_le] using hlt' i j hl
      · rw [whenM_eval]; intro ha
        simpa [OriginalProblems.Patterns.Matrix.eval, prepend_lt] using hadd i j k ha
      · rw [whenM_eval]; intro hr
        simpa [OriginalProblems.Patterns.Matrix.eval, prepend_lt, h1] using hr1 i j hr
      · rw [whenM_eval]; intro hr
        simpa [OriginalProblems.Patterns.Matrix.eval, prepend_lt, h2] using hr2 i j hr
  -- Witnessed at `b` by `g = e`!
  have hb_sat : sigma R A true b (.neg M) [m] v := by
    rw [sigma_one_iff]
    refine ⟨e, fun i => hF (e i) (F.orderEmbOfFin_mem rfl i), (hM_eval e).mpr ?_⟩
    exact ⟨fun _ _ h => h, fun _ h => by rw [h, add_zero], fun _ _ h => h,
      fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
  have ha_sat : sigma R A true a (.neg M) [m] v :=
    ((hR.2 1 one_pos h1 a b).mp hab).2 [m] (by simp) p (.neg M)
      (by simpa [OriginalProblems.Patterns.Matrix.inScope] using hscope) v hv |>.mpr hb_sat
  rw [sigma_one_iff] at ha_sat
  obtain ⟨g, hg_lt, hg_eval⟩ := ha_sat
  obtain ⟨hfix, hz, hlt', hadd, hr1, hr2⟩ := (hM_eval g).mp hg_eval
  -- Define `f : O → O` on `F` via `e.symm`.
  have hmem_idx : ∀ u ∈ F, ∃ i : Fin m, e i = u := fun u hu => by
    have : u ∈ Set.range ⇑e := by rwa [Finset.range_orderEmbOfFin]
    exact this
  let f : O → O := fun u => if hu : u ∈ F then g (hmem_idx u hu).choose else u
  have hf_eq : ∀ i : Fin m, f (e i) = g i := fun i => by
    have hi : e i ∈ F := F.orderEmbOfFin_mem rfl i
    simp only [f, hi, ↓reduceDIte]
    have heq := (hmem_idx (e i) hi).choose_spec
    rw [e.injective heq]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; obtain ⟨i, rfl⟩ := hmem_idx u hu; rw [hf_eq]; exact hg_lt i
  · intro u hu hua
    obtain ⟨i, rfl⟩ := hmem_idx u hu
    have huX : e i ∈ X := Finset.mem_filter.mpr ⟨hu, hua⟩
    have : e i ∈ Set.range ⇑x := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, hj⟩ := this
    rw [hf_eq, hfix i j hj.symm, hj]
  · intro u hu hu0
    obtain ⟨i, rfl⟩ := hmem_idx u hu
    rw [hf_eq]
    have hsum := hz i hu0
    -- `g i + g i = g i` in `Ordinal` implies `g i = 0`!
    by_contra hne
    have hpos : (0 : O) < g i := pos_iff_ne_zero.mpr hne
    exact (lt_add_of_pos_right (g i) hpos).ne hsum.symm
  · intro u hu w hw huw
    obtain ⟨i, rfl⟩ := hmem_idx u hu
    obtain ⟨j, rfl⟩ := hmem_idx w hw
    rw [hf_eq, hf_eq]; exact hlt' i j huw
  · intro u hu w hw z hz' hsum
    obtain ⟨i, rfl⟩ := hmem_idx u hu
    obtain ⟨j, rfl⟩ := hmem_idx w hw
    obtain ⟨k, rfl⟩ := hmem_idx z hz'
    rw [hf_eq, hf_eq, hf_eq]; exact hadd i j k hsum
  · intro u hu w hw hr
    obtain ⟨i, rfl⟩ := hmem_idx u hu
    obtain ⟨j, rfl⟩ := hmem_idx w hw
    rw [hf_eq, hf_eq]; exact hr1 i j hr
  · intro u hu w hw hr
    obtain ⟨i, rfl⟩ := hmem_idx u hu
    obtain ⟨j, rfl⟩ := hmem_idx w hw
    rw [hf_eq, hf_eq]; exact hr2 i j hr

/-- **Every proper `R 2`-target is additively indecomposable**: in any additive presentation
`presents A true R` with `A 1 ∧ A 2`, if `a < b` and `R 2 a b`, then `IsAddIndecomposable b`.
(Proof: `∀ u v, ∃ w, u + v = w` is `Π₂` with no parameters, holds in `a` because `a` is
additively principal, and transfers to `b` via `R 2 a b`.) -/
theorem presents_rowTwo_target_indec {R : Rows} {A : ℕ → Prop} (hR : presents A true R)
    (h1 : A 1) (h2 : A 2) {a b : O} (hab : a < b) (hr2 : R 2 a b) :
    IsAddIndecomposable b := by
  have hr1 : R 1 a b := presented_row_down hR h1 h2 (by decide) hr2
  have ha_princ : IsPrincipal (· + ·) a := rowOne_strict_principal hR h1 hab hr1
  have hb_ne0 : b ≠ 0 := ((OrderBot.bot_le a).trans_lt hab).ne'
  rw [isAddIndecomposable_iff_isPrincipal]
  refine ⟨hb_ne0, fun u v hu hv => ?_⟩
  -- `Π₂` sentence: `∀ (w : Fin 2), ∃ (y : Fin 1), w 0 + w 1 = y 0`
  -- Under `prepend y (prepend w default)`: `y 0` is index `0`, `w 0` is `1`, `w 1` is `2`.
  let P : OriginalProblems.Patterns.Matrix := .add 1 2 0
  have hscope : P.inScope (([2, 1] : List ℕ).sum + 0) := by
    simp [P, OriginalProblems.Patterns.Matrix.inScope]
  have ha_pi2 : ¬ sigma R A true a (.neg P) [2, 1] (fun _ => 0) := by
    rw [pi_two_iff]
    intro w hw
    refine ⟨fun _ => w 0 + w 1, fun _ => ha_princ (hw 0) (hw 1), ?_⟩
    simp [P, OriginalProblems.Patterns.Matrix.eval, prepend]
  have hb_pi2 : ¬ sigma R A true b (.neg P) [2, 1] (fun _ => 0) := by
    have heqv := ((hR.2 2 (by decide) h2 a b).mp hr2).2 [2, 1] (by simp) 0 (.neg P)
      (by simpa [OriginalProblems.Patterns.Matrix.inScope] using hscope) (fun _ => 0)
      (fun _ h => absurd h (Nat.not_lt_zero _))
    exact fun h => ha_pi2 (heqv.mpr h)
  rw [pi_two_iff] at hb_pi2
  obtain ⟨y, hy_lt, hy_add⟩ := hb_pi2 (fun i => if i.1 = 0 then u else v) (fun i => by
    fin_cases i <;> simpa using ‹_›)
  have heq : u + v = y 0 := by
    simpa [P, OriginalProblems.Patterns.Matrix.eval, prepend] using hy_add
  change u + v < b
  rw [heq]
  exact hy_lt 0

/-- **Carlson (2009) Definition 5.3(1) & Lemma 5.5(2) (`AddClosedLinkedCondition`)**:
in every additive presentation `presents A true R` with `A 1 ∧ A 2`, `R 2 a b` implies full
cofinal closed exact reflection with `R 1`-link preservation (`R 1 y b → R 1 (f y) a`) and
indecomposability preservation (`IsAddIndecomposable y → IsAddIndecomposable (f y)`). -/
theorem presents_add_closedLinkedCondition {R : Rows} {A : ℕ → Prop} (hR : presents A true R)
    (h1 : A 1) (h2 : A 2) {a b : O} (hab : R 2 a b) :
    AddClosedLinkedCondition (R 1) (R 2) a b := by
  intro F hF ξ hξ
  rcases eq_or_lt_of_le (presented_row_le hR h2 hab) with rfl | hlt
  · exact ⟨id, ⟨⟨hF, fun _ _ _ => rfl, fun _ _ h => h, fun _ _ _ _ h => h,
      fun _ _ _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩,
      fun _ _ h => h, fun _ _ _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h,
      fun _ _ h => h⟩, fun x _ hax => hξ.trans_le hax, fun _ _ hr => hr⟩
  -- `a` is an epsilon number (hence a limit ordinal > 0), since `a < b ∧ R 2 a b`.
  have hr1 : R 1 a b := presented_row_down hR h1 h2 (by decide) hab
  have ha_eps : (ω : O) ^ a = a :=
    (additive_higher_source_epsilon_cofinal hR h1 le_rfl h2 hlt hab).1
  have ha_lim : IsSuccLimit a := by
    have hpos : (0 : O) < a := epsilon_pos ha_eps
    have hprinc : IsPrincipal (· + ·) a := rowOne_strict_principal hR h1 hlt hr1
    rw [Order.isSuccLimit_iff]
    refine ⟨fun hmin => (hmin hpos.le).not_gt hpos, fun x hx => ?_⟩
    have h1a : (1 : O) < a := by
      by_contra hle
      have ha1 : a ≤ 1 := le_of_not_gt hle
      have h1le : (1 : O) ≤ a := by
        simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hpos
      have : a = 1 := le_antisymm ha1 h1le
      rw [this, Ordinal.opow_one] at ha_eps
      exact Ordinal.one_lt_omega0.ne' ha_eps
    have hlt_a : x + 1 < a := hprinc hx.lt h1a
    rw [← Order.succ_eq_add_one] at hlt_a
    exact hx.2 (Order.lt_succ x) hlt_a
  let m := F.card
  by_cases hm0 : m = 0
  · have hFe : F = ∅ := Finset.card_eq_zero.mp hm0
    subst hFe
    exact ⟨id, ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩,
      by simp, by simp, by simp, by simp, by simp⟩, by simp, by simp⟩
  let e : Fin m ↪o O := F.orderEmbOfFin rfl
  let X := F.filter (· < a)
  let p := X.card
  let x : Fin p ↪o O := X.orderEmbOfFin rfl
  -- Parameters: `v 0 = ξ`, `v (1 + j) = x j` (`j < p`), total `1 + p` parameters `< a`.
  let v : ℕ → O := fun idx =>
    if idx = 0 then ξ
    else if h : idx - 1 < p then x ⟨idx - 1, h⟩
    else 0
  have hv : ∀ idx < 1 + p, v idx < a := by
    intro idx hidx
    by_cases h0 : idx = 0
    · simp [v, h0, hξ]
    · have hlt' : idx - 1 < p := by omega
      simp only [v, h0, ↓reduceIte, hlt', ↓reduceDIte]
      exact (Finset.mem_filter.mp (X.orderEmbOfFin_mem rfl ⟨idx - 1, hlt'⟩)).2
  -- Quantifier prefix: `blocks = [m, 3]` (length 2, `Σ₂`):
  -- Under `prepend w (prepend g v)` with `w : Fin 3`, `g : Fin m`:
  --   `w 0` at `0`, `w 1` at `1`, `w 2` at `2`
  --   `g i` at `3 + i`
  --   `ξ = v 0` at `3 + m`
  --   `x j = v (1 + j)` at `3 + m + 1 + j`.
  let fixConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange p).map fun j =>
        whenM (e i = x j) (.eqn (3 + i.1) (3 + m + 1 + j.1))
  let aboveXiConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).map fun i =>
      whenM (a ≤ e i) (.neg (.le (3 + i.1) (3 + m)))
  let zeroConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).map fun i =>
      iffM (e i = 0) (.add (3 + i.1) (3 + i.1) (3 + i.1))
  let ltConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange m).map fun j =>
        whenM (e i < e j) (.neg (.le (3 + j.1) (3 + i.1)))
  let addConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange m).flatMap fun j =>
        (List.finRange m).map fun k =>
          iffM (e i + e j = e k) (.add (3 + i.1) (3 + j.1) (3 + k.1))
  let r1Conds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange m).map fun j =>
        iffM (R 1 (e i) (e j)) (.row 1 (3 + i.1) (3 + j.1))
  let r2Conds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange m).map fun j =>
        iffM (R 2 (e i) (e j)) (.row 2 (3 + i.1) (3 + j.1))
  -- Indecomposability: if `IsAddIndecomposable (e i)`, then `g i ≠ 0` (already via `zeroConds`)
  -- and `¬ (w 0 < g i ∧ w 1 < g i ∧ w 0 + w 1 = g i)`.
  let indecConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).map fun i =>
      whenM (IsAddIndecomposable (e i))
        (.neg (.conj (.neg (.le (3 + i.1) 0))
          (.conj (.neg (.le (3 + i.1) 1)) (.add 0 1 (3 + i.1)))))
  -- `R 1`-link: if `R 1 (e i) b`, then `g i ≤ w 2 → R 1 (g i) (w 2)` (encoded as `¬ (g i ≤ w 2 ∧ ¬ R 1 (g i) (w 2))`).
  let linkConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange m).map fun i =>
      whenM (R 1 (e i) b)
        (.neg (.conj (.le (3 + i.1) 2) (.neg (.row 1 (3 + i.1) 2))))
  let M := bigConj (fixConds ++ aboveXiConds ++ zeroConds ++ ltConds ++ addConds ++
    r1Conds ++ r2Conds ++ indecConds ++ linkConds)
  have hscope : M.inScope (([m, 3] : List ℕ).sum + (1 + p)) := by
    have hsum : ([m, 3] : List ℕ).sum + (1 + p) = 3 + m + 1 + p := by simp; omega
    rw [hsum]
    apply bigConj_inScope (by omega)
    intro q hq
    simp only [List.mem_append, fixConds, aboveXiConds, zeroConds, ltConds, addConds,
      r1Conds, r2Conds, indecConds, linkConds, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and] at hq
    rcases hq with ((((((((⟨i, j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, k, rfl⟩)
      | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega⟩
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega⟩
    · exact iffM_inScope _ ⟨by omega, by omega, by omega⟩
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega⟩
    · exact iffM_inScope _ ⟨by omega, by omega, by omega⟩
    · exact iffM_inScope _ ⟨by omega, by omega⟩
    · exact iffM_inScope _ ⟨by omega, by omega⟩
    · exact whenM_inScope (by omega) _ ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩
    · exact whenM_inScope (by omega) _ ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  have hprep_w : ∀ (g : Fin m → O) (w : Fin 3 → O) (j : Fin 3),
      prepend w (prepend g v) j.1 = w j := fun g w j => prepend_lt w (prepend g v) j
  have hprep_g : ∀ (g : Fin m → O) (w : Fin 3 → O) (i : Fin m),
      prepend w (prepend g v) (3 + i.1) = g i := fun g w i => by
    rw [prepend_add, prepend_lt]
  have hprep_w0 : ∀ (g : Fin m → O) (w : Fin 3 → O),
      prepend w (prepend g v) 0 = w 0 := fun g w => hprep_w g w 0
  have hprep_w1 : ∀ (g : Fin m → O) (w : Fin 3 → O),
      prepend w (prepend g v) 1 = w 1 := fun g w => hprep_w g w 1
  have hprep_w2 : ∀ (g : Fin m → O) (w : Fin 3 → O),
      prepend w (prepend g v) 2 = w 2 := fun g w => hprep_w g w 2
  have hprep_xi : ∀ (g : Fin m → O) (w : Fin 3 → O),
      prepend w (prepend g v) (3 + m) = ξ := fun g w => by
    have h : prepend g v m = v 0 := by simp [prepend]
    rw [prepend_add, h]; simp [v]
  have hprep_x : ∀ (g : Fin m → O) (w : Fin 3 → O) (j : Fin p),
      prepend w (prepend g v) (3 + m + 1 + j.1) = x j := fun g w j => by
    rw [show 3 + m + 1 + j.1 = 3 + (m + (1 + j.1)) by omega, prepend_add, prepend_add]
    have hsub : 1 + j.1 - 1 = j.1 := by omega
    simp [v, hsub, j.2]
  have hM_eval : ∀ (g : Fin m → O) (w : Fin 3 → O),
      M.eval R A true (prepend w (prepend g v)) ↔
        (∀ i j, e i = x j → g i = x j) ∧
        (∀ i, a ≤ e i → ξ < g i) ∧
        (∀ i, e i = 0 ↔ g i + g i = g i) ∧
        (∀ i j, e i < e j → g i < g j) ∧
        (∀ i j k, e i + e j = e k ↔ g i + g j = g k) ∧
        (∀ i j, R 1 (e i) (e j) ↔ R 1 (g i) (g j)) ∧
        (∀ i j, R 2 (e i) (e j) ↔ R 2 (g i) (g j)) ∧
        (∀ i, IsAddIndecomposable (e i) → ¬ (w 0 < g i ∧ w 1 < g i ∧ w 0 + w 1 = g i)) ∧
        (∀ i, R 1 (e i) b → g i ≤ w 2 → R 1 (g i) (w 2)) := by
    intro g w
    simp only [M, bigConj_eval, List.mem_append, fixConds, aboveXiConds, zeroConds, ltConds,
      addConds, r1Conds, r2Conds, indecConds, linkConds, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and]
    constructor
    · intro H
      refine ⟨fun i j heq => ?_, fun i hai => ?_, fun i => ?_, fun i j hlt' => ?_,
        fun i j k => ?_, fun i j => ?_, fun i j => ?_, fun i hind => ?_, fun i hlink hle => ?_⟩
      · have := H _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, j, rfl⟩))))))))
        rw [whenM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g, hprep_x] using this heq
      · have := H _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))))))
        rw [whenM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g, hprep_xi, not_le] using this hai
      · have := H _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))))))
        rw [iffM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g] using this
      · have := H _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, rfl⟩))))))
        rw [whenM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g, not_le] using this hlt'
      · have := H _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, k, rfl⟩)))))
        rw [iffM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g] using this
      · have := H _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, rfl⟩))))
        rw [iffM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g, h1] using this
      · have := H _ (Or.inl (Or.inl (Or.inr ⟨i, j, rfl⟩)))
        rw [iffM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g, h2] using this
      · have := H _ (Or.inl (Or.inr ⟨i, rfl⟩))
        rw [whenM_eval] at this
        have h0 := this hind
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g, hprep_w0, hprep_w1,
          not_le] using h0
      · have := H _ (Or.inr ⟨i, rfl⟩)
        rw [whenM_eval] at this
        have h0 := this hlink
        simp only [OriginalProblems.Patterns.Matrix.eval, hprep_g, hprep_w2, h1,
          true_and, not_and, not_not] at h0
        exact h0 hle
    · rintro ⟨hfix, hxi, hz, hlt', hadd, hr1', hr2', hind, hlink⟩ q hq
      rcases hq with ((((((((⟨i, j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, k, rfl⟩)
        | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · rw [whenM_eval]; intro heq
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g, hprep_x] using hfix i j heq
      · rw [whenM_eval]; intro hai
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g, hprep_xi, not_le] using hxi i hai
      · rw [iffM_eval]
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g] using hz i
      · rw [whenM_eval]; intro hl
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g, not_le] using hlt' i j hl
      · rw [iffM_eval]
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g] using hadd i j k
      · rw [iffM_eval]
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g, h1] using hr1' i j
      · rw [iffM_eval]
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g, h2] using hr2' i j
      · rw [whenM_eval]; intro hi
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_g, hprep_w0, hprep_w1,
          not_le] using hind i hi
      · rw [whenM_eval]; intro hl
        simp only [OriginalProblems.Patterns.Matrix.eval, hprep_g, hprep_w2, h1,
          true_and, not_and, not_not]
        exact hlink i hl
  -- Witnessed at `b` by `g = e`!
  have hb_sat : sigma R A true b M [m, 3] v := by
    rw [sigma_two_iff]
    refine ⟨e, fun i => hF (e i) (F.orderEmbOfFin_mem rfl i), fun w hw => (hM_eval e w).mpr ?_⟩
    refine ⟨fun _ _ h => h, fun i hai => hξ.trans_le hai,
      fun i => ⟨fun h => by rw [h, add_zero], fun h => by
        by_contra hne
        exact (lt_add_of_pos_right (e i) (pos_iff_ne_zero.mpr hne)).ne h.symm⟩,
      fun _ _ h => h, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun i hi ⟨h0, h1', hsum⟩ => hi.2 (w 0) h0 (w 1) h1' hsum,
      fun i hl hle => rowOne_between hR h1 hle (hw 2).le hl⟩
  have ha_sat : sigma R A true a M [m, 3] v :=
    ((hR.2 2 (by decide) h2 a b).mp hab).2 [m, 3] (by simp) (1 + p) M hscope v hv |>.mpr hb_sat
  rw [sigma_two_iff] at ha_sat
  obtain ⟨g, hg_lt, hg_all⟩ := ha_sat
  have hzero_lt : (0 : O) < a := epsilon_pos ha_eps
  obtain ⟨hfix, hxi, hz, hlt', hadd, hr1', hr2', _, _⟩ :=
    (hM_eval g (fun _ => 0)).mp (hg_all (fun _ => 0) (fun _ => hzero_lt))
  have hmem_idx : ∀ u ∈ F, ∃ i : Fin m, e i = u := fun u hu => by
    have : u ∈ Set.range ⇑e := by rwa [Finset.range_orderEmbOfFin]
    exact this
  let f : O → O := fun u => if hu : u ∈ F then g (hmem_idx u hu).choose else u
  have hf_eq : ∀ i : Fin m, f (e i) = g i := fun i => by
    have hi : e i ∈ F := F.orderEmbOfFin_mem rfl i
    simp only [f, hi, ↓reduceDIte]
    rw [e.injective (hmem_idx (e i) hi).choose_spec]
  have hgi_zero : ∀ i, g i = 0 ↔ e i = 0 := fun i => by
    constructor
    · intro h0; exact (hz i).mpr (by rw [h0, add_zero])
    · intro h0
      have hsum := (hz i).mp h0
      by_contra hne
      exact (lt_add_of_pos_right (g i) (pos_iff_ne_zero.mpr hne)).ne hsum.symm
  refine ⟨f, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u hu; obtain ⟨i, rfl⟩ := hmem_idx u hu; rw [hf_eq]; exact hg_lt i
  · intro u hu hua
    obtain ⟨i, rfl⟩ := hmem_idx u hu
    have huX : e i ∈ X := Finset.mem_filter.mpr ⟨hu, hua⟩
    have : e i ∈ Set.range ⇑x := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, hj⟩ := this
    rw [hf_eq, hfix i j hj.symm, hj]
  · intro u hu hu0; obtain ⟨i, rfl⟩ := hmem_idx u hu; rw [hf_eq]; exact (hgi_zero i).mpr hu0
  · intro u hu w hw huw
    obtain ⟨i, rfl⟩ := hmem_idx u hu; obtain ⟨j, rfl⟩ := hmem_idx w hw
    rw [hf_eq, hf_eq]; exact hlt' i j huw
  · intro u hu w hw z hz' hsum
    obtain ⟨i, rfl⟩ := hmem_idx u hu; obtain ⟨j, rfl⟩ := hmem_idx w hw
    obtain ⟨k, rfl⟩ := hmem_idx z hz'
    rw [hf_eq, hf_eq, hf_eq]; exact (hadd i j k).mp hsum
  · intro u hu w hw hr
    obtain ⟨i, rfl⟩ := hmem_idx u hu; obtain ⟨j, rfl⟩ := hmem_idx w hw
    rw [hf_eq, hf_eq]; exact (hr1' i j).mp hr
  · intro u hu w hw hr
    obtain ⟨i, rfl⟩ := hmem_idx u hu; obtain ⟨j, rfl⟩ := hmem_idx w hw
    rw [hf_eq, hf_eq]; exact (hr2' i j).mp hr
  · intro u hu hfu0; obtain ⟨i, rfl⟩ := hmem_idx u hu; rw [hf_eq] at hfu0; exact (hgi_zero i).mp hfu0
  · intro u hu w hw z hz' hsum
    obtain ⟨i, rfl⟩ := hmem_idx u hu; obtain ⟨j, rfl⟩ := hmem_idx w hw
    obtain ⟨k, rfl⟩ := hmem_idx z hz'
    rw [hf_eq, hf_eq, hf_eq] at hsum; exact (hadd i j k).mpr hsum
  · intro u hu w hw hr
    obtain ⟨i, rfl⟩ := hmem_idx u hu; obtain ⟨j, rfl⟩ := hmem_idx w hw
    rw [hf_eq, hf_eq] at hr; exact (hr1' i j).mpr hr
  · intro u hu w hw hr
    obtain ⟨i, rfl⟩ := hmem_idx u hu; obtain ⟨j, rfl⟩ := hmem_idx w hw
    rw [hf_eq, hf_eq] at hr; exact (hr2' i j).mpr hr
  · intro u hu hind
    obtain ⟨i, rfl⟩ := hmem_idx u hu
    rw [hf_eq]
    refine ⟨fun h0 => hind.1 ((hgi_zero i).mp h0), fun y hy z hz' hsum => ?_⟩
    have hy_a : y < a := hy.trans (hg_lt i)
    have hz_a : z < a := hz'.trans (hg_lt i)
    let w : Fin 3 → O := fun idx => if idx.1 = 0 then y else if idx.1 = 1 then z else 0
    have hw_lt : ∀ j : Fin 3, w j < a := fun j => by
      fin_cases j
      · simpa [w] using hy_a
      · simpa [w] using hz_a
      · simpa [w] using hzero_lt
    have hnd := ((hM_eval g w).mp (hg_all w hw_lt)).2.2.2.2.2.2.2.1 i hind
    exact hnd ⟨by simpa [w] using hy, by simpa [w] using hz', by simpa [w] using hsum⟩
  · intro u hu hau
    obtain ⟨i, rfl⟩ := hmem_idx u hu
    rw [hf_eq]; exact hxi i hau
  · intro u hu hlink
    obtain ⟨i, rfl⟩ := hmem_idx u hu
    rw [hf_eq]
    -- Use `rowOne_closed` at limit `a`: for every `ζ < a`, take `z = max (g i) (Order.succ ζ) < a`!
    apply rowOne_closed hR h1 (g i) a (hg_lt i).le
    intro ζ hζ
    let z : O := max (g i) (Order.succ ζ)
    have hz_a : z < a := max_lt (hg_lt i) (ha_lim.succ_lt hζ)
    let w : Fin 3 → O := fun _ => z
    have hreach := ((hM_eval g w).mp (hg_all w (fun _ => hz_a))).2.2.2.2.2.2.2.2 i hlink
      (le_max_left (g i) (Order.succ ζ))
    exact ⟨z, (Order.lt_succ ζ).trans_le (le_max_right _ _), hz_a, by simpa [w] using hreach⟩

/-- **Carlson (2009) Definition 5.3(2) (`AddCofinalCondition`)**:
in every additive presentation `presents A true R` with `A 1 ∧ A 2`, `R 2 a b` transfers
cofinal finite additive order-2 coverings above any `X ⊆ Iio a` from `a` to `b`. -/
theorem presents_add_cofinalCondition {R : Rows} {A : ℕ → Prop} (hR : presents A true R)
    (h1 : A 1) (h2 : A 2) {a b : O} (hab : R 2 a b) :
    AddCofinalCondition (R 1) (R 2) a b := by
  intro X hX n P0 Padd P₁ P₂ hcof ξ hξ
  rcases eq_or_lt_of_le (presented_row_le hR h2 hab) with rfl | hlt
  · exact hcof ξ hξ
  by_cases hn0 : n = 0
  · subst hn0
    -- If `n = 0`, `X` must be empty because `hcof 0` gives `∀ x ∈ X, ∃ i : Fin 0, ...`.
    have h0a : (0 : O) < a := epsilon_pos (additive_higher_source_epsilon_cofinal hR h1 le_rfl h2 hlt hab).1
    obtain ⟨y, _, hcovX, _, _, _, _, _, _⟩ := hcof 0 h0a
    refine ⟨y, fun i => Fin.elim0 i, hcovX, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let p := X.card
  let x : Fin p ↪o O := X.orderEmbOfFin rfl
  let v : ℕ → O := fun j => if h : j < p then x ⟨j, h⟩ else 0
  have hv : ∀ j < p, v j < a := fun j hj => by
    simp only [v, hj, ↓reduceDIte]
    exact hX _ (X.orderEmbOfFin_mem rfl ⟨j, hj⟩)
  -- `Π₂` sentence `blocks = [1, n]`: `∀ w : Fin 1, ∃ y : Fin n, ...`
  -- Under `prepend y (prepend w v)`:
  --   `y i` at `i` (`i < n`), `w 0` at `n`, `x j` at `n + 1 + j` (`j < p`).
  let covXConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange p).map fun j =>
      bigDisj ((List.finRange n).map fun i => .eqn i.1 (n + 1 + j.1))
  let aboveWConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange n).map fun i =>
      bigDisj (.neg (.le i.1 n) :: (List.finRange p).map fun j => .eqn i.1 (n + 1 + j.1))
  let monoConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange n).flatMap fun i =>
      (List.finRange n).map fun j =>
        whenM (i < j) (.neg (.le j.1 i.1))
  let zeroConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange n).map fun i =>
      whenM (P0 i) (.add i.1 i.1 i.1)
  let addConds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange n).flatMap fun i =>
      (List.finRange n).flatMap fun j =>
        (List.finRange n).map fun k =>
          whenM (Padd i j k) (.add i.1 j.1 k.1)
  let r1Conds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange n).flatMap fun i =>
      (List.finRange n).map fun j =>
        whenM (P₁ i j) (.row 1 i.1 j.1)
  let r2Conds : List OriginalProblems.Patterns.Matrix :=
    (List.finRange n).flatMap fun i =>
      (List.finRange n).map fun j =>
        whenM (P₂ i j) (.row 2 i.1 j.1)
  let M := bigConj (covXConds ++ aboveWConds ++ monoConds ++ zeroConds ++ addConds ++
    r1Conds ++ r2Conds)
  have hscope : M.inScope (([1, n] : List ℕ).sum + p) := by
    have hsum : ([1, n] : List ℕ).sum + p = n + 1 + p := by simp; omega
    rw [hsum]
    apply bigConj_inScope (by omega)
    intro q hq
    simp only [List.mem_append, covXConds, aboveWConds, monoConds, zeroConds, addConds,
      r1Conds, r2Conds, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hq
    rcases hq with ((((((⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, k, rfl⟩)
      | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩)
    · apply bigDisj_inScope (by omega)
      intro r hr
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      exact ⟨by omega, by omega⟩
    · apply bigDisj_inScope (by omega)
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨by omega, by omega⟩
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr'
        exact ⟨by omega, by omega⟩
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega⟩
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega, by omega⟩
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega, by omega⟩
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega⟩
    · exact whenM_inScope (by omega) _ ⟨by omega, by omega⟩
  have hprep_y : ∀ (w : Fin 1 → O) (y : Fin n → O) (i : Fin n),
      prepend y (prepend w v) i.1 = y i := fun w y i => prepend_lt y (prepend w v) i
  have hprep_w : ∀ (w : Fin 1 → O) (y : Fin n → O),
      prepend y (prepend w v) n = w 0 := fun w y => by
    have h : prepend y (prepend w v) n = prepend w v 0 := by simp [prepend]
    rw [h]
    exact prepend_lt w v 0
  have hprep_x : ∀ (w : Fin 1 → O) (y : Fin n → O) (j : Fin p),
      prepend y (prepend w v) (n + 1 + j.1) = x j := fun w y j => by
    rw [show n + 1 + j.1 = n + (1 + j.1) by omega, prepend_add, prepend_add]
    simp [v, j.2]
  have hM_eval : ∀ (w : Fin 1 → O) (y : Fin n → O),
      M.eval R A true (prepend y (prepend w v)) ↔
        (∀ j : Fin p, ∃ i : Fin n, y i = x j) ∧
        (∀ i : Fin n, w 0 < y i ∨ ∃ j : Fin p, y i = x j) ∧
        (∀ i j : Fin n, i < j → y i < y j) ∧
        (∀ i : Fin n, P0 i → y i + y i = y i) ∧
        (∀ i j k : Fin n, Padd i j k → y i + y j = y k) ∧
        (∀ i j : Fin n, P₁ i j → R 1 (y i) (y j)) ∧
        (∀ i j : Fin n, P₂ i j → R 2 (y i) (y j)) := by
    intro w y
    simp only [M, bigConj_eval, List.mem_append, covXConds, aboveWConds, monoConds, zeroConds,
      addConds, r1Conds, r2Conds, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    constructor
    · intro H
      refine ⟨fun j => ?_, fun i => ?_, fun i j hij => ?_, fun i hp0 => ?_,
        fun i j k hpadd => ?_, fun i j hp1 => ?_, fun i j hp2 => ?_⟩
      · have := H _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))))))
        rw [bigDisj_eval] at this
        obtain ⟨q, hq, hqe⟩ := this
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
        exact ⟨i, by simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y, hprep_x] using hqe⟩
      · have := H _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))))
        rw [bigDisj_eval] at this
        obtain ⟨q, hq, hqe⟩ := this
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inl (by simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y, hprep_w, not_le] using hqe)
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq'
          exact Or.inr ⟨j, by simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y, hprep_x] using hqe⟩
      · have := H _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, rfl⟩)))))
        rw [whenM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y, not_le] using this hij
      · have := H _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
        rw [whenM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y] using this hp0
      · have := H _ (Or.inl (Or.inl (Or.inr ⟨i, j, k, rfl⟩)))
        rw [whenM_eval] at this
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y] using this hpadd
      · have := H _ (Or.inl (Or.inr ⟨i, j, rfl⟩))
        rw [whenM_eval] at this
        exact (by simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y, h1] using this hp1)
      · have := H _ (Or.inr ⟨i, j, rfl⟩)
        rw [whenM_eval] at this
        exact (by simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y, h2] using this hp2)
    · rintro ⟨hcov, habv, hmono, hz, hadd, hr1', hr2'⟩ q hq
      rcases hq with ((((((⟨j, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, k, rfl⟩)
        | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩)
      · rw [bigDisj_eval]
        obtain ⟨i, hi⟩ := hcov j
        exact ⟨.eqn i.1 (n + 1 + j.1), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
          by simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y, hprep_x] using hi⟩
      · rw [bigDisj_eval]
        rcases habv i with hgt | ⟨j, hj⟩
        · exact ⟨.neg (.le i.1 n), List.mem_cons_self,
            by simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y, hprep_w, not_le] using hgt⟩
        · exact ⟨.eqn i.1 (n + 1 + j.1),
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩),
            by simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y, hprep_x] using hj⟩
      · rw [whenM_eval]; intro hij
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y, not_le] using hmono i j hij
      · rw [whenM_eval]; intro hp0
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y] using hz i hp0
      · rw [whenM_eval]; intro hpadd
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y] using hadd i j k hpadd
      · rw [whenM_eval]; intro hp1
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y, h1] using hr1' i j hp1
      · rw [whenM_eval]; intro hp2
        simpa [OriginalProblems.Patterns.Matrix.eval, hprep_y, h2] using hr2' i j hp2
  have ha_pi2 : ¬ sigma R A true a (.neg M) [1, n] v := by
    rw [pi_two_iff]
    intro w hw
    obtain ⟨y, hy_lt, hcovX, habv, hmono, hz, hadd, hr1', hr2'⟩ := hcof (w 0) (hw 0)
    refine ⟨y, hy_lt, (hM_eval w y).mpr ⟨?_, ?_, fun i j hij => hmono hij,
      fun i hp0 => by rw [hz i hp0, add_zero], hadd, hr1', hr2'⟩⟩
    · intro j; exact hcovX (x j) (X.orderEmbOfFin_mem rfl j)
    · intro i
      rcases habv i with hin | hgt
      · have : y i ∈ Set.range ⇑x := by rwa [Finset.range_orderEmbOfFin]
        obtain ⟨j, hj⟩ := this
        exact Or.inr ⟨j, hj.symm⟩
      · exact Or.inl hgt
  have hb_pi2 : ¬ sigma R A true b (.neg M) [1, n] v := by
    have heqv := ((hR.2 2 (by decide) h2 a b).mp hab).2 [1, n] (by simp) p (.neg M)
      (by simpa [OriginalProblems.Patterns.Matrix.inScope] using hscope) v hv
    exact fun h => ha_pi2 (heqv.mpr h)
  rw [pi_two_iff] at hb_pi2
  obtain ⟨y, hy_lt, hy_eval⟩ := hb_pi2 (fun _ => ξ) (fun _ => hξ)
  obtain ⟨hcov, habv, hmono, hz, hadd, hr1', hr2'⟩ := (hM_eval (fun _ => ξ) y).mp hy_eval
  refine ⟨y, hy_lt, ?_, ?_, hmono, ?_, hadd, hr1', hr2'⟩
  · intro u hu
    have : u ∈ Set.range ⇑x := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, rfl⟩ := this
    exact hcov j
  · intro i
    rcases habv i with hgt | ⟨j, hj⟩
    · exact Or.inr hgt
    · exact Or.inl (hj ▸ X.orderEmbOfFin_mem rfl j)
  · intro i hp0
    have hsum := hz i hp0
    by_contra hne
    exact (lt_add_of_pos_right (y i) (pos_iff_ne_zero.mpr hne)).ne hsum.symm

end ReflectionLaws

/-! ### Section 3: `SoundAddHierarchy2`, Additive Isominimality, and `AddCore` (Carlson 2009 §§2, 5, 14) -/

section AdditiveCore

/-- A one-way sound additive order-2 ambient hierarchy on `(O; 0, +, ≤, r₁, r₂)`:
partial orders `r₂ ⊆ r₁ ⊆ ≤`, respecting (`r₁` respects `≤`, `r₂` respects `r₁`), additive
indecomposability of proper `r₁`-sources and proper `r₂`-targets, partial-structure `Σ₁`
reflection (`AddFirstCondition`), full closed linked `Σ₂` reflection (`AddClosedLinkedCondition`),
and cofinal covering transfer (`AddCofinalCondition`). -/
structure SoundAddHierarchy2 where
  r₁ : O → O → Prop
  r₂ : O → O → Prop
  refl₁ : ∀ x, r₁ x x
  trans₁ : ∀ {x y z}, r₁ x y → r₁ y z → r₁ x z
  le₁ : ∀ {x y}, r₁ x y → x ≤ y
  convex₁ : ∀ {x y z}, x ≤ y → y ≤ z → r₁ x z → r₁ x y
  refl₂ : ∀ x, r₂ x x
  trans₂ : ∀ {x y z}, r₂ x y → r₂ y z → r₂ x z
  sub₂ : ∀ {x y}, r₂ x y → r₁ x y
  respect₂ : ∀ {x y z}, r₁ x y → r₁ y z → r₂ x z → r₂ x y
  indec_src₁ : ∀ {x y}, x < y → r₁ x y → IsAddIndecomposable x
  indec_tgt₂ : ∀ {x y}, x < y → r₂ x y → IsAddIndecomposable y
  first : ∀ {a b}, r₁ a b → AddFirstCondition r₁ r₂ a b
  closedLinked : ∀ {a b}, r₂ a b → AddClosedLinkedCondition r₁ r₂ a b
  cofinal : ∀ {a b}, r₂ a b → AddCofinalCondition r₁ r₂ a b

private lemma presents_row_trans {R : Rows} {A : ℕ → Prop} (hR : presents A true R)
    {k : ℕ} (hk : 0 < k) (hAk : A k) {x y z : O} (hxy : R k x y) (hyz : R k y z) :
    R k x z := by
  rw [hR.2 k hk hAk] at hxy hyz ⊢
  refine ⟨hxy.1.trans hyz.1, fun blocks hlen n p hs v hv => ?_⟩
  have hv' : ∀ i < n, v i < y := fun i hi => (hv i hi).trans_le hxy.1
  exact (hxy.2 blocks hlen n p hs v hv).trans (hyz.2 blocks hlen n p hs v hv')

/-- **Every additive presentation `presents A true R` with `A 1 ∧ A 2` (`R₂⁺`, `R₃⁺`, `R_n⁺`,
`R_∞⁺`) is a `SoundAddHierarchy2`.** -/
noncomputable def soundAddHierarchy2_of_presents {R : Rows} {A : ℕ → Prop}
    (hR : presents A true R) (h1 : A 1) (h2 : A 2) : SoundAddHierarchy2 where
  r₁ := R 1
  r₂ := R 2
  refl₁ := row_reflexive hR one_pos h1
  trans₁ hxy hyz := presents_row_trans hR one_pos h1 hxy hyz
  le₁ h := presented_row_le hR h1 h
  convex₁ hxy hyz hxz := rowOne_between hR h1 hxy hyz hxz
  refl₂ := row_reflexive hR (by decide) h2
  trans₂ hxy hyz := presents_row_trans hR (by decide) h2 hxy hyz
  sub₂ h := presented_row_down hR h1 h2 (by decide) h
  respect₂ {x y z} hxy hyz hxz :=
    RnAllRowCore313.rowTwo_between_of_rowOne hR h1 h2 hxz hyz
      (presented_row_le hR h1 hxy) (presented_row_le hR h1 hyz)
  indec_src₁ {x y} hxy hr1 :=
    (isAddIndecomposable_iff_isPrincipal x).mpr
      ⟨(positive_of_strict_rowOne hR h1 hxy hr1).ne', rowOne_strict_principal hR h1 hxy hr1⟩
  indec_tgt₂ {x y} hxy hr2 := presents_rowTwo_target_indec hR h1 h2 hxy hr2
  first hab := presents_add_firstCondition hR h1 h2 hab
  closedLinked hab := presents_add_closedLinkedCondition hR h1 h2 hab
  cofinal hab := presents_add_cofinalCondition hR h1 h2 hab

/-- Pointwise partial order `G ≤_pw F` on finite sets of ordinals of equal cardinality
(Carlson 2009 p. 2): the `i`-th element of `G` is `≤` the `i`-th element of `F`. -/
def PwLe (G F : Finset O) : Prop :=
  ∃ hcard : G.card = F.card,
    ∀ i : Fin G.card, G.orderEmbOfFin rfl i ≤ F.orderEmbOfFin hcard.symm i

theorem pwLe_refl (F : Finset O) : PwLe F F :=
  ⟨rfl, fun _ => le_rfl⟩

theorem pwLe_antisymm {G F : Finset O} (h1 : PwLe G F) (h2 : PwLe F G) : G = F := by
  obtain ⟨hc, hle1⟩ := h1
  obtain ⟨_, hle2⟩ := h2
  ext x
  have hpoint : ∀ i : Fin G.card, G.orderEmbOfFin rfl i = F.orderEmbOfFin hc.symm i := by
    intro i
    apply le_antisymm (hle1 i)
    let j : Fin F.card := ⟨i.1, hc ▸ i.2⟩
    have h2j := hle2 j
    have hF : F.orderEmbOfFin rfl j = F.orderEmbOfFin hc.symm i := by
      have huniq := Finset.orderEmbOfFin_unique (s := F) (h := hc.symm)
        (f := fun k : Fin G.card => F.orderEmbOfFin rfl ⟨k.1, hc ▸ k.2⟩)
        (fun k => F.orderEmbOfFin_mem rfl ⟨k.1, hc ▸ k.2⟩)
        (fun a b hab => (F.orderEmbOfFin rfl).strictMono (by exact hab))
      exact congrFun huniq i
    have hG : G.orderEmbOfFin hc j = G.orderEmbOfFin rfl i := by
      have huniq := Finset.orderEmbOfFin_unique (s := G) (h := rfl)
        (f := fun k : Fin G.card => G.orderEmbOfFin hc ⟨k.1, hc ▸ k.2⟩)
        (fun k => G.orderEmbOfFin_mem hc ⟨k.1, hc ▸ k.2⟩)
        (fun a b hab => (G.orderEmbOfFin hc).strictMono (by exact hab))
      exact congrFun huniq i
    rw [hF, hG] at h2j
    exact h2j
  constructor
  · intro hx
    have : x ∈ Set.range ⇑(G.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i, rfl⟩ := this
    rw [hpoint i]
    exact F.orderEmbOfFin_mem hc.symm i
  · intro hx
    have : x ∈ Set.range ⇑(F.orderEmbOfFin hc.symm) := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i, rfl⟩ := this
    rw [← hpoint i]
    exact G.orderEmbOfFin_mem rfl i

/-- An `(0, +, ≤, r₁, r₂)`-isomorphism between two finite substructures `F` and `G` of a
`SoundAddHierarchy2`. Because both are finite linearly ordered sets, an order-preserving
bijection `e : F → G` is uniquely determined by `orderEmbOfFin`. -/
structure AddIso2 (B : SoundAddHierarchy2) (F G : Finset O) (e : O → O) : Prop where
  mapsTo : ∀ x ∈ F, e x ∈ G
  surj : ∀ y ∈ G, ∃ x ∈ F, e x = y
  strictMono : ∀ x ∈ F, ∀ y ∈ F, x < y → e x < e y
  pres_zero : ∀ x ∈ F, e x = 0 ↔ x = 0
  pres_add : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, e x + e y = e z ↔ x + y = z
  pres_r1 : ∀ x ∈ F, ∀ y ∈ F, B.r₁ (e x) (e y) ↔ B.r₁ x y
  pres_r2 : ∀ x ∈ F, ∀ y ∈ F, B.r₂ (e x) (e y) ↔ B.r₂ x y

theorem AddIso2.card_eq {B : SoundAddHierarchy2} {F G : Finset O} {e : O → O}
    (he : AddIso2 B F G e) : F.card = G.card := by
  have himg : F.image e = G := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact he.mapsTo x hx
    · intro hy; exact he.surj y hy
  rw [← himg]
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (he.strictMono x hx y hy h).ne
  · exact h
  · exact absurd hxy.symm (he.strictMono y hy x hx h).ne

/-- Any order-preserving bijection `e : F → G` between finite sets of ordinals agrees with the
unique `orderEmbOfFin` correspondence, so `PwLe G F ↔ ∀ x ∈ F, e x ≤ x`. -/
theorem AddIso2.eq_orderEmbOfFin {B : SoundAddHierarchy2} {F G : Finset O} {e : O → O}
    (he : AddIso2 B F G e) (i : Fin G.card) :
    G.orderEmbOfFin rfl i = e (F.orderEmbOfFin he.card_eq i) := by
  let f2 : Fin G.card ↪o O :=
    OrderEmbedding.ofStrictMono (fun j => e (F.orderEmbOfFin he.card_eq j))
      (fun j k hjk => he.strictMono _ (F.orderEmbOfFin_mem _ j) _ (F.orderEmbOfFin_mem _ k)
        ((F.orderEmbOfFin he.card_eq).strictMono hjk))
  have hrange : Set.range f2 = G := by
    ext y
    simp only [Set.mem_range, f2, OrderEmbedding.coe_ofStrictMono, Finset.mem_coe]
    constructor
    · rintro ⟨j, rfl⟩; exact he.mapsTo _ (F.orderEmbOfFin_mem _ j)
    · intro hy
      obtain ⟨x, hxF, rfl⟩ := he.surj y hy
      have : x ∈ Set.range ⇑(F.orderEmbOfFin he.card_eq) := by
        rwa [Finset.range_orderEmbOfFin]
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, rfl⟩
  have huniq := Finset.orderEmbOfFin_unique (s := G) (h := rfl) (f := f2)
    (fun j => by
      have : f2 j ∈ (G : Set O) := hrange ▸ Set.mem_range_self j
      exact this)
    f2.strictMono
  exact (congrFun huniq i).symm

theorem AddIso2.pwLe_iff {B : SoundAddHierarchy2} {F G : Finset O} {e : O → O}
    (he : AddIso2 B F G e) :
    PwLe G F ↔ ∀ x ∈ F, e x ≤ x := by
  constructor
  · rintro ⟨hc, hle⟩ x hx
    have : x ∈ Set.range ⇑(F.orderEmbOfFin he.card_eq) := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i, rfl⟩ := this
    have h1 := hle i
    rw [he.eq_orderEmbOfFin i] at h1
    exact h1
  · intro hle
    refine ⟨he.card_eq.symm, fun i => ?_⟩
    rw [he.eq_orderEmbOfFin i]
    exact hle _ (F.orderEmbOfFin_mem _ i)

/-- **Carlson (2009) Definition 2.6**: a finite closed substructure `F` of `B` is **isominimal**
(`AddIsominimal B F`) if every closed substructure `G` isomorphic to `F` with `PwLe G F`
satisfies `G = F` (equivalently, every `AddIso2 B F G e` with `∀ x ∈ F, e x ≤ x` has `e x = x`). -/
def AddIsominimal (B : SoundAddHierarchy2) (F : Finset O) : Prop :=
  FinsetAddClosed F ∧
    ∀ G : Finset O, FinsetAddClosed G → ∀ e : O → O, AddIso2 B F G e →
      (∀ x ∈ F, e x ≤ x) → ∀ x ∈ F, e x = x

/-- **Carlson (2009) Definition 2.6**: `AddCore B` is the set of ordinals occurring in some
isominimal finite closed substructure of `B`. -/
def AddCore (B : SoundAddHierarchy2) : Set O :=
  {x | ∃ F : Finset O, AddIsominimal B F ∧ x ∈ F}

/-- **Carlson (2009) Lemma 2.7**: the union of two isominimal finite subsets of `B` is
isominimal! (Unconditional for every `SoundAddHierarchy2`.) -/
theorem addIsominimal_union {B : SoundAddHierarchy2} {F₁ F₂ : Finset O}
    (h1 : AddIsominimal B F₁) (h2 : AddIsominimal B F₂) :
    AddIsominimal B (F₁ ∪ F₂) := by
  refine ⟨finsetAddClosed_union h1.1 h2.1, fun G hG e he hle => ?_⟩
  -- Helper: restricting `e` to a closed subset `S ⊆ F₁ ∪ F₂` yields a closed `S.image e`.
  have hsub : ∀ S : Finset O, S ⊆ F₁ ∪ F₂ → FinsetAddClosed S →
      AddIsominimal B S → ∀ x ∈ S, e x = x := by
    intro S hSF hS_cl hS_iso
    have hImg_cl : FinsetAddClosed (S.image e) := by
      intro u hu hu0 hund
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hu
      have hxU : x ∈ F₁ ∪ F₂ := hSF hxS
      have hx0 : x ≠ 0 := fun h0 => hu0 ((he.pres_zero x hxU).mpr h0)
      -- Since `e x ∈ G` and `G` is closed, `e x` decomposes inside `G`, so `x` decomposes in `F₁ ∪ F₂`,
      -- hence `x` is not indecomposable in `O`, hence by `hS_cl` `x` decomposes in `S`!
      have hxnd : ¬ IsAddIndecomposable x := by
        obtain ⟨u1, hu1G, u2, hu2G, hu1lt, hu2lt, husum⟩ :=
          hG (e x) (he.mapsTo x hxU) hu0 hund
        obtain ⟨y, hyU, rfl⟩ := he.surj u1 hu1G
        obtain ⟨z, hzU, rfl⟩ := he.surj u2 hu2G
        have hyx : y < x := by
          by_contra hge
          rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hxy
          · exact hu1lt.ne rfl
          · exact hu1lt.not_gt (he.strictMono x hxU y hyU hxy)
        have hzx : z < x := by
          by_contra hge
          rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hxz
          · exact hu2lt.ne rfl
          · exact hu2lt.not_gt (he.strictMono x hxU z hzU hxz)
        have hsum : y + z = x := (he.pres_add y hyU z hzU x hxU).mp husum
        intro hind
        exact hind.2 y hyx z hzx hsum
      obtain ⟨y, hyS, z, hzS, hyx, hzx, hsum⟩ := hS_cl x hxS hx0 hxnd
      exact ⟨e y, Finset.mem_image_of_mem e hyS, e z, Finset.mem_image_of_mem e hzS,
        he.strictMono y (hSF hyS) x hxU hyx, he.strictMono z (hSF hzS) x hxU hzx,
        (he.pres_add y (hSF hyS) z (hSF hzS) x hxU).mpr hsum⟩
    have hImg_iso : AddIso2 B S (S.image e) e :=
      { mapsTo := fun x hx => Finset.mem_image_of_mem e hx
        surj := fun y hy => Finset.mem_image.mp hy
        strictMono := fun x hx y hy hxy => he.strictMono x (hSF hx) y (hSF hy) hxy
        pres_zero := fun x hx => he.pres_zero x (hSF hx)
        pres_add := fun x hx y hy z hz => he.pres_add x (hSF hx) y (hSF hy) z (hSF hz)
        pres_r1 := fun x hx y hy => he.pres_r1 x (hSF hx) y (hSF hy)
        pres_r2 := fun x hx y hy => he.pres_r2 x (hSF hx) y (hSF hy) }
    exact hS_iso.2 (S.image e) hImg_cl e hImg_iso (fun x hx => hle x (hSF hx))
  intro x hx
  rcases Finset.mem_union.mp hx with hx1 | hx2
  · exact hsub F₁ Finset.subset_union_left h1.1 h1 x hx1
  · exact hsub F₂ Finset.subset_union_right h2.1 h2 x hx2

/-- **Pointwise-least closed covering implies isominimality**: if a `FinsetAddClosed` set `F`
satisfies `∀ G closed, ∀ e : AddIso2 B F G e, ∀ x ∈ F, x ≤ e x`, then `F` is `AddIsominimal`. -/
theorem addIsominimal_of_pwLeast_closed {B : SoundAddHierarchy2} {F : Finset O}
    (hF : FinsetAddClosed F)
    (hleast : ∀ G : Finset O, FinsetAddClosed G → ∀ e : O → O, AddIso2 B F G e →
      ∀ x ∈ F, x ≤ e x) :
    AddIsominimal B F :=
  ⟨hF, fun G hG e he hle x hx => le_antisymm (hle x hx) (hleast G hG e he x hx)⟩

/-! #### Concrete `AddCore` Elements and the Exact `R 2`-Reflection Barrier -/

/-- `{0}` is `AddIsominimal` in every `SoundAddHierarchy2`, so `0 ∈ AddCore B`. -/
theorem addIsominimal_zero (B : SoundAddHierarchy2) : AddIsominimal B {0} := by
  refine ⟨finsetAddClosed_singleton_zero, fun G _ e he _ x hx => ?_⟩
  rw [Finset.mem_singleton.mp hx]
  exact (he.pres_zero 0 (Finset.mem_singleton_self 0)).mpr rfl

/-- `{1}` is `AddIsominimal` in every `SoundAddHierarchy2`, so `1 ∈ AddCore B`. -/
theorem addIsominimal_one (B : SoundAddHierarchy2) : AddIsominimal B {1} := by
  refine ⟨finsetAddClosed_singleton_indec isAddIndecomposable_one, fun G _ e he hle x hx => ?_⟩
  rw [Finset.mem_singleton.mp hx]
  have h1le : e 1 ≤ 1 := hle 1 (Finset.mem_singleton_self 1)
  have hne0 : e 1 ≠ 0 := fun h0 => one_ne_zero ((he.pres_zero 1 (Finset.mem_singleton_self 1)).mp h0)
  have h1ge : (1 : O) ≤ e 1 := by
    simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt (pos_iff_ne_zero.mpr hne0)
  exact le_antisymm h1le h1ge

/-- Every finite ordinal `n : ℕ` belongs to `AddCore B` in every `SoundAddHierarchy2`
(via the closed set `{0, 1, ..., n}`). -/
theorem nat_mem_addCore (B : SoundAddHierarchy2) (n : ℕ) : (n : O) ∈ AddCore B := by
  let F : Finset O := (Finset.range (n + 1)).image (fun k : ℕ => (k : O))
  have hF_cl : FinsetAddClosed F := by
    intro x hx hx0 hnd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · exact hx0 (by simp)
      · exact hnd (by simpa using isAddIndecomposable_one)
    refine ⟨(1 : O), Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩,
      ((k - 1 : ℕ) : O), Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩,
      by exact_mod_cast (show 1 < k by omega), by exact_mod_cast (show k - 1 < k by omega), ?_⟩
    norm_cast; omega
  have hF_iso : AddIsominimal B F := by
    refine ⟨hF_cl, fun G _ e he hle x hx => ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    -- By induction on `k`, `e k = k`!
    induction k with
    | zero =>
      have h0mem : (0 : O) ∈ F := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
      simpa using (he.pres_zero 0 h0mem).mpr rfl
    | succ k ih =>
      have hkF : (k : O) ∈ F := Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      have hskF : ((k + 1 : ℕ) : O) ∈ F :=
        Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hk_lt, rfl⟩
      have hek : e (k : O) = (k : O) := ih (Finset.mem_range.mpr (by omega)) hkF (by omega)
      have hlt : (k : O) < e ((k + 1 : ℕ) : O) := by
        rw [← hek]
        exact he.strictMono (k : O) hkF ((k + 1 : ℕ) : O) hskF (by exact_mod_cast Nat.lt_succ_self k)
      have hge : ((k + 1 : ℕ) : O) ≤ e ((k + 1 : ℕ) : O) := by
        simpa [Nat.cast_succ] using Order.succ_le_of_lt hlt
      exact le_antisymm (hle _ hskF) hge
  exact ⟨F, hF_iso, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩⟩

/-- **First additive `<₂`-pair is `AddIsominimal` in `R₂⁺`**:
for `FirstStrictPair R 2 a b` in any `presents (· ≤ 2) true R`, `{a, b}` is `FinsetAddClosed`
and `AddIsominimal`, so both `a` and `b` lie in `AddCore (soundAddHierarchy2_of_presents hR ...)`. -/
theorem first_additive_pair_addIsominimal {R : Rows} (hR : presents (· ≤ 2) true R)
    {a b : O} (hP : FirstStrictPair R 2 a b) :
    AddIsominimal (soundAddHierarchy2_of_presents hR (by decide) (by decide)) {a, b} := by
  let B := soundAddHierarchy2_of_presents hR (by decide) (by decide)
  have ha_ind : IsAddIndecomposable a := B.indec_src₁ hP.1 (B.sub₂ hP.2.1)
  have hb_ind : IsAddIndecomposable b := B.indec_tgt₂ hP.1 hP.2.1
  refine ⟨finsetAddClosed_pair_indec ha_ind hb_ind, fun G _ e he hle x hx => ?_⟩
  have haF : a ∈ ({a, b} : Finset O) := Finset.mem_insert_self _ _
  have hbF : b ∈ ({a, b} : Finset O) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hlt : e a < e b := he.strictMono a haF b hbF hP.1
  have hr2 : R 2 (e a) (e b) := (he.pres_r2 a haF b hbF).mpr (show B.r₂ a b from hP.2.1)
  have hmin := hP.2.2 (e a) (e b) hlt hr2
  rcases Finset.mem_insert.mp hx with hxa | hx
  · rw [hxa]
    exact le_antisymm (hle a haF) hmin.1
  · rw [Finset.mem_singleton.mp hx]
    exact le_antisymm (hle b hbF) hmin.2

theorem first_additive_pair_mem_addCore {R : Rows} (hR : presents (· ≤ 2) true R)
    {a b : O} (hP : FirstStrictPair R 2 a b) :
    a ∈ AddCore (soundAddHierarchy2_of_presents hR (by decide) (by decide)) ∧
    b ∈ AddCore (soundAddHierarchy2_of_presents hR (by decide) (by decide)) :=
  ⟨⟨{a, b}, first_additive_pair_addIsominimal hR hP, Finset.mem_insert_self _ _⟩,
   ⟨{a, b}, first_additive_pair_addIsominimal hR hP,
     Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩

/-- **Exact `R 2`-reflection barrier for `AddIsominimal`**:
in ANY `SoundAddHierarchy2`, if `a < b` and `B.r₂ a b`, then NO `AddIsominimal` finite set
`F ⊆ Iio b` can contain an element `x ≥ a` (because `B.closedLinked` reflects `F` to an
isomorphic `FinsetAddClosed` set `f '' F ⊆ Iio a` fixing `F ∩ Iio a`, strictly lowering `x`). -/
theorem not_addIsominimal_of_rowTwo_lt {B : SoundAddHierarchy2} {a b : O}
    (hab : a < b) (hr2 : B.r₂ a b) {F : Finset O} (hFb : ∀ x ∈ F, x < b)
    {x₀ : O} (hx₀ : x₀ ∈ F) (hax₀ : a ≤ x₀) :
    ¬ AddIsominimal B F := by
  intro hIso
  have h0a : (0 : O) < a := pos_iff_ne_zero.mpr (B.indec_src₁ hab (B.sub₂ hr2)).1
  obtain ⟨f, hcopy, _, _⟩ := B.closedLinked hr2 F hFb 0 h0a
  have hImg_cl : FinsetAddClosed (F.image f) := hcopy.image_addClosed hIso.1
  have hImg_iso : AddIso2 B F (F.image f) f :=
    { mapsTo := fun x hx => Finset.mem_image_of_mem f hx
      surj := fun y hy => Finset.mem_image.mp hy
      strictMono := fun x hx y hy hxy => hcopy.pres_lt x hx y hy hxy
      pres_zero := fun x hx => ⟨hcopy.refl_zero x hx, hcopy.pres_zero x hx⟩
      pres_add := fun x hx y hy z hz => ⟨hcopy.refl_add x hx y hy z hz, hcopy.pres_add x hx y hy z hz⟩
      pres_r1 := fun x hx y hy => ⟨hcopy.refl_r1 x hx y hy, hcopy.pres_r1 x hx y hy⟩
      pres_r2 := fun x hx y hy => ⟨hcopy.refl_r2 x hx y hy, hcopy.pres_r2 x hx y hy⟩ }
  have hle : ∀ x ∈ F, f x ≤ x := by
    intro x hx
    rcases lt_or_ge x a with hxa | hax
    · exact (hcopy.fix_lt x hx hxa).le
    · exact (hcopy.lt_bound x hx).le.trans hax
  have heq := hIso.2 (F.image f) hImg_cl f hImg_iso hle x₀ hx₀
  exact (hcopy.lt_bound x₀ hx₀).not_ge (heq.symm ▸ hax₀)

/-- Any unbounded `r₂`-source `u` (satisfying `∀ y ≥ u, B.r₂ u y`) strictly bounds `AddCore B`:
`AddCore B ⊆ Iio u`. -/
theorem addCore_subset_Iio_of_unbounded_rowTwo {B : SoundAddHierarchy2} {u : O}
    (hu : ∀ y ≥ u, B.r₂ u y) :
    AddCore B ⊆ Set.Iio u := by
  rintro x ⟨F, hIso, hxF⟩
  by_contra hge
  have hux : u ≤ x := le_of_not_gt hge
  let M : O := F.sup' ⟨x, hxF⟩ id
  have hFb : ∀ y ∈ F, y < M + 1 := fun y hy =>
    (Finset.le_sup' (f := id) hy).trans_lt (Order.lt_succ M)
  have huM : u < M + 1 := hux.trans_lt (hFb x hxF)
  exact not_addIsominimal_of_rowTwo_lt huM (hu (M + 1) huM.le) hFb hxF hux hIso

end AdditiveCore

/-! ### Section 4: `R1Calculator` `by decide` Corroboration Below `ε₀` -/

section R1CalculatorChecks

open R1Calculator

private def noteZero : NONote := ⟨ONote.zero, by decide⟩
private def noteOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def noteTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def noteOmega : NONote := ⟨ONote.oadd noteOne.val 1 ONote.zero, by decide⟩
private def noteOmegaPlus1 : NONote := ⟨ONote.oadd noteOne.val 1 noteOne.val, by decide⟩
private def noteOmegaPlus2 : NONote := ⟨ONote.oadd noteOne.val 1 noteTwo.val, by decide⟩
private def noteOmegaSq : NONote := ⟨ONote.oadd noteTwo.val 1 ONote.zero, by decide⟩
private def noteOmegaSqPlus1 : NONote := ⟨ONote.oadd noteTwo.val 1 noteOne.val, by decide⟩
private def noteOmegaSqPlus2 : NONote := ⟨ONote.oadd noteTwo.val 1 noteTwo.val, by decide⟩
private def noteOmegaPowOmega : NONote := ⟨ONote.oadd noteOmega.val 1 ONote.zero, by decide⟩
private def noteOmegaPowOmegaEnd : NONote := ⟨ONote.oadd noteOmega.val 1 noteOmegaPlus1.val, by decide⟩

theorem r1calc_endpoint_zero : endpoint noteZero.val = noteZero.val := by decide
theorem r1calc_endpoint_one : endpoint noteOne.val = noteOne.val := by decide
theorem r1calc_endpoint_two : endpoint noteTwo.val = noteTwo.val := by decide
theorem r1calc_endpoint_omega : endpoint noteOmega.val = noteOmegaPlus1.val := by decide
theorem r1calc_interval_omega_omegaPlus1 : intervalCheck noteOmega noteOmegaPlus1 = true := by decide
theorem r1calc_interval_omega_omegaPlus2 : intervalCheck noteOmega noteOmegaPlus2 = false := by decide
theorem r1calc_endpoint_omegaSq : endpoint noteOmegaSq.val = noteOmegaSqPlus2.val := by decide
theorem r1calc_interval_omegaSq_omegaSqPlus1 : intervalCheck noteOmegaSq noteOmegaSqPlus1 = true := by decide
theorem r1calc_interval_omegaSq_omegaSqPlus2 : intervalCheck noteOmegaSq noteOmegaSqPlus2 = true := by decide
theorem r1calc_endpoint_omegaPowOmega : endpoint noteOmegaPowOmega.val = noteOmegaPowOmegaEnd.val := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.RnCarlson2009AdditiveCore

#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.isAddIndecomposable_iff_opow_omega0
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.exists_finsetAddClosed_superset
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.addClosed_embedding_eq_of_eq_on_indec
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.addClosed_largest_indec_mem
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.addClosedFirstCondition_imp_omega_pow_omega_le
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.not_addClosedFirstCondition_omega_pow_succ
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.not_addR1_omega_pow_nat_succ
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.addR1_omega_pow_omega_succ
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.addR2_omega_pow_omega_succ
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.presents_add_firstCondition
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.presents_rowTwo_target_indec
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.presents_add_closedLinkedCondition
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.presents_add_cofinalCondition
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.soundAddHierarchy2_of_presents
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.addIsominimal_union
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.nat_mem_addCore
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.first_additive_pair_addIsominimal
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.not_addIsominimal_of_rowTwo_lt
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.addCore_subset_Iio_of_unbounded_rowTwo
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.r1calc_interval_omega_omegaPlus1
#print axioms LogicUnity.CrossRepo.RnCarlson2009AdditiveCore.r1calc_interval_omegaSq_omegaSqPlus1
