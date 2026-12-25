import LogicUnity.CrossRepo.GeminiTrackAExactTransfer

/-!
# Track A (Row 20, `Limit.Exact`): Unconditional All-`i` `Inv` Band-Exclusion, Multi-Band Telescoping, and Critical-Point Dichotomy

Proves general, unconditional algebraic laws for the invariance subalgebra
`Inv z i := { f : D.A | D.app (uWord D z i) f = D.app (uWord D z (i + 1)) f }`
in **any** `EmbeddingAlgebra.{0, w} ℕ` `D` with generator `z : D.A` (no `Leveled` hypothesis),
with immediate corollaries for `initial H` (`root H`):

1. **Exact Sign Preservation (`inv_step_lt_iff`, `inv_step_gt_iff`, `inv_step_eq_iff`)**:
   Every `f ∈ Inv z i` preserves not only `Care z · i` (`≠`), but the exact ordering (`<`, `>`, `=`)
   between `step z i` and `step z (i + 1)`.
2. **Universal Critical-Point Obstructions (`not_mem_inv_of_care_crit`, `not_mem_inv_of_crit_in_band`)**:
   For every `f : D.A` and `i : ℕ`, `Care z (D.crit f) i → f ∉ Inv z i`; in particular,
   no `f` with `kappa D z i ≤ D.crit f < kappa D z (i + 1)` can lie in `Inv z i`.
3. **Unconditional All-`i` Band-Exclusion (`rangeU_band_exclusion`, `inv_band_exclusion`,
   `inv_boundedBelow_band`)**:
   For every `i : ℕ`, every `f ∈ Inv z i` (not merely `f ∈ RangeU z i`), and every `m : ℕ`,
   if `D.act f m < kappa D z (i + 1)` and `D.act f m ≠ m`, then
   `m < kappa D z i ∧ D.act f m < kappa D z i`.
   In particular, `BoundedBelow D (kappa D z i - 1) (kappa D z (i + 1)) f` holds for every
   `i : ℕ` and every `f ∈ Inv z i`.
4. **Sharp Critical-Point & Band Dichotomies (`inv_crit_dichotomy`, `inv_act_in_band_dichotomy`)**:
   For every `f ∈ Inv z i`, either `kappa D z (i + 1) ≤ D.crit f` (fixing every `m < kappa D z (i + 1)`),
   or `D.crit f < kappa D z i ∧ kappa D z (i + 1) ≤ D.act f (kappa D z i - 1)` (jumping straight
   over the entire band `[kappa D z i, kappa D z (i + 1))`).
5. **Multi-Band Telescoping (`inv_multi_band_exclusion`, `inv_multi_crit_dichotomy`,
   `inv_prefix_crit_ge_kappa`, `iterU_multi_band_exclusion`)**:
   Any `f ∈ ⋂_{j ∈ [i, i + k)} Inv z j` (in particular `iterU z i k c`) has no non-trivial image
   in `[kappa D z i, kappa D z (i + k))`; for `i = 0`, `f ∈ ⋂_{j < k} Inv z j` forces
   `kappa D z k ≤ D.crit f`.
6. **Row 20 Corollaries in `initial H` (`inv_comp_mem`, `inv_3_boundedBelow_3`,
   `no_inv_transfer_in_band`)**:
   `Inv (root H) i` is closed under `(ops H).comp`, every `f ∈ Inv (root H) 3` satisfies
   `BoundedBelow (initial H) 3 (kappa (initial H) (root H) 4) f` (upgrading `RangeU 3` to all of
   `Inv 3`), and for every `i : ℕ`, no `f ∈ Inv (root H) i` transfers any `m < n` into `[κ_i, κ_{i+1})`.
-/

namespace LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeAbstractTables
open RealizeQiUniversality RealizeLaverLists
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.CrossRepo.GeminiTrackALimitExact2
open LogicUnity.CrossRepo.GeminiTrackAExactTransfer

section General

universe w
variable {D : EmbeddingAlgebra.{0, w} ℕ} (z : D.A)

/-! ### 1. Basic helpers on `EmbeddingAlgebra ℕ` and `uWord` -/

private theorem step_kappa_self (i : ℕ) :
    step z i (kappa D z i) = kappa D z (i + 1) := by
  rw [base z i i, skipAt, if_neg (Nat.lt_irrefl i)]

private theorem act_gt_of_crit_le (c : D.A) {x : ℕ} (hx : D.crit c ≤ x) :
    x < D.act c x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction d with
  | zero => simpa using D.crit_lt c
  | succ d ih =>
    have hst := D.act_strictMono c (Nat.lt_succ_self (D.crit c + d))
    rw [Nat.add_succ]
    omega

/-! ### 2. Exact sign preservation and critical-point obstructions -/

/-- Every `f ∈ Inv z i` preserves the exact `<` relation between `step z i` and `step z (i + 1)`. -/
theorem inv_step_lt_iff {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) (m : ℕ) :
    step z i (D.act f m) < step z (i + 1) (D.act f m) ↔ step z i m < step z (i + 1) m := by
  have h1 : step z i (D.act f m) = D.act (D.app (uWord D z (i + 1)) f) (step z i m) := by
    unfold step
    rw [← D.act_app, hf]
  have h2 : step z (i + 1) (D.act f m) = D.act (D.app (uWord D z (i + 1)) f) (step z (i + 1) m) := by
    unfold step
    rw [← D.act_app]
  rw [h1, h2]
  exact (D.act_strictMono _).lt_iff_lt

/-- Every `f ∈ Inv z i` preserves the exact `>` relation between `step z i` and `step z (i + 1)`. -/
theorem inv_step_gt_iff {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) (m : ℕ) :
    step z (i + 1) (D.act f m) < step z i (D.act f m) ↔ step z (i + 1) m < step z i m := by
  have h1 : step z i (D.act f m) = D.act (D.app (uWord D z (i + 1)) f) (step z i m) := by
    unfold step
    rw [← D.act_app, hf]
  have h2 : step z (i + 1) (D.act f m) = D.act (D.app (uWord D z (i + 1)) f) (step z (i + 1) m) := by
    unfold step
    rw [← D.act_app]
  rw [h1, h2]
  exact (D.act_strictMono _).lt_iff_lt

/-- Every `f ∈ Inv z i` preserves equality `step z i = step z (i + 1)`. -/
theorem inv_step_eq_iff {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) (m : ℕ) :
    step z i (D.act f m) = step z (i + 1) (D.act f m) ↔ step z i m = step z (i + 1) m := by
  have h := care_of_mem_inv z hf m
  unfold Care at h
  exact not_iff_not.mp h

/-- Universal critical-point obstruction: if `Care z (D.crit f) i`, then `f ∉ Inv z i`. -/
theorem not_mem_inv_of_care_crit {i : ℕ} {f : D.A} (hc : Care z (D.crit f) i) :
    f ∉ Inv z i := by
  intro hf
  have hcrit : D.crit (D.app (uWord D z i) f) = D.crit (D.app (uWord D z (i + 1)) f) :=
    congrArg D.crit hf
  rw [D.crit_app, D.crit_app] at hcrit
  exact hc hcrit

/-- Every point `n` in the band `[κ_i, κ_{i+1})` satisfies the strict inequality
`step z (i + 1) n < step z i n`. -/
theorem step_succ_lt_step_in_band {i n : ℕ} (hlo : kappa D z i ≤ n)
    (hhi : n < kappa D z (i + 1)) :
    step z (i + 1) n < step z i n := by
  have hfix : step z (i + 1) n = n := fixed z hhi
  have hge : kappa D z (i + 1) ≤ step z i n := by
    rw [← step_kappa_self z i]
    exact (D.act_strictMono (uWord D z i)).monotone hlo
  omega

/-- No element `f : D.A` whose critical point lies in `[κ_i, κ_{i+1})` belongs to `Inv z i`. -/
theorem not_mem_inv_of_crit_in_band {i : ℕ} {f : D.A}
    (hlo : kappa D z i ≤ D.crit f) (hhi : D.crit f < kappa D z (i + 1)) :
    f ∉ Inv z i :=
  not_mem_inv_of_care_crit z (ne_of_gt (step_succ_lt_step_in_band z hlo hhi))

/-! ### 3. Unconditional all-`i` band-exclusion for `RangeU z i` and `Inv z i` -/

/-- **Universal `RangeU` Band-Exclusion**: for every `i : ℕ`, `f ∈ RangeU z i`, and `m : ℕ`,
if `D.act f m < κ_{i+1}` and `D.act f m ≠ m`, then `m < κ_i` and `D.act f m < κ_i`. -/
theorem rangeU_band_exclusion {i : ℕ} {f : D.A} (hf : f ∈ RangeU z i) {m : ℕ}
    (hlt : D.act f m < kappa D z (i + 1)) (hne : D.act f m ≠ m) :
    m < kappa D z i ∧ D.act f m < kappa D z i := by
  rcases hf with ⟨c, rfl⟩
  by_cases hcrit : kappa D z i ≤ D.crit c
  · have hcf : kappa D z (i + 1) ≤ D.crit (D.app (uWord D z i) c) := by
      rw [D.crit_app]
      change kappa D z (i + 1) ≤ step z i (D.crit c)
      rw [← step_kappa_self z i]
      exact (D.act_strictMono (uWord D z i)).monotone hcrit
    have hm : m < D.crit (D.app (uWord D z i) c) :=
      lt_of_le_of_lt ((D.act_strictMono _).id_le m) (lt_of_lt_of_le hlt hcf)
    exact absurd (D.crit_fix _ m hm) hne
  · have hcrit_lt : D.crit c < kappa D z i := Nat.lt_of_not_ge hcrit
    have hki_pos : 0 < kappa D z i := Nat.lt_of_le_of_lt (Nat.zero_le _) hcrit_lt
    have hpred_lt : kappa D z i - 1 < kappa D z i := by omega
    have hact_pred : kappa D z i ≤ D.act c (kappa D z i - 1) := by
      have hgt := act_gt_of_crit_le c (show D.crit c ≤ kappa D z i - 1 by omega)
      omega
    have hf_pred : kappa D z (i + 1) ≤ D.act (D.app (uWord D z i) c) (kappa D z i - 1) := by
      have hfix_pred : step z i (kappa D z i - 1) = kappa D z i - 1 := fixed z hpred_lt
      have happ := D.act_app (uWord D z i) c (kappa D z i - 1)
      change D.act (D.app (uWord D z i) c) (step z i (kappa D z i - 1)) =
        step z i (D.act c (kappa D z i - 1)) at happ
      rw [hfix_pred] at happ
      rw [happ, ← step_kappa_self z i]
      exact (D.act_strictMono (uWord D z i)).monotone hact_pred
    have hm_lt_pred : m < kappa D z i - 1 := by
      by_contra hge
      have hle := (D.act_strictMono (D.app (uWord D z i) c)).monotone (Nat.le_of_not_lt hge)
      omega
    have hm_lt : m < kappa D z i := by omega
    have happ_m : D.act (D.app (uWord D z i) c) m = step z i (D.act c m) := by
      have hfix_m : step z i m = m := fixed z hm_lt
      have happ := D.act_app (uWord D z i) c m
      change D.act (D.app (uWord D z i) c) (step z i m) = step z i (D.act c m) at happ
      rwa [hfix_m] at happ
    have hcm_lt : D.act c m < kappa D z i := by
      by_contra hge
      have hle : kappa D z (i + 1) ≤ step z i (D.act c m) := by
        rw [← step_kappa_self z i]
        exact (D.act_strictMono (uWord D z i)).monotone (Nat.le_of_not_lt hge)
      rw [happ_m] at hlt
      omega
    refine ⟨hm_lt, ?_⟩
    rw [happ_m, fixed z hcm_lt]
    exact hcm_lt

/-- On `m < κ_{i+1}`, left-applying `u_i` to `f ∈ Inv z i` yields `step z (i + 1) (D.act f m)`. -/
theorem inv_act_uWord_app_of_lt {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) {m : ℕ}
    (hm : m < kappa D z (i + 1)) :
    D.act (D.app (uWord D z i) f) m = step z (i + 1) (D.act f m) := by
  rw [hf]
  have hfix : step z (i + 1) m = m := fixed z hm
  have happ := D.act_app (uWord D z (i + 1)) f m
  change D.act (D.app (uWord D z (i + 1)) f) (step z (i + 1) m) =
    step z (i + 1) (D.act f m) at happ
  rwa [hfix] at happ

/-- Whenever `f ∈ Inv z i` and `D.act f m < κ_{i+1}`, `u_i · f` agrees with `f` at `m`. -/
theorem inv_act_uWord_app_eq_self {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) {m : ℕ}
    (hlt : D.act f m < kappa D z (i + 1)) :
    D.act (D.app (uWord D z i) f) m = D.act f m := by
  have hm : m < kappa D z (i + 1) :=
    lt_of_le_of_lt ((D.act_strictMono f).id_le m) hlt
  rw [inv_act_uWord_app_of_lt z hf hm, fixed z hlt]

/-- **Universal `Inv` Band-Exclusion**: for every `i : ℕ`, every `f ∈ Inv z i`, and every `m : ℕ`,
if `D.act f m < κ_{i+1}` and `D.act f m ≠ m`, then `m < κ_i` and `D.act f m < κ_i`. -/
theorem inv_band_exclusion {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) {m : ℕ}
    (hlt : D.act f m < kappa D z (i + 1)) (hne : D.act f m ≠ m) :
    m < kappa D z i ∧ D.act f m < kappa D z i := by
  have heq := inv_act_uWord_app_eq_self z hf hlt
  have hmem : D.app (uWord D z i) f ∈ RangeU z i := ⟨f, rfl⟩
  have hres := rangeU_band_exclusion z hmem (heq.symm ▸ hlt) (heq.symm ▸ hne)
  rwa [heq] at hres

/-- Every `f ∈ Inv z i` satisfies `BoundedBelow D (κ_i - 1) κ_{i+1} f`. -/
theorem inv_boundedBelow_band {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) :
    BoundedBelow D (kappa D z i - 1) (kappa D z (i + 1)) f := by
  intro m hlt hne
  have h := (inv_band_exclusion z hf hlt hne).2
  omega

/-- Corollary: no `f ∈ Inv z i` maps any `m < n` to `n ∈ [κ_i, κ_{i+1})`. -/
theorem no_inv_image_in_band {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) {m n : ℕ}
    (hact : D.act f m = n) (hmn : m < n) (hn : n < kappa D z (i + 1)) :
    n < kappa D z i :=
  (inv_band_exclusion z hf (hact.symm ▸ hn) (by omega)).2 |> fun h => hact ▸ h

/-! ### 4. Sharp critical-point and band dichotomies for `Inv z i` -/

/-- **Sharp Critical-Point Dichotomy for `Inv z i`**:
every `f ∈ Inv z i` either fixes all of `[0, κ_{i+1})` (`κ_{i+1} ≤ D.crit f`), or has
`D.crit f < κ_i` and jumps directly from `κ_i - 1` across the entire band to `≥ κ_{i+1}`. -/
theorem inv_crit_dichotomy {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) :
    kappa D z (i + 1) ≤ D.crit f ∨
      (D.crit f < kappa D z i ∧ kappa D z (i + 1) ≤ D.act f (kappa D z i - 1)) := by
  by_cases hhi : kappa D z (i + 1) ≤ D.crit f
  · exact Or.inl hhi
  · have hlt_succ : D.crit f < kappa D z (i + 1) := Nat.lt_of_not_ge hhi
    have hlt_i : D.crit f < kappa D z i := by
      by_contra hge
      exact not_mem_inv_of_crit_in_band z (Nat.le_of_not_lt hge) hlt_succ hf
    have hgt : kappa D z i - 1 < D.act f (kappa D z i - 1) :=
      act_gt_of_crit_le f (by omega)
    have hge_succ : kappa D z (i + 1) ≤ D.act f (kappa D z i - 1) := by
      by_contra hlt'
      have hres := (inv_band_exclusion z hf (Nat.lt_of_not_ge hlt') (ne_of_gt hgt)).2
      omega
    exact Or.inr ⟨hlt_i, hge_succ⟩

/-- On any point `m ≥ κ_i`, every `f ∈ Inv z i` either fixes `m` or sends `m` to `≥ κ_{i+1}`. -/
theorem inv_act_in_band_dichotomy {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) {m : ℕ}
    (hlo : kappa D z i ≤ m) :
    D.act f m = m ∨ kappa D z (i + 1) ≤ D.act f m := by
  by_cases heq : D.act f m = m
  · exact Or.inl heq
  · right
    by_contra hlt
    have h := (inv_band_exclusion z hf (Nat.lt_of_not_ge hlt) heq).1
    omega

/-! ### 5. Multi-band telescoping across `[κ_i, κ_{i+k})` -/

/-- **Multi-Band Exclusion**: any `f` lying in `Inv z j` for every `i ≤ j < i + k` has no
non-trivial image in `[κ_i, κ_{i+k})`. -/
theorem inv_multi_band_exclusion {i k : ℕ} {f : D.A}
    (hf : ∀ j, i ≤ j → j < i + k → f ∈ Inv z j) {m : ℕ}
    (hlt : D.act f m < kappa D z (i + k)) (hne : D.act f m ≠ m) :
    m < kappa D z i ∧ D.act f m < kappa D z i := by
  induction k with
  | zero =>
    simp only [Nat.add_zero] at hlt
    exact ⟨lt_of_le_of_lt ((D.act_strictMono f).id_le m) hlt, hlt⟩
  | succ k ih =>
    have hstep := inv_band_exclusion z (hf (i + k) (by omega) (by omega)) hlt hne
    exact ih (fun j hj1 hj2 => hf j hj1 (by omega)) hstep.2

/-- Multi-band `BoundedBelow` form: `BoundedBelow D (κ_i - 1) κ_{i+k} f`. -/
theorem inv_multi_boundedBelow {i k : ℕ} {f : D.A}
    (hf : ∀ j, i ≤ j → j < i + k → f ∈ Inv z j) :
    BoundedBelow D (kappa D z i - 1) (kappa D z (i + k)) f := by
  intro m hlt hne
  have h := (inv_multi_band_exclusion z hf hlt hne).2
  omega

/-- Multi-band critical-point dichotomy: any `f ∈ ⋂_{j ∈ [i, i + k)} Inv z j` either fixes all
of `[0, κ_{i+k})` or has `D.crit f < κ_i` and jumps from `κ_i - 1` to `≥ κ_{i+k}`. -/
theorem inv_multi_crit_dichotomy {i k : ℕ} {f : D.A}
    (hf : ∀ j, i ≤ j → j < i + k → f ∈ Inv z j) :
    kappa D z (i + k) ≤ D.crit f ∨
      (D.crit f < kappa D z i ∧ kappa D z (i + k) ≤ D.act f (kappa D z i - 1)) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    by_cases h : kappa D z i ≤ D.crit f
    · exact Or.inl h
    · have hlt : D.crit f < kappa D z i := Nat.lt_of_not_ge h
      have hgt := act_gt_of_crit_le f (show D.crit f ≤ kappa D z i - 1 by omega)
      exact Or.inr ⟨hlt, by omega⟩
  | succ k ih =>
    rcases ih (fun j hj1 hj2 => hf j hj1 (by omega)) with hge | ⟨hlt_i, hjump⟩
    · rcases inv_crit_dichotomy z (hf (i + k) (by omega) (by omega)) with hge' | ⟨hlt', _⟩
      · exact Or.inl hge'
      · exact absurd hlt' (not_lt_of_ge hge)
    · right
      refine ⟨hlt_i, ?_⟩
      by_contra hlt'
      have hgt : kappa D z i - 1 < D.act f (kappa D z i - 1) :=
        act_gt_of_crit_le f (by omega)
      have hres := (inv_multi_band_exclusion z hf (Nat.lt_of_not_ge hlt') (ne_of_gt hgt)).2
      omega

/-- **Prefix-Invariance Critical Bound**: if `κ_0 = 0` and `f ∈ ⋂_{j < k} Inv z j`, then
`κ_k ≤ D.crit f` (so `f` fixes every `m < κ_k`). -/
theorem inv_prefix_crit_ge_kappa {k : ℕ} {f : D.A}
    (h0 : kappa D z 0 = 0) (hf : ∀ j < k, f ∈ Inv z j) :
    kappa D z k ≤ D.crit f := by
  rcases inv_multi_crit_dichotomy z (i := 0) (k := k) (fun j _ hj => hf j (by omega)) with
    hge | ⟨hlt, _⟩
  · simpa using hge
  · omega

/-- Every `k`-fold iterate `iterU z i k c` has no non-trivial image in `[κ_i, κ_{i+k})`. -/
theorem iterU_multi_band_exclusion (i k : ℕ) (c : D.A) {m : ℕ}
    (hlt : D.act (iterU z i k c) m < kappa D z (i + k))
    (hne : D.act (iterU z i k c) m ≠ m) :
    m < kappa D z i ∧ D.act (iterU z i k c) m < kappa D z i :=
  inv_multi_band_exclusion z (iterU_eq_uWord_app_and_mem_inv z i k c).1 hlt hne

end General

/-! ### 6. Row 20 corollaries in `initial H` (`H : Leveled`) -/

section RootCorollaries

variable (H : Leveled)

private theorem initial_app_comp (x a b : (initial H).A) :
    (initial H).app x ((ops H).comp a b) =
      (ops H).comp ((initial H).app x a) ((initial H).app x b) :=
  (RealizeLaverLists.laver (canonicalAlgebra H)).right x a b

/-- In `initial H`, `Inv (root H) i` is closed under `(ops H).comp`. -/
theorem inv_comp_mem {i : ℕ} {a b : (initial H).A}
    (ha : a ∈ Inv (D := initial H) (root H) i)
    (hb : b ∈ Inv (D := initial H) (root H) i) :
    (ops H).comp a b ∈ Inv (D := initial H) (root H) i := by
  change (initial H).app (uWord (initial H) (root H) i) ((ops H).comp a b) =
    (initial H).app (uWord (initial H) (root H) (i + 1)) ((ops H).comp a b)
  rw [initial_app_comp H, initial_app_comp H, ha, hb]

/-- Upgrades `RangeU (root H) 3` exhaustion to ALL of `Inv (root H) 3` on `[0, κ₄)`:
every `f ∈ Inv (root H) 3` satisfies `BoundedBelow (initial H) 3 κ₄ f`. -/
theorem inv_3_boundedBelow_3 {f : (initial H).A}
    (hf : f ∈ Inv (D := initial H) (root H) 3) :
    BoundedBelow (initial H) 3 (kappa (initial H) (root H) 4) f := by
  have hb := inv_boundedBelow_band (D := initial H) (root H) hf
  rwa [kappa_root_3 H] at hb

/-- No `f ∈ Inv (root H) 3` has any non-trivial image in `[4, κ₄)`. -/
theorem no_inv_3_transfer_above_3 {f : (initial H).A}
    (hf : f ∈ Inv (D := initial H) (root H) 3)
    {m n : ℕ} (hact : (initial H).act f m = n) (hmn : m < n)
    (hn : n < kappa (initial H) (root H) 4) : n ≤ 3 := by
  have hb := inv_3_boundedBelow_3 H hf m (hact.symm ▸ hn) (by omega)
  rwa [hact] at hb

/-- For every `i : ℕ`, no `f ∈ Inv (root H) i` has any non-trivial image in `[κ_i, κ_{i+1})`. -/
theorem no_inv_transfer_in_band_root {i : ℕ} {f : (initial H).A}
    (hf : f ∈ Inv (D := initial H) (root H) i)
    {m n : ℕ} (hact : (initial H).act f m = n) (hmn : m < n)
    (hn : n < kappa (initial H) (root H) (i + 1)) :
    n < kappa (initial H) (root H) i :=
  no_inv_image_in_band (D := initial H) (root H) hf hact hmn hn

/-- In `initial H`, any `f ∈ ⋂_{j < k} Inv (root H) j` fixes all `m < κ_k`. -/
theorem inv_prefix_crit_ge_kappa_root {k : ℕ} {f : (initial H).A}
    (hf : ∀ j < k, f ∈ Inv (D := initial H) (root H) j) :
    kappa (initial H) (root H) k ≤ (initial H).crit f :=
  inv_prefix_crit_ge_kappa (D := initial H) (root H) (kappa_root_0 H) hf

end RootCorollaries

end LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion

#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_step_lt_iff
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_step_gt_iff
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_step_eq_iff
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.not_mem_inv_of_care_crit
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.not_mem_inv_of_crit_in_band
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.rangeU_band_exclusion
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_band_exclusion
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_boundedBelow_band
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_crit_dichotomy
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_act_in_band_dichotomy
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_multi_band_exclusion
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_multi_crit_dichotomy
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_prefix_crit_ge_kappa
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.iterU_multi_band_exclusion
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_comp_mem
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_3_boundedBelow_3
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.no_inv_3_transfer_above_3
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.no_inv_transfer_in_band_root
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvBandExclusion.inv_prefix_crit_ge_kappa_root
