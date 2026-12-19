import LogicUnity.CrossRepo.ConeDownStrMVeblen
import LogicUnity.CrossRepo.ConeDownOpusObstruction
import R1Calculator

/-!
# CONE (Down Direction, Level 2) — Unrestricted `psi2` Reflection Algebra, `capN 2` Tower Reduction,
# `GenHull` Additive Splitting, and `T = (seedK 2)^[k] .z` Extraction Beyond `psiN 2 1 (psiN 2 1 0)` at `n = 1`

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction: `Transfer2` / `L 2 < H 4`)
under the fresh module `LogicUnity.CrossRepo.ConeDownUnrestrictedPsi2`:

- **Section 1 (Unrestricted `psi2` Reflection Operator & `capTower` Reduction of `Transfer2`):**
  Defines `psi2 β α := genPsi [baseN 2] (fsN 2 1) β α` for ALL ordinals `β : O` (removing the
  `β < ΩN 1` restriction of `nextRef`), proves `psi2_succ_le_nfp`, `psi2_limit_le_iSup`,
  `psi2_omegaN_two_le_nfp`, `lt_psi2_of_psiN_lt`, and reduces `Transfer2` (hence `L 2 < H 4`)
  to the countable tower `capTower n := (fun z => ω ^ z)^[n] (ΩN 2 + 1)`.
- **Section 2 (`GenHull [baseN 2] (fsN 2 0)` Additive Splitting Lemma):**
  Proves `genHull_split_omegaN_one`: every `u ∈ GenHull [baseN 2] (fsN 2 0) a` (for `E a`, `a < ΩN 1`)
  splits as `u = hi + lo` with `lo < a` and `∀ β, hi ≤ β + ΩN 1 → hi ≤ β`.
- **Section 3 (Unrestricted `GoodU` / `GoodC` Reflection Algebra & `zeroK 1` Upgrade):**
  Builds `MTest`, unrestricted `GoodU q β G` / `GoodC q δ K`, proves `goodU_omegaN_one_to_psiN_zero`
  and `goodU_zeroK_add_omegaN_one` (advancing `GoodU 0 β` to `GoodU 0 (β + ΩN 1)` whenever
  `β + ΩN 1 ≤ psiN 2 1 β`, in particular for `β = 0` and all `β ∈ [psiN 2 1 0, psiN 2 1 (psiN 2 1 0))`).
- **Section 4 (`stageRel 0` Extraction of `(seedK 2)^[k] .z` Inside `pendingK 2 0 .z`):**
  Proves without monotonicity in `c₁` that `readScoped (zeroK 1) c₁ (seedK 2 t)` dominates
  `readScoped (zeroK 1) c₁ (.s t)`, and `readScoped (zeroK 1) c₁ (pendingK 2 0 .z)` dominates
  `readScoped (zeroK 1) c₁ ((seedK 2)^[2 ^ (n + 1)] .z)` for every `n : ℕ`.
- **Section 5 (Breaking `psiN 2 1 (psiN 2 1 0 + n)` at `n = 1` Alone):**
  Proves unconditionally in ZFC:
  1. `MultiStrongK 2 0 _ (psiN 2 1 (psiN 2 1 0 + ΩN 1 * ω ^ k)) (pendingK 1 1 .z)` for every `k : ℕ`;
  2. `MultiStrongK 2 0 _ (psiN 2 1 (psiN 2 1 0 + ΩN 1 * ω ^ ω)) (pendingK 1 1 .z)`;
  3. Strict separation `psiN 2 1 (psiN 2 1 0 + n) < psiN 2 1 (psiN 2 1 0 + ΩN 1 * ω ^ ω)` for all `n : ℕ`.
- **Section 6 (`R1Calculator` `< ε₀` Sanity Checks & Axiom Audit).**
-/

namespace LogicUnity.CrossRepo.ConeDownUnrestrictedPsi2

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownStrMVeblen

/-! ### Section 1: Unrestricted `psi2` Reflection Operator & `capTower` Reduction of `Transfer2` -/

section UnrestrictedPsi2

private theorem iterate_le_nfp_u (f : O → O) (a : O) (n : ℕ) :
    f^[n] a ≤ Ordinal.nfp f a := by
  have h : f^[n] a = List.foldr (fun _ => f) a (List.replicate n ()) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', List.replicate_succ, List.foldr_cons]
      exact congrArg f ih
  rw [h]
  exact Ordinal.le_iSup (fun l : List Unit => List.foldr (fun _ => f) a l) (List.replicate n ())

private theorem lt_nfp_exists_u {f : O → O} {a x : O} (h : x < Ordinal.nfp f a) :
    ∃ n : ℕ, x < f^[n] a := by
  obtain ⟨l, hl⟩ := Ordinal.lt_iSup_iff.mp h
  refine ⟨l.length, ?_⟩
  have heq : List.foldr (fun _ => f) a l = f^[l.length] a := by
    clear hl
    induction l with
    | nil => rfl
    | cons _ t ih =>
      simp only [List.foldr_cons, List.length_cons, Function.iterate_succ_apply']
      exact congrArg f ih
  exact heq ▸ hl

private theorem nfp_eq_iSup_nat (f : O → O) (a : O) :
    Ordinal.nfp f a = ⨆ n : ℕ, f^[n] a := by
  apply le_antisymm
  · refine Ordinal.iSup_le fun l => ?_
    have heq : List.foldr (fun _ => f) a l = f^[l.length] a := by
      induction l with
      | nil => rfl
      | cons _ t ih =>
        simp only [List.foldr_cons, List.length_cons, Function.iterate_succ_apply']
        exact congrArg f ih
    rw [heq]
    exact Ordinal.le_iSup (fun n : ℕ => f^[n] a) l.length
  · exact Ordinal.iSup_le fun n => iterate_le_nfp_u f a n

/-- Unrestricted level-1 reflection operator `psi2 β α := genPsi [baseN 2] (fsN 2 1) β α`,
valid below `ΩN 2` for EVERY ordinal `β : O` and every `α < ΩN 2`. -/
noncomputable def psi2 (β α : O) : O := genPsi [baseN 2] (fsN 2 1) β α

theorem psi2_spec (β : O) {α : O} (hα : α < ΩN 2) :
    α < psi2 β α ∧ psi2 β α < ΩN 2 ∧ GenReflect [baseN 2] (fsN 2 1) (psi2 β α) β :=
  genPsi_spec 1 [baseN 2] (fsN 2 1) β hα

theorem psi2_eq_psiN (β : O) : psi2 β (ΩN 1) = psiN 2 1 β := rfl

theorem psi2_E (β : O) {α : O} (hα : α < ΩN 2) : E (psi2 β α) :=
  (psi2_spec β hα).2.2.e

theorem psi2_mono_left {β₁ β₂ α : O} (hα : α < ΩN 2) (h12 : β₁ ≤ β₂) :
    psi2 β₁ α ≤ psi2 β₂ α :=
  genPsi_le (psi2_spec β₂ hα).1 ((psi2_spec β₂ hα).2.2.down h12)

theorem psi2_mono_right {β α₁ α₂ : O} (hα₂ : α₂ < ΩN 2) (h12 : α₁ ≤ α₂) :
    psi2 β α₁ ≤ psi2 β α₂ :=
  genPsi_le (h12.trans_lt (psi2_spec β hα₂).1) (psi2_spec β hα₂).2.2

theorem psiN_mono_two_one {a b : O} (hab : a ≤ b) : psiN 2 1 a ≤ psiN 2 1 b :=
  genPsi_le (psiN_spec 2 1 b).1 ((psiN_spec 2 1 b).2.2.down hab)

theorem psi2_zero_le_nfp_opow {α : O} :
    psi2 0 α ≤ Ordinal.nfp (fun x : O => ω ^ x) (α + 1) := by
  rw [← phiStep_one_eq_nfp_opow]
  refine genPsi_le (phiStep_gt 1 α) ?_
  rw [GenReflect]
  exact ⟨phiStep_E 0 α, fun u hu => False.elim ((not_lt_of_ge (zero_le (a := u))) hu)⟩

/-- Supremum of any nonempty small family of `E`-numbers is an `E`-number. -/
theorem E_iSup_nonempty {ι : Type*} [Nonempty ι] [Small.{0} ι] {f : ι → O}
    (hE : ∀ i, E (f i)) : E (⨆ i, f i) := by
  by_cases hmax : ∃ i, f i = ⨆ j, f j
  · obtain ⟨i, hi⟩ := hmax
    rw [← hi]
    exact hE i
  · push Not at hmax
    have hlt : ∀ i, f i < ⨆ j, f j := fun i => lt_of_le_of_ne (Ordinal.le_iSup f i) (hmax i)
    have hlim : Order.IsSuccLimit (⨆ j, f j) := by
      rw [Order.isSuccLimit_iff]
      refine ⟨?_, fun b hb => ?_⟩
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact not_isMin_of_lt ((zero_le (a := f i₀)).trans_lt (hlt i₀))
      · obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hb.lt
        exact hb.2 hi (hlt i)
    rw [O6Gain2.E]
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
      apply Ordinal.iSup_le
      intro ⟨x, hx⟩
      obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hx
      exact (pow (hE i) hi).le.trans (Ordinal.le_iSup f i)
    · exact right_le_opow _ one_lt_omega0

/-- Unrestricted successor reflection law: `psi2 (β + 1) α ≤ nfp (psi2 β) (α + 1)`
for EVERY ordinal `β : O` and every `α < ΩN 2`. -/
theorem psi2_succ_le_nfp (β : O) {α : O} (hα : α < ΩN 2) :
    psi2 (β + 1) α ≤ Ordinal.nfp (psi2 β) (α + 1) := by
  let γ := Ordinal.nfp (psi2 β) (α + 1)
  have hiter_lt : ∀ m : ℕ, (psi2 β)^[m] (α + 1) < ΩN 2 := by
    intro m
    induction m with
    | zero => exact omegaN_succ_succ hα
    | succ m ihm => rw [Function.iterate_succ_apply']; exact (psi2_spec β ihm).2.1
  have hstep : ∀ m : ℕ, (psi2 β)^[m] (α + 1) < (psi2 β)^[m + 1] (α + 1) := fun m => by
    rw [Function.iterate_succ_apply']; exact (psi2_spec β (hiter_lt m)).1
  have hαγ : α < γ := (lt_add_one α).trans_le (iterate_le_nfp_u (psi2 β) (α + 1) 0)
  have hγE : E γ := by
    have hγ_eq : γ = ⨆ m : ℕ, (psi2 β)^[m + 1] (α + 1) := by
      apply le_antisymm
      · rw [show γ = ⨆ m : ℕ, (psi2 β)^[m] (α + 1) from nfp_eq_iSup_nat (psi2 β) (α + 1)]
        exact Ordinal.iSup_le fun m =>
          (hstep m).le.trans (Ordinal.le_iSup (fun k : ℕ => (psi2 β)^[k + 1] (α + 1)) m)
      · exact Ordinal.iSup_le fun m => iterate_le_nfp_u (psi2 β) (α + 1) (m + 1)
    rw [hγ_eq]
    exact E_iSup_nonempty fun m => by
      rw [Function.iterate_succ_apply']; exact psi2_E β (hiter_lt m)
  refine genPsi_le hαγ ?_
  rw [GenReflect]
  refine ⟨hγE, fun u hu _ x hx => ?_⟩
  obtain ⟨m, hm⟩ := lt_nfp_exists_u hx
  refine ⟨(psi2 β)^[m + 1] (α + 1), hm.trans (hstep m),
    (hstep (m + 1)).trans_le (iterate_le_nfp_u (psi2 β) (α + 1) (m + 2)), ?_⟩
  rw [Function.iterate_succ_apply']
  exact (psi2_spec β (hiter_lt m)).2.2.down (Order.le_of_lt_add_one hu)

/-- Unrestricted limit reflection law: for ANY nonempty small hull-cofinal family `f : ι → O`
below `β` (arbitrary `β : O`), `psi2 β α ≤ ⨆ i, psi2 (f i) α`. -/
theorem psi2_limit_le_iSup {ι : Type*} [Nonempty ι] [Small.{0} ι] {β α : O} {f : ι → O}
    (hα : α < ΩN 2)
    (hcof : ∀ a < ΩN 2, E a → ∀ u < β, GenHull [baseN 2] (fsN 2 1) a u → ∃ i, u < f i) :
    psi2 β α ≤ ⨆ i, psi2 (f i) α := by
  by_cases hγ_lt : (⨆ i, psi2 (f i) α) < ΩN 2
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hαγ : α < ⨆ i, psi2 (f i) α :=
      (psi2_spec (f i₀) hα).1.trans_le (Ordinal.le_iSup (fun i => psi2 (f i) α) i₀)
    have hγE : E (⨆ i, psi2 (f i) α) := E_iSup_nonempty fun i => psi2_E (f i) hα
    refine genPsi_le hαγ ?_
    rw [GenReflect]
    refine ⟨hγE, fun u hu hu_hull x hx => ?_⟩
    obtain ⟨i₁, hi₁⟩ := Ordinal.lt_iSup_iff.mp hx
    obtain ⟨i₂, hi₂⟩ := hcof _ hγ_lt hγE u hu hu_hull
    obtain ⟨i, hxi, hui⟩ : ∃ i, x < psi2 (f i) α ∧ u < f i := by
      rcases le_total (f i₁) (f i₂) with h12 | h21
      · exact ⟨i₂, hi₁.trans_le (psi2_mono_left hα h12), hi₂⟩
      · exact ⟨i₁, hi₁, hi₂.trans_le h21⟩
    have hle : psi2 (f i) α ≤ ⨆ j, psi2 (f j) α := Ordinal.le_iSup (fun j => psi2 (f j) α) i
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact ⟨psi2 (f i) α, hxi, hlt, (psi2_spec (f i) hα).2.2.down hui.le⟩
    · rw [← heq] at hu_hull hx
      obtain ⟨c, hxc, hci, hcu⟩ := (psi2_spec (f i) hα).2.2.sub hui hu_hull hx
      exact ⟨c, hxc, heq ▸ hci, hcu⟩
  · exact (psi2_spec β hα).2.1.le.trans (not_lt.mp hγ_lt)

/-- Diagonal fixed-point bound at `ΩN 2`: `psi2 (ΩN 2) α ≤ nfp (fun x => psi2 x x) (α + 1)`. -/
theorem psi2_omegaN_two_le_nfp {α : O} (hα : α < ΩN 2) :
    psi2 (ΩN 2) α ≤ Ordinal.nfp (fun x : O => psi2 x x) (α + 1) := by
  let g : O → O := fun x => psi2 x x
  let γ := Ordinal.nfp g (α + 1)
  have hiter_lt : ∀ m : ℕ, g^[m] (α + 1) < ΩN 2 := by
    intro m
    induction m with
    | zero => exact omegaN_succ_succ hα
    | succ m ihm => rw [Function.iterate_succ_apply']; exact (psi2_spec _ ihm).2.1
  have hstep : ∀ m : ℕ, g^[m] (α + 1) < g^[m + 1] (α + 1) := fun m => by
    rw [Function.iterate_succ_apply']; exact (psi2_spec _ (hiter_lt m)).1
  have hαγ : α < γ := (lt_add_one α).trans_le (iterate_le_nfp_u g (α + 1) 0)
  have hγE : E γ := by
    have hγ_eq : γ = ⨆ m : ℕ, g^[m + 1] (α + 1) := by
      apply le_antisymm
      · rw [show γ = ⨆ m : ℕ, g^[m] (α + 1) from nfp_eq_iSup_nat g (α + 1)]
        exact Ordinal.iSup_le fun m =>
          (hstep m).le.trans (Ordinal.le_iSup (fun k : ℕ => g^[k + 1] (α + 1)) m)
      · exact Ordinal.iSup_le fun m => iterate_le_nfp_u g (α + 1) (m + 1)
    rw [hγ_eq]
    exact E_iSup_nonempty fun m => by
      rw [Function.iterate_succ_apply']; exact psi2_E _ (hiter_lt m)
  refine genPsi_le hαγ ?_
  rw [GenReflect]
  refine ⟨hγE, fun u hu hu_hull x hx => ?_⟩
  have hu_lt_γ : u < γ := oldHull_gen (N := 2) (k := 1) (by omega) hγE hu hu_hull
  obtain ⟨m₁, hm₁⟩ := lt_nfp_exists_u hu_lt_γ
  obtain ⟨m₂, hm₂⟩ := lt_nfp_exists_u hx
  have hmono : ∀ {a b : ℕ}, a ≤ b → g^[a] (α + 1) ≤ g^[b] (α + 1) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hstep _).le
  let m := max m₁ m₂
  have hum : u < g^[m] (α + 1) := hm₁.trans_le (hmono (le_max_left m₁ m₂))
  have hxm : x < g^[m] (α + 1) := hm₂.trans_le (hmono (le_max_right m₁ m₂))
  refine ⟨g^[m + 1] (α + 1), hxm.trans (hstep m),
    (hstep (m + 1)).trans_le (iterate_le_nfp_u g (α + 1) (m + 2)), ?_⟩
  rw [Function.iterate_succ_apply']
  exact (psi2_spec (g^[m] (α + 1)) (hiter_lt m)).2.2.down hum.le

/-- Key inversion lemma: `psiN 2 1 u < psi2 β α` forces either `psiN 2 1 u ≤ α` or `u < β`. -/
theorem lt_psi2_of_psiN_lt {u β α : O} (h : psiN 2 1 u < psi2 β α) :
    psiN 2 1 u ≤ α ∨ u < β := by
  by_contra h'
  push Not at h'
  exact h.not_ge (genPsi_le h'.1 ((psiN_spec 2 1 u).2.2.down h'.2))

/-- Countable exponential tower converging to `capN 2 = ε_{ΩN 2 + 1}`. -/
noncomputable def capTower (n : ℕ) : O := (fun z : O => ω ^ z)^[n] (ΩN 2 + 1)

theorem capTower_strictMono : StrictMono capTower := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  induction n with
  | zero =>
    change ΩN 2 + 1 < ω ^ (ΩN 2 + 1)
    rw [opow_add_one, omegaN_succ_E 1]
    have h2 : (2 : O) ≤ ω := by exact_mod_cast (Ordinal.natCast_lt_omega0 2).le
    have h1 : ΩN 2 + 1 < ΩN 2 * 2 := by
      rw [show (2 : O) = 1 + 1 from one_add_one_eq_two.symm, mul_add, mul_one]
      exact (isNormal_add_right (ΩN 2)).strictMono (big (omegaN_succ_E 1))
    exact h1.trans_le (mul_le_mul_right h2 (ΩN 2))
  | succ k ih =>
    simpa only [capTower, Function.iterate_succ_apply'] using
      (isNormal_opow one_lt_omega0).strictMono ih

theorem capN_two_eq_iSup_capTower : capN 2 = ⨆ n : ℕ, capTower n := by
  have heq : capN 2 = ε_ (ΩN 2 + 1) := by simp [capN, baseN]
  rw [heq, ← ConeDownStrMVeblen.phiStep_one_omegaN_succ 1, phiStep_one_eq_nfp_opow]
  exact nfp_eq_iSup_nat (fun z : O => ω ^ z) (ΩN 2 + 1)

theorem capTower_hull (n : ℕ) {γ : O} (hγ : E γ) :
    GenHull [baseN 2] (fsN 2 1) γ (capTower n) := by
  induction n with
  | zero =>
    simp only [capTower, Function.iterate_zero, id_eq]
    exact GenHull.add (GenHull.c (List.mem_singleton.mpr rfl)) (GenHull.old (big hγ))
  | succ k ih =>
    simp only [capTower, Function.iterate_succ_apply']
    exact GenHull.exp ih

theorem psiN_capTower_strictMono : StrictMono (fun n => psiN 2 1 (capTower n)) :=
  strictMono_nat_of_lt_succ fun n =>
    psiN_lt_of_hull (capTower_strictMono (Nat.lt_succ_self n))
      (capTower_hull n (psiN_E 2 1 (capTower (n + 1))))

/-- Reduction of `MultiStrongK 2 0 _ (psiN 2 1 (capN 2)) T` to the countable tower `capTower n`. -/
theorem multiStrongK_capN_two_of_capTower {T : Tree (sig 1)}
    (h : ∀ n : ℕ, MultiStrongK 2 0 (by omega) (psiN 2 1 (capTower n)) T) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (capN 2)) T := by
  apply multiStrongK_psiN_join
  intro m a _ ha_pos _ x hx_lt _
  rw [capN_two_eq_iSup_capTower] at hx_lt
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hx_lt
  have hlt : psiN 2 1 x < psiN 2 1 (capTower (n + 1)) :=
    (psiN_mono_two_one hn.le).trans_lt (psiN_capTower_strictMono (Nat.lt_succ_self n))
  refine ⟨0, ha_pos, psiN 2 1 (capTower (n + 1)), psiN_E 2 1 _, hlt, ?_⟩
  exact ⟨one T, h (n + 1) m, fun _ _ _ hv => ⟨_, hv, (stageT 2 0 (by omega) m).refl ..⟩⟩

/-- Reduction of `ConeDownOpusObstruction.Transfer2` to the countable tower `capTower n`. -/
theorem transfer2_of_capTower
    (h : ∀ n : ℕ, MultiStrongK 2 0 (by omega) (psiN 2 1 (capTower n)) (pendingK 1 1 .z)) :
    ConeDownOpusObstruction.Transfer2 :=
  fun _ => multiStrongK_capN_two_of_capTower h

/-- Reduction of `L 2 < H 4` to the countable tower `capTower n` at `pendingK 1 1 .z`. -/
theorem level_two_of_capTower
    (h : ∀ n : ℕ, MultiStrongK 2 0 (by omega) (psiN 2 1 (capTower n)) (pendingK 1 1 .z)) :
    ConeDownOpusObstruction.L 2 < ConeDownOpusObstruction.H 4 :=
  ConeDownOpusObstruction.level_two_of_transfer (transfer2_of_capTower h)

end UnrestrictedPsi2

/-! ### Section 2: `GenHull [baseN 2] (fsN 2 0)` Additive Splitting Lemma -/

section GenHullSplit

/-- An ordinal block above `ΩN 1` that cannot be bridged from below by `+ ΩN 1` and absorbs
any `< ΩN 1` left summand when nonzero. -/
def HighBlock (hi : O) : Prop :=
  (∀ β : O, hi ≤ β + ΩN 1 → hi ≤ β) ∧ (hi ≠ 0 → ∀ lo < ΩN 1, lo + hi = hi)

theorem highBlock_zero : HighBlock 0 :=
  ⟨fun _ _ => zero_le (a := _), fun h => absurd rfl h⟩

theorem highBlock_of_isPrincipal_gt {p : O} (hp : Ordinal.IsPrincipal (· + ·) p) (hgt : ΩN 1 < p) :
    HighBlock p := by
  refine ⟨fun β hβ => ?_, fun _ lo hlo => ?_⟩
  · by_contra hlt
    exact hβ.not_gt (hp (not_le.mp hlt) hgt)
  · apply le_antisymm
    · have hsub : p ≤ p - lo := by
        by_contra hlt
        have h1 : lo + (p - lo) < p := hp (hlo.trans hgt) (not_le.mp hlt)
        rw [Ordinal.add_sub_cancel_of_le (hlo.trans hgt).le] at h1
        exact h1.false
      exact (add_le_add_right hsub lo).trans_eq (Ordinal.add_sub_cancel_of_le (hlo.trans hgt).le)
    · exact le_add_self

theorem highBlock_of_E_gt {p : O} (hp : E p) (hgt : ΩN 1 < p) : HighBlock p :=
  highBlock_of_isPrincipal_gt (fun _ _ ha hb => plus hp ha hb) hgt

theorem highBlock_add {hi₁ hi₂ : O} (h₁ : HighBlock hi₁) (h₂ : HighBlock hi₂) :
    HighBlock (hi₁ + hi₂) := by
  refine ⟨fun β hβ => ?_, fun hne lo hlo => ?_⟩
  · by_contra hlt
    have hlt' : β < hi₁ + hi₂ := not_le.mp hlt
    by_cases h1 : β < hi₁
    · have h1' : β + ΩN 1 < hi₁ := by
        by_contra hge
        exact h1.not_ge (h₁.1 β (not_lt.mp hge))
      exact hβ.not_gt (h1'.trans_le le_self_add)
    · have hle1 : hi₁ ≤ β := not_lt.mp h1
      have h2 : hi₂ ≤ (β - hi₁) + ΩN 1 := by
        have h3 : hi₁ + hi₂ ≤ hi₁ + ((β - hi₁) + ΩN 1) := by
          rw [← add_assoc, Ordinal.add_sub_cancel_of_le hle1]
          exact hβ
        exact (add_le_add_iff_left hi₁).mp h3
      have h2' : hi₂ ≤ β - hi₁ := h₂.1 (β - hi₁) h2
      have h3 : hi₁ + hi₂ ≤ β := by
        calc hi₁ + hi₂ ≤ hi₁ + (β - hi₁) := add_le_add_right h2' hi₁
          _ = β := Ordinal.add_sub_cancel_of_le hle1
      exact hlt h3
  · by_cases h1 : hi₁ = 0
    · subst h1
      rw [zero_add] at hne ⊢
      exact h₂.2 hne lo hlo
    · rw [← add_assoc, h₁.2 h1 lo hlo]

theorem highBlock_gt_omegaN_one {hi : O} (h : HighBlock hi) (hne : hi ≠ 0) : ΩN 1 < hi := by
  by_contra hle
  have h0 : hi ≤ 0 + ΩN 1 := by simpa using not_lt.mp hle
  exact hne (le_antisymm (h.1 0 h0) (zero_le (a := hi)))

/-- **`GenHull [baseN 2] (fsN 2 0)` Additive Splitting Lemma:**
Every ordinal `u ∈ GenHull [baseN 2] (fsN 2 0) a` (for `E a`, `a < ΩN 1`) decomposes as
`u = hi + lo` with `HighBlock hi` and `lo < a`. -/
theorem genHull_split_omegaN_one {a u : O} (ha : E a) (ha_lt : a < ΩN 1)
    (hu : GenHull [baseN 2] (fsN 2 0) a u) :
    ∃ hi lo : O, u = hi + lo ∧ HighBlock hi ∧ lo < a := by
  have ha_pos : (0 : O) < a := (zero_lt_one).trans (big ha)
  induction hu with
  | old hlt => exact ⟨0, _, (zero_add _).symm, highBlock_zero, hlt⟩
  | c hc =>
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨ΩN 2, 0, (add_zero _).symm,
      highBlock_of_E_gt (omegaN_succ_E 1) (omegaN_strictMono (Nat.lt_succ_self 1)), ha_pos⟩
  | @add u₁ u₂ _ _ ih1 ih2 =>
    obtain ⟨hi₁, lo₁, rfl, hb₁, hlo₁⟩ := ih1
    obtain ⟨hi₂, lo₂, rfl, hb₂, hlo₂⟩ := ih2
    by_cases h2 : hi₂ = 0
    · subst h2
      rw [zero_add, add_assoc]
      exact ⟨hi₁, lo₁ + lo₂, rfl, hb₁, plus ha hlo₁ hlo₂⟩
    · refine ⟨hi₁ + hi₂, lo₂, ?_, highBlock_add hb₁ hb₂, hlo₂⟩
      rw [add_assoc, ← add_assoc lo₁ hi₂ lo₂, hb₂.2 h2 lo₁ (hlo₁.trans ha_lt), ← add_assoc]
  | @exp v _ ih =>
    obtain ⟨hi, lo, rfl, hb, hlo⟩ := ih
    by_cases h0 : hi = 0
    · subst h0
      rw [zero_add]
      exact ⟨0, ω ^ lo, (zero_add _).symm, highBlock_zero, pow ha hlo⟩
    · have hgt : ΩN 1 < hi + lo := (highBlock_gt_omegaN_one hb h0).trans_le le_self_add
      have hpow_gt : ΩN 1 < ω ^ (hi + lo) := by
        rw [← omegaN_succ_E 0]
        exact (isNormal_opow one_lt_omega0).strictMono hgt
      exact ⟨ω ^ (hi + lo), 0, (add_zero _).symm,
        highBlock_of_isPrincipal_gt (Ordinal.isPrincipal_add_omega0_opow _) hpow_gt, ha_pos⟩
  | @app f v hf _ _ =>
    have hfs : fsN 2 0 = [psiN 2 1] := rfl
    rw [hfs, List.mem_singleton] at hf
    subst hf
    exact ⟨psiN 2 1 v, 0, (add_zero _).symm,
      highBlock_of_E_gt (psiN_E 2 1 v) (psiN_spec 2 1 v).1, ha_pos⟩

/-- Corollary: any `u < β + ΩN 1` in `GenHull [baseN 2] (fsN 2 0) a` lies strictly below
`β + (lo + 1)` for some `lo + 1 < a`. -/
theorem genHull_lt_add_omegaN_one {a β u : O} (ha : E a) (ha_lt : a < ΩN 1)
    (hu_lt : u < β + ΩN 1) (hu : GenHull [baseN 2] (fsN 2 0) a u) :
    ∃ r < a, u < β + r := by
  obtain ⟨hi, lo, rfl, hb, hlo⟩ := genHull_split_omegaN_one ha ha_lt hu
  have hhi : hi ≤ β := hb.1 β (le_self_add.trans hu_lt.le)
  refine ⟨lo + 1, plus ha hlo (big ha), ?_⟩
  exact (add_le_add_left hhi lo).trans_lt ((isNormal_add_right β).strictMono (lt_add_one lo))

end GenHullSplit

/-! ### Section 3: Unrestricted `GoodU` / `GoodC` Reflection Algebra, `StepC`, and `zeroK 1` Upgrade -/

section UnrestrictedGoodUC

/-- All-stages test structure on `Tree (sig (k + 1))` packaging `MultiStrongKF N k hkN`. -/
def MTest (N k : ℕ) (hkN : k < N) : TestK N k (Tree (sig (k + 1))) where
  r := stageRel k
  refl := fun _ _ _ _ _ _ _ _ _ => le_rfl
  R := MultiStrongKF N k hkN
  join := by
    intro p t P first co m
    obtain ⟨b, bp, w, L, hL, hdrop⟩ := first
    refine (stageT N k hkN m).join ⟨b, bp, w, L, hL m, by rw [stageT_r]; exact hdrop⟩ ?_
    intro a ea pa ha z hz cz
    obtain ⟨q, qa, w', zw', L', hL', hdrop'⟩ := co a ea pa ha z hz cz
    exact ⟨q, qa, w', zw', L', hL' m, by rw [stageT_r]; exact hdrop'⟩

theorem multiStrongKF_weaken {N k : ℕ} {hkN : k < N} {p q α β : O} {P : Fam (Tree (sig (k + 1)))}
    (h : MultiStrongKF N k hkN p α P) (hpq : p ≤ q) (hβα : β ≤ α) :
    MultiStrongKF N k hkN q β P :=
  (MTest N k hkN).weaken h hpq hβα

/-- `ExtStage0 c`: `c : C (sig 1)` is strictly extensive on `evalM 0 (evalStage 0 ...)`
for every `IncStage 0` function `g`. -/
def ExtStage0 (c : C (sig 1)) : Prop :=
  ∀ (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (q : O) (x : Tree (sig 0)),
    q ≤ evalM 0 x → ExtC 0 q c₀ → ∀ (u₀ : U (sig 0)), IncK 0 q u₀ →
      ∀ (g : U (sig 1)),
        (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
        ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x)

theorem incStage_of_extStage0 {c : C (sig 1)} (hc : ExtStage0 c) {g : U (sig 1)}
    (hg : IncStage 0 g) : IncStage 0 (c g) := by
  intro ds c₀ q x hx hc₀ u₀ hu₀ v
  exact (hg ds c₀ q x hx hc₀ u₀ hu₀ v).trans
    (hc ds c₀ q x hx hc₀ u₀ hu₀ g (hg ds c₀ q x hx hc₀ u₀ hu₀) v)

theorem extStage0_muK_one : ExtStage0 (muK 1) := by
  intro ds c₀ q x hx hc₀ u₀ hu₀ g hg v
  have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) <
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeF g .z v) x) := by
    have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) <
        evalM 0 (evalStage 0 ds c₀ u₀ (g (g v)) x) := hg (g v)
    have hdy : dy g v 1 = g (g v) := rfl
    rw [nodeF, evalStage_lim, evalM_lim_tree]
    exact hstep.trans_le
      (hdy ▸ Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy g v (n + 1)) x)) 0)
  exact h1.trans_le (evalM_evalStage_nodeF_zero_le_algsK_f_pub ds c₀ u₀ x hg v v)

theorem evalM_evalStage_nodeB_gt {ds : List (Tree (sig 1))} {c₀ : C (sig 0)} {u₀ : U (sig 0)}
    {x : Tree (sig 0)} (t : Tree (sig 1)) {c : C (sig 1)}
    (hc : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x))
    {g : U (sig 1)}
    (hg : ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x))
    (v : Tree (sig 1)) :
    evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c t g v) x) := by
  induction t generalizing c g v with
  | z =>
    have hinc1 : ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (c g w) x) :=
      fun w => (hg w).trans (hc g hg w)
    have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x) <
        evalM 0 (evalStage 0 ds c₀ u₀ (c (c g) v) x) := hc (c g) hinc1 v
    have hdy : dy c g 1 = c (c g) := rfl
    rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact hstep.trans_le
      (hdy ▸ Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy c g (n + 1) v) x)) 0)
  | s t ih =>
    have hc1 : ∀ g₁, (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x) < evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c t g₁ w) x) :=
      fun g₁ hg₁ w => (hc g₁ hg₁ w).trans (ih hc hg₁ w)
    have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x) <
        evalM 0 (evalStage 0 ds c₀ u₀ (nodeB (nodeB c t) t g v) x) :=
      (ih hc hg v).trans (ih hc1 hg v)
    have hdy : dy (fun e => nodeB e t) c 1 = nodeB (nodeB c t) t := rfl
    rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact hstep.trans_le
      (hdy ▸ Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => nodeB e t) c (n + 1) g v) x)) 0)
  | lim f ih =>
    rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact (ih 1 hc hg v).trans_le
      (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (f (n + 1)) g v) x)) 0)
  | ask i f ih =>
    have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i (by simp [sig])
    subst heq
    rw [nodeB, evalStage_ask_new]
    exact ih _ hc hg v

theorem extStage0_nodeB {c : C (sig 1)} (hc : ExtStage0 c) (t : Tree (sig 1)) :
    ExtStage0 (nodeB c t) := by
  intro ds c₀ q x hx hc₀ u₀ hu₀ g hg v
  have h1 := hc ds c₀ q x hx hc₀ u₀ hu₀
  exact (h1 g hg v).trans (evalM_evalStage_nodeB_gt t h1 hg v)

theorem extStage0_readScoped_one {c : C (sig 1)} (hc : ExtStage0 c) (T : Tree (sig 2)) :
    ExtStage0 (readScoped (zeroK 1) c T) := by
  intro ds c₀ q x hx hc₀ u₀ hu₀ g hg v
  have h1 := hc ds c₀ q x hx hc₀ u₀ hu₀
  exact (h1 g hg v).trans
    ((lt_add_one _).trans_le (evalM_evalStage_readScoped_ge_pub ds c₀ u₀ x T h1 hg v))

theorem extStage0_zeroK_one {c : C (sig 1)} (hc : ExtStage0 c) : ExtStage0 (zeroK 1 c) :=
  extStage0_readScoped_one hc .z

/-- Unrestricted family-level `U (sig 1)` reflection strength for ANY ordinal `β : O`. -/
def GoodU (q β : O) (G : Fam (U (sig 1))) : Prop :=
  (∀ u, G u → IncStage 0 u) ∧
  ∀ ⦃p α : O⦄ ⦃P : Fam (Tree (sig 1))⦄, q ≤ p → ΩN 1 ≤ α → α < ΩN 2 →
    MultiStrongKF 2 0 (by omega) p α P →
    MultiStrongKF 2 0 (by omega) p (psi2 β α) (pair (fun v u => u v) P G)

/-- Unrestricted family-level `C (sig 1)` reflection-shift strength for ANY ordinal `δ : O`. -/
def GoodC (q δ : O) (K : Fam (C (sig 1))) : Prop :=
  (∀ c, K c → ExtStage0 c) ∧
  ∀ ⦃p β : O⦄ ⦃G : Fam (U (sig 1))⦄, q ≤ p →
    GoodU p β G → GoodU p (β + δ) (pair (fun u c => c u) G K)

theorem goodU_weaken {p q β₁ β₂ : O} {G : Fam (U (sig 1))}
    (hG : GoodU p β₂ G) (hpq : p ≤ q) (h12 : β₁ ≤ β₂) :
    GoodU q β₁ G :=
  ⟨hG.1, fun _ _ _ hqp' hα_ge hα_lt hP =>
    multiStrongKF_weaken (hG.2 (hpq.trans hqp') hα_ge hα_lt hP) le_rfl (psi2_mono_left hα_lt h12)⟩

theorem goodU_pendingK_zero : GoodU 0 0 (one (pendingK 1 0)) := by
  refine ⟨by rintro _ rfl; exact incStage_pendingK 0 0, ?_⟩
  intro p α P _ _ _ hP
  have htow : MultiStrongKF 2 0 (by omega) p (Ordinal.nfp (fun x : O => ω ^ x) (α + 1))
      (fun w => ∃ u, P u ∧ w = nodeF (seedK 1) .z u) :=
    towerKF hP
  have hproj : MultiStrongKF 2 0 (by omega) p (Ordinal.nfp (fun x : O => ω ^ x) (α + 1))
      (pair (fun v u => u v) P (one (pendingK 1 0))) := by
    apply (MTest 2 0 (by omega)).project htow
    rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
    exact ⟨nodeF (seedK 1) .z v, ⟨v, hv, rfl⟩, stageRel_nodeF_seedK_le_pendingK 0 0 x v⟩
  exact multiStrongKF_weaken hproj le_rfl psi2_zero_le_nfp_opow

/-- Unrestricted `muK 1` reflection shift: `GoodC 0 1 (one (muK 1))` holds for EVERY `β : O`. -/
theorem goodC_muK_one : GoodC 0 1 (one (muK 1)) := by
  refine ⟨by rintro _ rfl; exact extStage0_muK_one, ?_⟩
  intro p β G _ hG
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, _, rfl, rfl⟩
    exact incStage_of_extStage0 extStage0_muK_one (hG.1 u hu)
  · intro p' α P hpp' hα_ge hα_lt hP
    let Q := pair (fun v u => u v) P (pair (fun u c => c u) G (one (muK 1)))
    have hiter : ∀ j : ℕ, ∃ H : Fam (Tree (sig 1)),
        (psi2 β)^[j] α < ΩN 2 ∧
        ΩN 1 ≤ (psi2 β)^[j] α ∧
        MultiStrongKF 2 0 (by omega) p' ((psi2 β)^[j] α) H ∧
        (∀ v, P v → ∀ u, G u → H (u^[j] v)) := by
      intro j
      induction j with
      | zero => exact ⟨P, hα_lt, hα_ge, hP, fun _ hv _ _ => hv⟩
      | succ j ih =>
        obtain ⟨H, hlt, hge, hH, hmem⟩ := ih
        refine ⟨pair (fun v u => u v) H G, ?_, ?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply']; exact (psi2_spec β hlt).2.1
        · rw [Function.iterate_succ_apply']; exact hge.trans (psi2_spec β hlt).1.le
        · rw [Function.iterate_succ_apply']; exact hG.2 hpp' hge hlt hH
        · intro v hv u hu
          rw [Function.iterate_succ_apply']
          exact ⟨u^[j] v, hmem v hv u hu, u, hu, rfl⟩
    have hsub : ∀ n : ℕ, PartK 0 (MTest 2 0 (by omega)).r (MTest 2 0 (by omega)).R Q p'
        ((psi2 β)^[2 ^ (n + 1)] α) := by
      intro n
      obtain ⟨H, _, _, hH, hmem⟩ := hiter (2 ^ (n + 1))
      refine ⟨H, hH, ?_⟩
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      refine ⟨dy u v (n + 1), hmem v hv u hu, ?_⟩
      intro ds c₀ q₀ hx hc₀ u₀ hu₀
      have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (dy u v (n + 1)) x) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (nodeF u .z v) x) := by
        rw [nodeF, evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy u v (j + 1)) x)) n
      exact h1.trans (evalM_evalStage_nodeF_zero_le_algsK_f_pub ds c₀ u₀ x
        (hG.1 u hu ds c₀ q₀ x hx hc₀ u₀ hu₀) v v)
    have hjoin : MultiStrongKF 2 0 (by omega) p' (Ordinal.nfp (psi2 β) (α + 1)) Q := by
      refine (MTest 2 0 (by omega)).join ⟨p', le_rfl, _, hsub 0⟩ ?_
      intro a _ pa _ z hz _
      obtain ⟨m, hm⟩ := lt_nfp_exists_u hz
      have hmono : ∀ k a b, a < ΩN 2 → b < ΩN 2 → a ≤ b →
          (psi2 β)^[k] a ≤ (psi2 β)^[k] b ∧ (psi2 β)^[k] b < ΩN 2 := by
        intro k
        induction k with
        | zero => intro a b _ hb hab; exact ⟨hab, hb⟩
        | succ k ihk =>
          intro a b ha hb hab
          obtain ⟨h1', h2'⟩ := ihk a b ha hb hab
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact ⟨psi2_mono_right h2' h1', (psi2_spec β h2').2.1⟩
      have hstep : (psi2 β)^[m] (α + 1) ≤ (psi2 β)^[m + 1] α := by
        rw [Function.iterate_succ_apply]
        exact (hmono m (α + 1) (psi2 β α) (omegaN_succ_succ hα_lt) (psi2_spec β hα_lt).2.1
          (Order.add_one_le_of_lt (psi2_spec β hα_lt).1)).1
      have hinc : ∀ k₁ k₂, k₁ ≤ k₂ → (psi2 β)^[k₁] α ≤ (psi2 β)^[k₂] α := by
        intro k₁ k₂ h12
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
        clear h12
        induction d with
        | zero => exact le_rfl
        | succ d ihd =>
          have hlt_d : (psi2 β)^[k₁ + d] α < ΩN 2 := (hiter (k₁ + d)).choose_spec.1
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
          exact ihd.trans (psi2_spec β hlt_d).1.le
      exact ⟨p', pa, _, hm.trans_le (hstep.trans (hinc (m + 1) (2 ^ (m + 1)) (Nat.lt_two_pow_self.le))),
        hsub m⟩
    exact multiStrongKF_weaken hjoin le_rfl (psi2_succ_le_nfp β hα_lt)

/-- Unrestricted `nodeB · .z` amplification: `GoodC q δ K → GoodC q (δ * ω)` for ALL `δ > 0`. -/
theorem goodC_nodeB_zero {q δ : O} {K : Fam (C (sig 1))}
    (hδ_pos : 0 < δ) (hK : GoodC q δ K) :
    GoodC q (δ * ω) (fun d => ∃ c, K c ∧ d = nodeB c .z) := by
  refine ⟨by rintro _ ⟨c, hc, rfl⟩; exact extStage0_nodeB (hK.1 c hc) .z, ?_⟩
  intro p β G hqp hG
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩
    exact incStage_of_extStage0 (extStage0_nodeB (hK.1 c hc) .z) (hG.1 u hu)
  · intro p' α P hpp' hα_ge hα_lt hP
    let Q := pair (fun v u => u v) P (pair (fun u c => c u) G (fun d => ∃ c, K c ∧ d = nodeB c .z))
    have hiter : ∀ j : ℕ, ∃ G' : Fam (U (sig 1)),
        GoodU p (β + δ * (j : O)) G' ∧ (∀ u, G u → ∀ c, K c → G' (c^[j] u)) := by
      intro j
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨G, hG, fun _ hu _ _ => hu⟩
      | succ j ih =>
        obtain ⟨G', hG', hmem⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨pair (fun u c => c u) G' K, hK.2 hqp hG', ?_⟩
        intro u hu c hc
        rw [Function.iterate_succ_apply']
        exact ⟨c^[j] u, hmem u hu c hc, c, hc, rfl⟩
    have hsub : ∀ n : ℕ, PartK 0 (MTest 2 0 (by omega)).r (MTest 2 0 (by omega)).R Q p'
        (psi2 (β + δ * ((2 ^ (n + 1) : ℕ) : O)) α) := by
      intro n
      obtain ⟨G', hG', hmem⟩ := hiter (2 ^ (n + 1))
      refine ⟨pair (fun v u => u v) P G', ?_, ?_⟩
      · exact hG'.2 hpp' hα_ge hα_lt hP
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
      refine ⟨dy c u (n + 1) v, ⟨v, hv, dy c u (n + 1), hmem u hu c hc, rfl⟩, ?_⟩
      intro ds c₀ q₀ hx hc₀ u₀ hu₀
      rw [nodeB, evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy c u (j + 1) v) x)) n
    have hjoin : MultiStrongKF 2 0 (by omega) p'
        (⨆ n : ℕ, psi2 (β + δ * ((2 ^ (n + 1) : ℕ) : O)) α) Q := by
      refine (MTest 2 0 (by omega)).join ⟨p', le_rfl, _, hsub 0⟩ ?_
      intro a _ pa _ z hz _
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hz
      exact ⟨p', pa, _, hn, hsub n⟩
    have hle : psi2 (β + δ * ω) α ≤ ⨆ n : ℕ, psi2 (β + δ * ((2 ^ (n + 1) : ℕ) : O)) α := by
      apply psi2_limit_le_iSup hα_lt
      intro _ _ _ u hu _
      have hnorm := (isNormal_add_right β).comp (isNormal_mul_right hδ_pos)
      obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hu
      exact ⟨j, hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))⟩
    exact multiStrongKF_weaken hjoin le_rfl hle

theorem stageRel_nodeB_zero_le_weaken {c : C (sig 1)} (hc : ExtStage0 c) {g : U (sig 1)}
    (hg : IncStage 0 g) (y : Tree (sig 0)) (x : Tree (sig 0)) (v : Tree (sig 1)) :
    stageRel 0 x (nodeB c .z g v) (nodeB c (weaken y) g v) := by
  intro ds c₀ q hx hc₀ u₀ hu₀
  have hcs := hc ds c₀ q x hx hc₀ u₀ hu₀
  have hgs := hg ds c₀ q x hx hc₀ u₀ hu₀
  induction y with
  | z => exact le_rfl
  | s y ih =>
    change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (.s (weaken y)) g v) x)
    have hc1 : ∀ g₁, (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x) < evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (weaken y) g₁ w) x) :=
      fun g₁ hg₁ w => (hcs g₁ hg₁ w).trans (evalM_evalStage_nodeB_gt (weaken y) hcs hg₁ w)
    have h2 : evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (weaken y) g v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (nodeB (nodeB c (weaken y)) (weaken y) g v) x) :=
      (evalM_evalStage_nodeB_gt (weaken y) hc1 hgs v).le
    have hdy : dy (fun e => nodeB e (weaken y)) c 1 = nodeB (nodeB c (weaken y)) (weaken y) := rfl
    conv_rhs => rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact (ih.trans h2).trans
      (hdy ▸ Ordinal.le_iSup
        (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => nodeB e (weaken y)) c (n + 1) g v) x)) 0)
  | lim f ih =>
    change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (.lim fun n => weaken (f n)) g v) x)
    conv_rhs => rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact (ih 1).trans
      (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (weaken (f (n + 1))) g v) x)) 0)
  | ask i _ => exact absurd i.isLt (by simp [sig])

/-- Unrestricted transfinite `nodeB` amplification for ALL `δ > 0` and ALL `i < ΩN 1`. -/
theorem goodC_aboveB (i : O) (hi : i < ΩN 1) :
    ∀ {q δ : O} {K : Fam (C (sig 1))}, 0 < δ → GoodC q δ K →
      GoodC q (δ * ω ^ (1 + i)) (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 i)) := by
  induction i using Ordinal.limitRecOn with
  | zero =>
    intro q δ K hδ_pos hK
    rw [add_zero, opow_one]
    have h0 := goodC_nodeB_zero hδ_pos hK
    refine ⟨by rintro _ ⟨c, hc, y, _, rfl⟩; exact extStage0_nodeB (hK.1 c hc) (weaken y), ?_⟩
    intro p β G hqp hG
    refine ⟨by rintro _ ⟨u, hu, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
               exact incStage_of_extStage0 (extStage0_nodeB (hK.1 c hc) (weaken y)) (hG.1 u hu), ?_⟩
    intro p' α P hpp' hα_ge hα_lt hP
    have hbase := (h0.2 hqp hG).2 hpp' hα_ge hα_lt hP
    apply (MTest 2 0 (by omega)).project hbase
    rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, y, _, rfl⟩, rfl⟩, rfl⟩
    refine ⟨nodeB c .z u v, ⟨v, hv, nodeB c .z u, ⟨u, hu, nodeB c .z, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    exact stageRel_nodeB_zero_le_weaken (hK.1 c hc) (hG.1 u hu) y x v
  | add_one j ih =>
    intro q δ K hδ_pos hK
    have hj_lt : j < ΩN 1 := (lt_add_one j).trans hi
    have hK1 := ih hj_lt hδ_pos hK
    have hδ1_pos : 0 < δ * ω ^ (1 + j) := mul_pos hδ_pos (opow_pos _ omega0_pos)
    have hK2 := ih hj_lt hδ1_pos hK1
    refine ⟨by rintro _ ⟨c, hc, y, _, rfl⟩; exact extStage0_nodeB (hK.1 c hc) (weaken y), ?_⟩
    intro p β G hqp hG
    refine ⟨by rintro _ ⟨u, hu, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
               exact incStage_of_extStage0 (extStage0_nodeB (hK.1 c hc) (weaken y)) (hG.1 u hu), ?_⟩
    intro p' α P hpp' hα_ge hα_lt hP
    have hstep2 := (hK2.2 hqp hG).2 hpp' hα_ge hα_lt hP
    have hproj : MultiStrongKF 2 0 (by omega) p' (psi2 (β + (δ * ω ^ (1 + j)) * ω ^ (1 + j)) α)
        (pair (fun v u => u v) P (pair (fun u c => c u) G
          (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 (j + 1))))) := by
      apply (MTest 2 0 (by omega)).project hstep2
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, y, hy, rfl⟩, rfl⟩, rfl⟩
      have hsub : ∃ y' : Tree (sig 0), j ≤ evalM 0 y' ∧
          stageRel 0 x (nodeB (nodeB c (weaken y')) (weaken y') u v) (nodeB c (weaken y) u v) := by
        have hk : j < evalM 0 y := lt_of_lt_of_le (lt_add_one j) hy
        clear hy
        induction y with
        | z =>
          rw [evalM_zero_tree] at hk
          exact False.elim ((not_lt_of_ge (zero_le (a := j))) hk)
        | s y =>
          rw [evalM_succ_tree] at hk
          refine ⟨y, Order.lt_add_one_iff.mp hk, ?_⟩
          intro ds c₀ q₀ hx hc₀ u₀ hu₀
          change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB (nodeB c (weaken y)) (weaken y) u v) x) ≤
            evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (.s (weaken y)) u v) x)
          have hdy : dy (fun e => nodeB e (weaken y)) c 1 = nodeB (nodeB c (weaken y)) (weaken y) := rfl
          rw [nodeB, evalStage_lim, evalM_lim_tree]
          exact hdy ▸ Ordinal.le_iSup
            (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => nodeB e (weaken y)) c (n + 1) u v) x)) 0
        | lim f ihf =>
          rw [evalM_lim_tree] at hk
          obtain ⟨b, bh⟩ := Ordinal.lt_iSup_iff.mp hk
          obtain ⟨y', hy', hrel⟩ := ihf (b + 1) bh
          refine ⟨y', hy', fun ds c₀ q₀ hx hc₀ u₀ hu₀ => ?_⟩
          change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB (nodeB c (weaken y')) (weaken y') u v) x) ≤
            evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (.lim fun n => weaken (f n)) u v) x)
          rw [nodeB, evalStage_lim, evalM_lim_tree]
          exact (hrel ds c₀ q₀ hx hc₀ u₀ hu₀).trans
            (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (weaken (f (n + 1))) u v) x)) b)
        | ask r _ => exact absurd r.isLt (by simp [sig])
      obtain ⟨y', hy', hrel⟩ := hsub
      exact ⟨nodeB (nodeB c (weaken y')) (weaken y') u v,
        ⟨v, hv, nodeB (nodeB c (weaken y')) (weaken y') u,
          ⟨u, hu, nodeB (nodeB c (weaken y')) (weaken y'),
            ⟨nodeB c (weaken y'), ⟨c, hc, y', hy', rfl⟩, y', hy', rfl⟩, rfl⟩, rfl⟩,
        hrel⟩
    have hle_exp : δ * ω ^ (1 + (j + 1)) ≤ (δ * ω ^ (1 + j)) * ω ^ (1 + j) := by
      rw [← add_assoc, opow_add_one, ← mul_assoc]
      exact mul_le_mul_right
        (by simpa [opow_one] using opow_le_opow_right omega0_pos (le_self_add (a := 1) (b := j))) _
    exact multiStrongKF_weaken hproj le_rfl (psi2_mono_left hα_lt (add_le_add le_rfl hle_exp))
  | limit lam hlim ih =>
    intro q δ K hδ_pos hK
    refine ⟨by rintro _ ⟨c, hc, y, _, rfl⟩; exact extStage0_nodeB (hK.1 c hc) (weaken y), ?_⟩
    intro p β G hqp hG
    refine ⟨by rintro _ ⟨u, hu, _, ⟨c, hc, y, _, rfl⟩, rfl⟩
               exact incStage_of_extStage0 (extStage0_nodeB (hK.1 c hc) (weaken y)) (hG.1 u hu), ?_⟩
    intro p' α P hpp' hα_ge hα_lt hP
    let Q := pair (fun v u => u v) P (pair (fun u c => c u) G
      (pair (fun c t => nodeB c (weaken t)) K (aboveK 0 lam)))
    have hsub : ∀ j : Set.Iio lam,
        PartK 0 (MTest 2 0 (by omega)).r (MTest 2 0 (by omega)).R Q p'
          (psi2 (β + δ * ω ^ (1 + j.val)) α) := by
      intro j
      have hKj := ih j.val j.2 (j.2.trans hi) hδ_pos hK
      refine ⟨_, (hKj.2 hqp hG).2 hpp' hα_ge hα_lt hP, ?_⟩
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, y, j.2.le.trans hy, rfl⟩, rfl⟩, rfl⟩,
        (MTest 2 0 (by omega)).refl x _⟩
    haveI : Nonempty (Set.Iio lam) := ⟨⟨0, hlim.pos⟩⟩
    have hjoin : MultiStrongKF 2 0 (by omega) p'
        (⨆ j : Set.Iio lam, psi2 (β + δ * ω ^ (1 + j.val)) α) Q := by
      refine (MTest 2 0 (by omega)).join ⟨p', le_rfl, _, hsub ⟨0, hlim.pos⟩⟩ ?_
      intro a _ pa _ z hz _
      obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hz
      exact ⟨p', pa, _, hj, hsub j⟩
    let f : O → O := fun x => β + δ * ω ^ (1 + x)
    have hf_norm : Order.IsNormal f :=
      ((isNormal_add_right β).comp (isNormal_mul_right hδ_pos)).comp
        ((isNormal_opow one_lt_omega0).comp (isNormal_add_right 1))
    have hle : psi2 (β + δ * ω ^ (1 + lam)) α ≤
        ⨆ j : Set.Iio lam, psi2 (β + δ * ω ^ (1 + j.val)) α := by
      apply psi2_limit_le_iSup hα_lt
      intro _ _ _ u hu _
      change u < f lam at hu
      rw [hf_norm.apply_of_isSuccLimit hlim] at hu
      obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hu
      exact ⟨j, hj⟩
    exact multiStrongKF_weaken hjoin le_rfl hle

private abbrev slot0 : Fin (sig 1).length := newSlot (sig 0)

private theorem evalM_evalStage_foldReqB_zero_gt
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0)) (x : Tree (sig 0))
    (t₀ : Tree (sig 1)) {c₁ : C (sig 1)}
    (hc₁ : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₁ g v) x))
    {g : U (sig 1)}
    (hg : ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x))
    (v : Tree (sig 1)) :
    evalM 0 (evalStage 0 ds c₀ u₀ (c₁ g v) x) <
      evalM 0 (evalStage 0 ds c₀ u₀ (((canonEnv 1).R.alg slot0).b c₁ t₀ g v) x) := by
  let H0 := fun a e => nodeB e ((canonEnv 1).R.liftReply slot0 a)
  have hfold : ∀ (t : Tree (sig 1)) {c' : C (sig 1)},
      (∀ g', (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g' w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (g' w) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c' g' w) x)) →
      ∀ {g' : U (sig 1)},
        (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g' w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (c' g' w) x) <
          evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' t g' w) x) := by
    intro t
    induction t with
    | z =>
      intro c' hc' g' hg' w
      rw [foldReqB]; dsimp only; rw [evalStage_ask_new]
      exact evalM_evalStage_nodeB_gt _ hc' hg' w
    | s t ih =>
      intro c' hc' g' hg' w
      have hc1 : ∀ g₁, (∀ y, evalM 0 (evalStage 0 ds c₀ u₀ y x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ y) x)) →
          ∀ y, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ y) x) <
            evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' t g₁ y) x) :=
        fun g₁ hg₁ y => (hc' g₁ hg₁ y).trans (ih hc' hg₁ y)
      have hstep := (ih hc' hg' w).trans (ih hc1 hg' w)
      have hdy : dy (fun e => foldReqB slot0 H0 e t) c' 1 =
          foldReqB slot0 H0 (foldReqB slot0 H0 c' t) t := rfl
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact hstep.trans_le
        (hdy ▸ Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => foldReqB slot0 H0 e t) c' (n + 1) g' w) x)) 0)
    | lim f ih =>
      intro c' hc' g' hg' w
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact (ih 1 hc' hg' w).trans_le
        (Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' (f (n + 1)) g' w) x)) 0)
    | ask i f ih =>
      intro c' hc' g' hg' w
      have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i (by simp [sig])
      subst heq; rw [foldReqB, evalStage_ask_new]
      exact ih _ hc' hg' w
  rw [Ready.alg]
  exact hfold t₀ hc₁ hg v

theorem evalM_evalStage_nodeB_weaken_le_zeroK_one
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0)) (x : Tree (sig 0))
    {c₁ : C (sig 1)}
    (hc₁ : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₁ g v) x))
    {g : U (sig 1)}
    (hg : ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x))
    (y : Tree (sig 1)) :
    evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c₁ (weaken x) g y) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (zeroK 1 c₁ g y) x) := by
  let H0 := fun a e => nodeB e ((canonEnv 1).R.liftReply slot0 a)
  have hfold : ∀ (t : Tree (sig 1)) {c' : C (sig 1)},
      (∀ g', (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g' w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (g' w) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c' g' w) x)) →
      ∀ {g' : U (sig 1)},
        (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g' w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c' (weaken x) g' w) x) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' t g' w) x) := by
    intro t
    induction t with
    | z =>
      intro c' _ g' _ w
      rw [foldReqB]; dsimp only; rw [evalStage_ask_new]; rfl
    | s t ih =>
      intro c' hc' g' hg' w
      let c₂ : C (sig 1) := foldReqB slot0 H0 c' t
      have hc₂ : ∀ g₁, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) x)) →
          ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g₁ v) x) := by
        intro g₁ hg₁ v
        have hgt := evalM_evalStage_foldReqB_zero_gt ds c₀ u₀ x t hc' hg₁ v
        rw [Ready.alg] at hgt
        exact (hc' g₁ hg₁ v).trans hgt
      have h2 : evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g' w) x) <
          evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c₂ t g' w) x) := by
        have hgt := evalM_evalStage_foldReqB_zero_gt ds c₀ u₀ x t hc₂ hg' w
        rw [Ready.alg] at hgt
        exact hgt
      have hdy : dy (fun e => foldReqB slot0 H0 e t) c' 1 = foldReqB slot0 H0 c₂ t := rfl
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact ((ih hc' hg' w).trans h2.le).trans
        (hdy ▸ Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => foldReqB slot0 H0 e t) c' (n + 1) g' w) x)) 0)
    | lim f ih =>
      intro c' hc' g' hg' w
      rw [foldReqB, evalStage_lim, evalM_lim_tree]
      exact (ih 1 hc' hg' w).trans
        (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB slot0 H0 c' (f (n + 1)) g' w) x)) 0)
    | ask i f ih =>
      intro c' hc' g' hg' w
      have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i (by simp [sig])
      subst heq; rw [foldReqB, evalStage_ask_new]
      exact ih _ hc' hg' w
  change evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c₁ (weaken x) g y) x) ≤
    evalM 0 (evalStage 0 ds c₀ u₀ (((canonEnv 1).R.alg slot0).b c₁ y g y) x)
  rw [Ready.alg]
  exact hfold y hc₁ hg y

theorem stageRel_nodeB_zero_le_zeroK_one {c₁ : C (sig 1)} (hc₁ : ExtStage0 c₁)
    {g : U (sig 1)} (hg : IncStage 0 g) (x : Tree (sig 0)) (y : Tree (sig 1)) :
    stageRel 0 x (nodeB c₁ .z g y) (zeroK 1 c₁ g y) := fun ds c₀ q hx hc₀ u₀ hu₀ =>
  (stageRel_nodeB_zero_le_weaken hc₁ hg x x y ds c₀ q hx hc₀ u₀ hu₀).trans
    (evalM_evalStage_nodeB_weaken_le_zeroK_one ds c₀ u₀ x
      (hc₁ ds c₀ q x hx hc₀ u₀ hu₀) (hg ds c₀ q x hx hc₀ u₀ hu₀) y)

/-- Hull-gap upgrade on `GoodU`: `GoodU 0 (ΩN 1) G → GoodU 0 (psiN 2 1 0) G`. -/
theorem goodU_omegaN_one_to_psiN_zero {G : Fam (U (sig 1))}
    (hG : GoodU 0 (ΩN 1) G) : GoodU 0 (psiN 2 1 0) G := by
  refine ⟨hG.1, fun p α P _ hα_ge hα_lt hP => ?_⟩
  let Q := pair (fun v u => u v) P G
  have hbase : MultiStrongKF 2 0 (by omega) p (psi2 (ΩN 1) α) Q :=
    hG.2 (zero_le (a := p)) hα_ge hα_lt hP
  have hE : E (psi2 (ΩN 1) α) := psi2_E (ΩN 1) hα_lt
  refine (MTest 2 0 (by omega)).join ⟨p, le_rfl, psi2 (ΩN 1) α, Q, hbase,
    fun x _ v hv => ⟨v, hv, (MTest 2 0 (by omega)).refl x v⟩⟩ ?_
  intro a ea pa ha_lt z hz cz
  have hz_lt : z < psi2 (ΩN 1) α := by
    induction cz with
    | old hlt => exact (hlt.trans ha_lt).trans (hα_ge.trans_lt (psi2_spec (ΩN 1) hα_lt).1)
    | c hc =>
      simp only [List.mem_singleton] at hc; subst hc
      exact False.elim (hz.not_ge (psi2_spec (psiN 2 1 0) hα_lt).2.1.le)
    | add _ _ ih1 ih2 =>
      exact plus hE (ih1 (le_self_add.trans_lt hz)) (ih2 (le_add_self.trans_lt hz))
    | exp _ ih =>
      exact pow hE (ih ((right_le_opow _ one_lt_omega0).trans_lt hz))
    | @app f u hf hu _ =>
      have hfs : fsN 2 0 = [psiN 2 1] := rfl
      rw [hfs, List.mem_singleton] at hf; subst hf
      rcases lt_psi2_of_psiN_lt hz with hle | hu_lt
      · exact hle.trans_lt (psi2_spec (ΩN 1) hα_lt).1
      · have hu_lt_a : u < a := by
          have haux : ∀ {w}, GenHull [baseN 2] (fsN 2 0) a w → w < psiN 2 1 0 → w < a := by
            intro w hw hwl
            induction hw with
            | old hlt => exact hlt
            | c hc =>
              simp only [List.mem_singleton] at hc; subst hc
              exact False.elim (hwl.not_ge (psiN_spec 2 1 0).2.1.le)
            | add _ _ ih1 ih2 =>
              exact plus ea (ih1 (le_self_add.trans_lt hwl)) (ih2 (le_add_self.trans_lt hwl))
            | exp _ ih =>
              exact pow ea (ih ((right_le_opow _ one_lt_omega0).trans_lt hwl))
            | @app f' v hf' _ _ =>
              have hfs' : fsN 2 0 = [psiN 2 1] := rfl
              rw [hfs', List.mem_singleton] at hf'; subst hf'
              exact False.elim (hwl.not_ge (psiN_mono_two_one (zero_le (a := v))))
          exact haux hu hu_lt
        have hu_lt_Ω1 : u < ΩN 1 := hu_lt_a.trans ha_lt
        have hlt_psi : psiN 2 1 u < psiN 2 1 (ΩN 1) :=
          psiN_lt_of_hull hu_lt_Ω1 (GenHull.old (hu_lt_Ω1.trans (psiN_spec 2 1 (ΩN 1)).1))
        exact hlt_psi.trans_le (psi2_mono_right hα_lt hα_ge)
  exact ⟨p, pa, psi2 (ΩN 1) α, hz_lt, Q, hbase,
    fun x _ v hv => ⟨v, hv, (MTest 2 0 (by omega)).refl x v⟩⟩

/-- **`zeroK 1` Reflection-Shift Upgrade (`+ ΩN 1`):**
Whenever `β + ΩN 1 ≤ psiN 2 1 β`, `zeroK 1` upgrades any `GoodC 0 1` family `K` and
`GoodU 0 β` family `G` to `GoodU 0 (β + ΩN 1)`. -/
theorem goodU_zeroK_add_omegaN_one {β : O} {G : Fam (U (sig 1))} {K : Fam (C (sig 1))}
    (hβ_safe : β + ΩN 1 ≤ psiN 2 1 β) (hG : GoodU 0 β G) (hK : GoodC 0 1 K) :
    GoodU 0 (β + ΩN 1) (pair (fun u c => c u) G (fun d => ∃ c, K c ∧ d = zeroK 1 c)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩
    exact incStage_of_extStage0 (extStage0_zeroK_one (hK.1 c hc)) (hG.1 u hu)
  · intro p α P _ hα_ge hα_lt hP
    let Q := pair (fun v u => u v) P
      (pair (fun u c => c u) G (fun d => ∃ c, K c ∧ d = zeroK 1 c))
    have hq_part : ∀ q : O, p ≤ q → q < ΩN 1 →
        MultiStrongKF 2 0 (by omega) q (psi2 (β + ω ^ (1 + q)) α) Q := by
      intro q hpq hq_lt
      have hB := goodC_aboveB q hq_lt zero_lt_one hK
      have hU := hB.2 (zero_le (a := q)) (goodU_weaken hG (zero_le (a := q)) le_rfl)
      have hF := hU.2 le_rfl hα_ge hα_lt (multiStrongKF_weaken hP hpq le_rfl)
      rw [one_mul] at hF
      apply (MTest 2 0 (by omega)).project hF
      rintro x hx _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
      refine ⟨nodeB c (weaken x) u v,
        ⟨v, hv, nodeB c (weaken x) u,
          ⟨u, hu, nodeB c (weaken x), ⟨c, hc, x, hx, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      intro ds c₀ q₀ hx₀ hc₀ u₀ hu₀
      exact evalM_evalStage_nodeB_weaken_le_zeroK_one ds c₀ u₀ x
        (hK.1 c hc ds c₀ q₀ x hx₀ hc₀ u₀ hu₀) (hG.1 u hu ds c₀ q₀ x hx₀ hc₀ u₀ hu₀) v
    have hbase : PartK 0 (MTest 2 0 (by omega)).r (MTest 2 0 (by omega)).R Q p
        (psi2 (β + ω ^ ((1 : O) + 0)) α) := by
      by_cases hp_lt : p < ΩN 1
      · refine ⟨Q, multiStrongKF_weaken (hq_part p le_rfl hp_lt) le_rfl
          (psi2_mono_left hα_lt (add_le_add_right (opow_le_opow_right omega0_pos
            (add_le_add_right (zero_le (a := p)) (1 : O))) β)),
          fun x _ v hv => ⟨v, hv, (MTest 2 0 (by omega)).refl x v⟩⟩
      · refine ⟨Q, ?_, fun x _ v hv => ⟨v, hv, (MTest 2 0 (by omega)).refl x v⟩⟩
        intro m
        refine (stageT 2 0 (by omega) m).join
          ⟨p, le_rfl, 0, P, (stageT 2 0 (by omega) m).weaken (hP m) le_rfl (zero_le (a := α)),
            fun x hx _ _ => False.elim ((evalM_lt_omegaN_succ 0 x).not_ge ((not_lt.mp hp_lt).trans hx))⟩ ?_
        intro a _ pa ha_lt _ _ _
        exact False.elim (ha_lt.not_ge ((not_lt.mp hp_lt).trans pa.le))
    refine (MTest 2 0 (by omega)).join ⟨p, le_rfl, _, hbase⟩ ?_
    intro a ea pa ha_lt z hz cz
    have hfind : ∃ q : O, p ≤ q ∧ q < a ∧ z < psi2 (β + ω ^ (1 + q)) α := by
      induction cz with
      | old hlt =>
        refine ⟨p, le_rfl, pa, ?_⟩
        exact (hlt.trans ha_lt).trans (hα_ge.trans_lt (psi2_spec _ hα_lt).1)
      | c hc =>
        simp only [List.mem_singleton] at hc; subst hc
        exact False.elim (hz.not_ge (psi2_spec (β + ΩN 1) hα_lt).2.1.le)
      | add _ _ ih1 ih2 =>
        obtain ⟨q₁, hp1, h1a, hz1⟩ := ih1 (le_self_add.trans_lt hz)
        obtain ⟨q₂, hp2, h2a, hz2⟩ := ih2 (le_add_self.trans_lt hz)
        let q := max q₁ q₂
        have hq_le1 : psi2 (β + ω ^ (1 + q₁)) α ≤ psi2 (β + ω ^ (1 + q)) α :=
          psi2_mono_left hα_lt (add_le_add_right (opow_le_opow_right omega0_pos
            (add_le_add_right (le_max_left q₁ q₂) 1)) β)
        have hq_le2 : psi2 (β + ω ^ (1 + q₂)) α ≤ psi2 (β + ω ^ (1 + q)) α :=
          psi2_mono_left hα_lt (add_le_add_right (opow_le_opow_right omega0_pos
            (add_le_add_right (le_max_right q₁ q₂) 1)) β)
        exact ⟨q, hp1.trans (le_max_left q₁ q₂), max_lt h1a h2a,
          plus (psi2_E _ hα_lt) (hz1.trans_le hq_le1) (hz2.trans_le hq_le2)⟩
      | exp _ ih =>
        obtain ⟨q, hpq, hqa, hzq⟩ := ih ((right_le_opow _ one_lt_omega0).trans_lt hz)
        exact ⟨q, hpq, hqa, pow (psi2_E _ hα_lt) hzq⟩
      | @app f u hf hu _ =>
        have hfs : fsN 2 0 = [psiN 2 1] := rfl
        rw [hfs, List.mem_singleton] at hf; subst hf
        rcases lt_psi2_of_psiN_lt hz with hle | hu_lt
        · exact ⟨p, le_rfl, pa, hle.trans_lt (psi2_spec _ hα_lt).1⟩
        · obtain ⟨r, hra, hur⟩ := genHull_lt_add_omegaN_one ea ha_lt hu_lt hu
          let q := max p r
          have hqa : q < a := max_lt pa hra
          have hr_le : r ≤ ω ^ ((1 : O) + q) :=
            (le_max_right p r).trans ((le_add_self (a := q) (b := (1 : O))).trans (right_le_opow _ one_lt_omega0))
          have hu_lt_q : u < β + ω ^ ((1 : O) + q) :=
            hur.trans_le (add_le_add_right hr_le β)
          have hu_lt_γ : u < psi2 (β + ω ^ ((1 : O) + q)) α :=
            hu_lt.trans_le (hβ_safe.trans ((psiN_mono_two_one le_self_add).trans (psi2_mono_right hα_lt hα_ge)))
          have hspec := psi2_spec (β + ω ^ ((1 : O) + q)) hα_lt
          obtain ⟨c, hc_gt, hc_lt, hc_ref⟩ :=
            hspec.2.2.sub hu_lt_q (GenHull.old hu_lt_γ) (hα_ge.trans_lt hspec.1)
          exact ⟨q, le_max_left p r, hqa, (genPsi_le hc_gt hc_ref).trans_lt hc_lt⟩
    obtain ⟨q, hpq, hqa, hzq⟩ := hfind
    exact ⟨q, hqa, psi2 (β + ω ^ (1 + q)) α, hzq, Q, hq_part q hpq (hqa.trans ha_lt),
      fun x _ v hv => ⟨v, hv, (MTest 2 0 (by omega)).refl x v⟩⟩

/-- Benchmark ceiling `B0 := psiN 2 1 (psiN 2 1 0)` for the `StepC` shift algebra. -/
noncomputable abbrev B0 : O := psiN 2 1 (psiN 2 1 0)

/-- Bounded `C (sig 1)` shift strength below `B0`: advances `β = 0` to `psiN 2 1 0`
and advances every `β ∈ [psiN 2 1 0, B0)` with `β + δ < B0` to `β + δ`. -/
def StepC (δ : O) (K : Fam (C (sig 1))) : Prop :=
  (∀ c, K c → ExtStage0 c) ∧
  (∀ ⦃G : Fam (U (sig 1))⦄, GoodU 0 0 G → GoodU 0 (psiN 2 1 0) (pair (fun u c => c u) G K)) ∧
  (∀ ⦃β : O⦄ ⦃G : Fam (U (sig 1))⦄, psiN 2 1 0 ≤ β → β + δ < B0 →
    GoodU 0 β G → GoodU 0 (β + δ) (pair (fun u c => c u) G K))

/-- Base `StepC` instance: `zeroK 1 (muK 1)` satisfies `StepC (ΩN 1)`. -/
theorem stepC_zeroK_muK : StepC (ΩN 1) (ConeDownCrossLevelBridge.one (zeroK 1 (muK 1))) := by
  have hmap : ConeDownCrossLevelBridge.one (zeroK 1 (muK 1)) =
      (fun d => ∃ c, ConeDownCrossLevelBridge.one (muK 1) c ∧ d = zeroK 1 c) := by
    ext d; simp [ConeDownCrossLevelBridge.one]
  refine ⟨by rintro _ rfl; exact extStage0_zeroK_one extStage0_muK_one, ?_, ?_⟩
  · intro G hG
    rw [hmap]
    have h0 := goodU_zeroK_add_omegaN_one (β := 0) (by
      rw [zero_add]; exact (psiN_spec 2 1 0).1.le) hG goodC_muK_one
    rw [zero_add] at h0
    exact goodU_omegaN_one_to_psiN_zero h0
  · intro β G hβ_ge hβ_lt hG
    rw [hmap]
    exact goodU_zeroK_add_omegaN_one
      (hβ_lt.le.trans (psiN_mono_two_one hβ_ge)) hG goodC_muK_one

/-- `nodeB · .z` multiplies any `StepC δ` shift by `ω` (and also upgrades `β = 0` to
`psiN 2 1 0 + δ * ω`). -/
theorem goodU_nodeB_zero_of_stepC {δ : O} {K : Fam (C (sig 1))}
    (hδ_pos : 0 < δ) (hδ_lt : psiN 2 1 0 + δ * ω < B0) (hK : StepC δ K) :
    (∀ ⦃G : Fam (U (sig 1))⦄, GoodU 0 0 G →
      GoodU 0 (psiN 2 1 0 + δ * ω)
        (pair (fun u c => c u) G (fun d => ∃ c, K c ∧ d = nodeB c .z))) ∧
    StepC (δ * ω) (fun d => ∃ c, K c ∧ d = nodeB c .z) := by
  have hfrom : ∀ (β₀ : O) (hβ₀ : psiN 2 1 0 ≤ β₀) (hβ₀_lt : β₀ + δ * ω < B0)
      {G₀ G : Fam (U (sig 1))},
      GoodU 0 β₀ G₀ → (∀ u, G u → IncStage 0 u) →
      (∀ u, G u → ∀ c, K c → G₀ (c u)) →
      GoodU 0 (β₀ + δ * ω) (pair (fun u c => c u) G (fun d => ∃ c, K c ∧ d = nodeB c .z)) := by
    intro β₀ hβ₀ hβ₀_lt G₀ G hG₀ hGinc hstep0
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩
      exact incStage_of_extStage0 (extStage0_nodeB (hK.1 c hc) .z) (hGinc u hu)
    · intro p α P _ hα_ge hα_lt hP
      let Q := pair (fun v u => u v) P (pair (fun u c => c u) G (fun d => ∃ c, K c ∧ d = nodeB c .z))
      have hiter : ∀ j : ℕ, ∃ G' : Fam (U (sig 1)),
          GoodU 0 (β₀ + δ * (j : O)) G' ∧ (∀ u, G u → ∀ c, K c → G' (c^[j + 1] u)) := by
        intro j
        induction j with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, add_zero]
          exact ⟨G₀, hG₀, hstep0⟩
        | succ j ih =>
          obtain ⟨G', hG', hmem⟩ := ih
          have hlt_j : (β₀ + δ * (j : O)) + δ < B0 := by
            have heq : (β₀ + δ * (j : O)) + δ = β₀ + δ * ((j + 1 : ℕ) : O) := by
              rw [add_assoc, Nat.cast_succ, mul_add, mul_one]
            rw [heq]
            exact ((isNormal_add_right β₀).strictMono
              ((isNormal_mul_right hδ_pos).strictMono (Ordinal.natCast_lt_omega0 (j + 1)))).trans hβ₀_lt
          rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
          refine ⟨pair (fun u c => c u) G' K, hK.2.2 (hβ₀.trans le_self_add) hlt_j hG', ?_⟩
          intro u hu c hc
          rw [Function.iterate_succ_apply']
          exact ⟨c^[j + 1] u, hmem u hu c hc, c, hc, rfl⟩
      have hsub : ∀ n : ℕ, PartK 0 (MTest 2 0 (by omega)).r (MTest 2 0 (by omega)).R Q p
          (psi2 (β₀ + δ * ((2 ^ (n + 1) - 1 : ℕ) : O)) α) := by
        intro n
        obtain ⟨G', hG', hmem⟩ := hiter (2 ^ (n + 1) - 1)
        refine ⟨pair (fun v u => u v) P G', ?_, ?_⟩
        · exact hG'.2 (zero_le (a := p)) hα_ge hα_lt hP
        rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
        have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
        have heq : 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) := Nat.sub_add_cancel hpos
        have hmem' : G' (dy c u (n + 1)) := by
          have h1 := hmem u hu c hc
          rw [heq] at h1
          exact h1
        refine ⟨dy c u (n + 1) v, ⟨v, hv, dy c u (n + 1), hmem', rfl⟩, ?_⟩
        intro ds c₀ q₀ hx hc₀ u₀ hu₀
        rw [nodeB, evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy c u (j + 1) v) x)) n
      have hjoin : MultiStrongKF 2 0 (by omega) p
          (⨆ n : ℕ, psi2 (β₀ + δ * ((2 ^ (n + 1) - 1 : ℕ) : O)) α) Q := by
        refine (MTest 2 0 (by omega)).join ⟨p, le_rfl, _, hsub 0⟩ ?_
        intro a _ pa _ z hz _
        obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hz
        exact ⟨p, pa, _, hn, hsub n⟩
      have hle : psi2 (β₀ + δ * ω) α ≤ ⨆ n : ℕ, psi2 (β₀ + δ * ((2 ^ (n + 1) - 1 : ℕ) : O)) α := by
        apply psi2_limit_le_iSup hα_lt
        intro _ _ _ u hu _
        have hnorm := (isNormal_add_right β₀).comp (isNormal_mul_right hδ_pos)
        obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hu
        have hlt_pow : (2 ^ j : ℕ) < 2 ^ (j + 2) - 1 := by
          have h1 : 2 ^ j + 1 < 2 ^ (j + 2) := by
            have h4 : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
            have hge1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
            omega
          omega
        exact ⟨j + 1, hj.trans (hnorm.strictMono (by exact_mod_cast hlt_pow))⟩
      exact multiStrongKF_weaken hjoin le_rfl hle
  have hzero : ∀ ⦃G : Fam (U (sig 1))⦄, GoodU 0 0 G →
      GoodU 0 (psiN 2 1 0 + δ * ω)
        (pair (fun u c => c u) G (fun d => ∃ c, K c ∧ d = nodeB c .z)) :=
    fun G hG => hfrom (psiN 2 1 0) le_rfl hδ_lt (hK.2.1 hG) hG.1
      (fun u hu c hc => ⟨u, hu, c, hc, rfl⟩)
  refine ⟨hzero, by rintro _ ⟨c, hc, rfl⟩; exact extStage0_nodeB (hK.1 c hc) .z,
    fun G hG => goodU_weaken (hzero hG) le_rfl le_self_add, ?_⟩
  intro β G hβ_ge hβ_lt hG
  have h1lt : β + δ < B0 :=
    ((isNormal_add_right β).strictMono
      (by simpa [mul_one] using (isNormal_mul_right hδ_pos).strictMono one_lt_omega0)).trans hβ_lt
  have hsum : β + δ + δ * ω = β + δ * ω := by
    calc β + δ + δ * ω = β + (δ * 1 + δ * ω) := by rw [add_assoc, mul_one]
      _ = β + δ * (1 + ω) := by rw [← mul_add]
      _ = β + δ * ω := by rw [Ordinal.one_add_omega0]
  have hstep := hfrom (β + δ) (hβ_ge.trans le_self_add) (hsum ▸ hβ_lt)
    (hK.2.2 hβ_ge h1lt hG) hG.1 (fun u hu c hc => ⟨u, hu, c, hc, rfl⟩)
  exact goodU_weaken hstep le_rfl hsum.ge

end UnrestrictedGoodUC

/-! ### Section 4: `stageRel 0` Extraction of `(seedK 2)^[k] .z` Inside `pendingK 2 0 .z` -/

section StageRelSeedKTwo

/-- Helper: `readScoped (zeroK 1) c₁ T g₁ y₁` strictly advances `T ↦ .s T` under `evalStage 0`. -/
theorem evalM_evalStage_readScoped_lt_s
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0)) (x : Tree (sig 0))
    (T : Tree (sig 2)) {c₁ : C (sig 1)}
    (hc₁ : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₁ g v) x))
    {g₁ : U (sig 1)}
    (hg₁ : ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) x))
    (y₁ : Tree (sig 1)) :
    evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ T g₁ y₁) x) <
      evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s T) g₁ y₁) x) := by
  let c₂ : C (sig 1) := readScoped (zeroK 1) c₁ T
  have hc₂ : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g v) x) :=
    fun g hg v => (hc₁ g hg v).trans
      ((lt_add_one _).trans_le (evalM_evalStage_readScoped_ge_pub ds c₀ u₀ x T hc₁ hg v))
  have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g₁ y₁) x) <
      evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₂ T g₁ y₁) x) :=
    (lt_add_one _).trans_le (evalM_evalStage_readScoped_ge_pub ds c₀ u₀ x T hc₂ hg₁ y₁)
  have hdy : dy (fun d => readScoped (zeroK 1) d T) c₁ 1 = readScoped (zeroK 1) c₂ T := rfl
  change evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g₁ y₁) x) <
    evalM 0 (evalStage 0 ds c₀ u₀ (Tree.lim (fun n => dy (fun d => readScoped (zeroK 1) d T) c₁ n g₁ y₁)) x)
  rw [evalStage_lim, evalM_lim_tree]
  exact hstep.trans_le
    (hdy ▸ Ordinal.le_iSup
      (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun d => readScoped (zeroK 1) d T) c₁ (n + 1) g₁ y₁) x)) 0)

/-- Helper: `readScoped (zeroK 1) c₁ (nodeI t w)` dominates `readScoped (zeroK 1) c₁ (.s t)`
for EVERY `t w : Tree (sig 2)`. -/
theorem evalM_evalStage_readScoped_s_le_nodeI
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0)) (x : Tree (sig 0))
    {c₁ : C (sig 1)}
    (hc₁ : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₁ g v) x))
    {g₁ : U (sig 1)}
    (hg₁ : ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) x))
    (y₁ : Tree (sig 1)) (t w : Tree (sig 2)) :
    evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s t) g₁ y₁) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (nodeI t w) g₁ y₁) x) := by
  induction w generalizing t with
  | z => rfl
  | s w ih =>
    have h1 := ih t
    have h2 := (evalM_evalStage_readScoped_lt_s ds c₀ u₀ x (nodeI t w) hc₁ hg₁ y₁).le
    have h3 := ih (nodeI t w)
    have hdy : dy (fun d => nodeI d w) t 1 = nodeI (nodeI t w) w := rfl
    change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s t) g₁ y₁) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (Tree.lim (fun n => readScoped (zeroK 1) c₁ (dy (fun d => nodeI d w) t n) g₁ y₁)) x)
    rw [evalStage_lim, evalM_lim_tree]
    exact ((h1.trans h2).trans h3).trans
      (hdy ▸ Ordinal.le_iSup
        (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (dy (fun d => nodeI d w) t (n + 1)) g₁ y₁) x)) 0)
  | lim f ih =>
    change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s t) g₁ y₁) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (Tree.lim (fun n => readScoped (zeroK 1) c₁ (nodeI t (f n)) g₁ y₁)) x)
    rw [evalStage_lim, evalM_lim_tree]
    exact (ih 1 t).trans
      (Ordinal.le_iSup
        (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (nodeI t (f (n + 1))) g₁ y₁) x)) 0)
  | ask i f ih =>
    change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s t) g₁ y₁) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.ask i (fun a => nodeI t (f a))) g₁ y₁) x)
    by_cases hi : i.val < (sig 1).length
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      conv_rhs => rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      rw [ownerEnv_oldSlot]; dsimp only
      have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
      subst hj; rw [evalStage_ask_new]
      exact ih _ t
    · have heq : i = newSlot (sig 1) := eq_newSlot_of_not_old i hi
      subst heq
      conv_rhs => rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      rw [ownerEnv_newSlot]; dsimp only
      exact ih _ t

/-- Helper: `readScoped (zeroK 1) c₁ (seedK 2 t)` dominates `readScoped (zeroK 1) c₁ (.s t)`
for EVERY `t : Tree (sig 2)`. -/
theorem evalM_evalStage_readScoped_s_le_seedK_two
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0)) (x : Tree (sig 0))
    {c₁ : C (sig 1)}
    (hc₁ : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₁ g v) x))
    {g₁ : U (sig 1)}
    (hg₁ : ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) x))
    (y₁ : Tree (sig 1)) (t : Tree (sig 2)) :
    evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s t) g₁ y₁) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (seedK 2 t) g₁ y₁) x) := by
  have hfold : ∀ (r : Fin (sig 2).length) (H : (sig 2).get r → Tree (sig 2) → Tree (sig 2))
      (_hH : ∀ z d, evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s d) g₁ y₁) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (H z d) g₁ y₁) x))
      (d w : Tree (sig 2)),
      evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s d) g₁ y₁) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (foldReqI r H d w) g₁ y₁) x) := by
    intro r H hH d w
    induction w generalizing d with
    | z =>
      change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s d) g₁ y₁) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.ask r (fun a => H a d)) g₁ y₁) x)
      by_cases hr : r.val < (sig 1).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, r = oldSlot j := ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
        conv_rhs => rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
        rw [ownerEnv_oldSlot]; dsimp only
        have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
        subst hj; rw [evalStage_ask_new]; exact hH _ d
      · have heq : r = newSlot (sig 1) := eq_newSlot_of_not_old r hr
        subst heq
        conv_rhs => rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
        rw [ownerEnv_newSlot]; dsimp only; exact hH _ d
    | s w ih =>
      have h1 := ih d
      have h2 := (evalM_evalStage_readScoped_lt_s ds c₀ u₀ x (foldReqI r H d w) hc₁ hg₁ y₁).le
      have h3 := ih (foldReqI r H d w)
      have hdy : dy (fun u => foldReqI r H u w) d 1 = foldReqI r H (foldReqI r H d w) w := rfl
      change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s d) g₁ y₁) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (Tree.lim (fun n => readScoped (zeroK 1) c₁ (dy (fun u => foldReqI r H u w) d n) g₁ y₁)) x)
      rw [evalStage_lim, evalM_lim_tree]
      exact ((h1.trans h2).trans h3).trans
        (hdy ▸ Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (dy (fun u => foldReqI r H u w) d (n + 1)) g₁ y₁) x)) 0)
    | lim f ih =>
      change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s d) g₁ y₁) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (Tree.lim (fun n => readScoped (zeroK 1) c₁ (foldReqI r H d (f n)) g₁ y₁)) x)
      rw [evalStage_lim, evalM_lim_tree]
      exact (ih 1 d).trans
        (Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (foldReqI r H d (f (n + 1))) g₁ y₁) x)) 0)
    | ask i f ih =>
      change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s d) g₁ y₁) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.ask i (fun a => foldReqI r H d (f a))) g₁ y₁) x)
      by_cases hi : i.val < (sig 1).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        conv_rhs => rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
        rw [ownerEnv_oldSlot]; dsimp only
        have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
        subst hj; rw [evalStage_ask_new]; exact ih _ d
      · have heq : i = newSlot (sig 1) := eq_newSlot_of_not_old i hi
        subst heq
        conv_rhs => rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
        rw [ownerEnv_newSlot]; dsimp only; exact ih _ d
  have hready : ∀ {G : Config (sig 2)} (R : Ready G) (r : Fin (sig 2).length) (d w : Tree (sig 2)),
      evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s d) g₁ y₁) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ ((R.alg r).i d w) g₁ y₁) x) := by
    intro G R r
    induction hrv : r.val using Nat.strong_induction_on generalizing r with
    | h m ihm =>
      intro d w
      rw [Ready.alg]; simp only [reqAlgs]
      refine hfold r _ (fun z d' => ?_) d w
      split
      · exact evalM_evalStage_readScoped_s_le_nodeI ds c₀ u₀ x hc₁ hg₁ y₁ d' (R.liftReply r z)
      · rename_i j hj
        have hjlt : j < m := hrv ▸ R.wellTyped r j hj
        exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl d' (R.liftReply r z)
  change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.s t) g₁ y₁) x) ≤
    evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ ((algsK 2).i t t) g₁ y₁) x)
  unfold algsK boundedAlgs
  split
  · exact evalM_evalStage_readScoped_s_le_nodeI ds c₀ u₀ x hc₁ hg₁ y₁ t t
  · exact hready (canonEnv 2).R _ t t

/-- Helper: `readScoped (zeroK 1) c₁ (pendingK 2 0 .z)` dominates
`readScoped (zeroK 1) c₁ (dy (seedK 2) .z (n + 1))` for every `n : ℕ`. -/
theorem evalM_evalStage_readScoped_dy_seedK_le_pendingK_two
    (ds : List (Tree (sig 1))) (c₀ : C (sig 0)) (u₀ : U (sig 0)) (x : Tree (sig 0))
    {c₁ : C (sig 1)}
    (hc₁ : ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₁ g v) x))
    {g₁ : U (sig 1)}
    (hg₁ : ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ v) x))
    (y₁ : Tree (sig 1)) (n : ℕ) :
    evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (dy (seedK 2) .z (n + 1)) g₁ y₁) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (pendingK 2 0 .z) g₁ y₁) x) := by
  let E₁ : Tree (sig 2) → O := fun T => evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ T g₁ y₁) x)
  have hE1_lim : ∀ f : ℕ → Tree (sig 2), E₁ (.lim f) = ⨆ m : ℕ, E₁ (f (m + 1)) := fun f => by
    change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.lim f) g₁ y₁) x) = _
    rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
    rw [evalStage_lim, evalM_lim_tree]
  have hE1_ask : ∀ (i : Fin (sig 2).length) (f : (sig 2).get i → Tree (sig 2)),
      ∃ z : (sig 2).get i, E₁ (.ask i f) = E₁ (f z) := fun i f => by
    by_cases hi : i.val < (sig 1).length
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
      subst hj
      refine ⟨cast (oldSlot_get (newSlot (sig 0))).symm (cast (newSlot_get (sig 0)).symm x), ?_⟩
      change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.ask _ f) g₁ y₁) x) = _
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      rw [ownerEnv_oldSlot, evalStage_ask_new]; rfl
    · have heq : i = newSlot (sig 1) := eq_newSlot_of_not_old i hi
      subst heq
      refine ⟨cast (newSlot_get (sig 1)).symm y₁, ?_⟩
      change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (.ask _ f) g₁ y₁) x) = _
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      rw [ownerEnv_newSlot]; rfl
  have hseed_gt : ∀ t : Tree (sig 2), E₁ t < E₁ (seedK 2 t) := fun t =>
    (evalM_evalStage_readScoped_lt_s ds c₀ u₀ x t hc₁ hg₁ y₁).trans_le
      (evalM_evalStage_readScoped_s_le_seedK_two ds c₀ u₀ x hc₁ hg₁ y₁ t)
  -- `nodeF g₂ .z y₂ ≤ algsK 2 .f g₂ t y₂` under `E₁`
  have hnodeF_le_algsF : ∀ {g₂ : U (sig 2)}, (∀ v, E₁ v < E₁ (g₂ v)) →
      ∀ (t y : Tree (sig 2)), E₁ (nodeF g₂ .z y) ≤ E₁ ((algsK 2).f g₂ t y) := by
    have hgt_nodeF : ∀ {g' : U (sig 2)}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (g' v) < E₁ (nodeF g' .z v) := fun {g'} hg' v => by
      have hdy : dy g' v 1 = g' (g' v) := rfl
      rw [nodeF, hE1_lim]
      exact (hg' (g' v)).trans_le (hdy ▸ Ordinal.le_iSup (fun m => E₁ (dy g' v (m + 1))) 0)
    have hnodeF_gen : ∀ (t : Tree (sig 2)) {g' : U (sig 2)}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (nodeF g' .z v) ≤ E₁ (nodeF g' t v) := by
      intro t
      induction t with
      | z => intro _ _ _; exact le_rfl
      | s t ih =>
        intro g' hg' v
        have hinc1 : ∀ w, E₁ w < E₁ (nodeF g' t w) := fun w => (hg' w).trans ((hgt_nodeF hg' w).trans_le (ih hg' w))
        have hstep : E₁ (nodeF g' .z v) ≤ E₁ (nodeF (nodeF g' t) t v) :=
          (ih hg' v).trans ((hgt_nodeF hinc1 v).le.trans (ih hinc1 v))
        have hdy : dy (fun e => nodeF e t) g' 1 = nodeF (nodeF g' t) t := rfl
        conv_rhs => rw [nodeF, hE1_lim]
        exact hstep.trans (hdy ▸ Ordinal.le_iSup (fun m => E₁ (dy (fun e => nodeF e t) g' (m + 1) v)) 0)
      | lim f ih =>
        intro g' hg' v
        conv_rhs => rw [nodeF, hE1_lim]
        exact (ih 1 hg' v).trans (Ordinal.le_iSup (fun m => E₁ (nodeF g' (f (m + 1)) v)) 0)
      | ask i f ih =>
        intro g' hg' v
        conv_rhs => rw [nodeF]
        obtain ⟨z, hz⟩ := hE1_ask i (fun a => nodeF g' (f a) v)
        rw [hz]; exact ih z hg' v
    have hfoldF : ∀ (r : Fin (sig 2).length) (H : (sig 2).get r → U (sig 2) → U (sig 2))
        (_hH : ∀ z g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (nodeF g' .z v) ≤ E₁ (H z g' v))
        (t : Tree (sig 2)) {g' : U (sig 2)}, (∀ v, E₁ v < E₁ (g' v)) →
        ∀ v, E₁ (nodeF g' .z v) ≤ E₁ (foldReqF r H g' t v) := by
      intro r H hH t
      induction t with
      | z =>
        intro g' hg' v
        rw [foldReqF]
        obtain ⟨z, hz⟩ := hE1_ask r (fun a => H a g' v)
        rw [hz]; exact hH z g' hg' v
      | s t ih =>
        intro g' hg' v
        have hinc1 : ∀ w, E₁ w < E₁ (foldReqF r H g' t w) :=
          fun w => (hg' w).trans ((hgt_nodeF hg' w).trans_le (ih hg' w))
        have hstep : E₁ (nodeF g' .z v) ≤ E₁ (foldReqF r H (foldReqF r H g' t) t v) :=
          (ih hg' v).trans ((hgt_nodeF hinc1 v).le.trans (ih hinc1 v))
        have hdy : dy (fun e => foldReqF r H e t) g' 1 = foldReqF r H (foldReqF r H g' t) t := rfl
        rw [foldReqF, hE1_lim]
        exact hstep.trans (hdy ▸ Ordinal.le_iSup (fun m => E₁ (dy (fun e => foldReqF r H e t) g' (m + 1) v)) 0)
      | lim f ih =>
        intro g' hg' v
        rw [foldReqF, hE1_lim]
        exact (ih 1 hg' v).trans (Ordinal.le_iSup (fun m => E₁ (foldReqF r H g' (f (m + 1)) v)) 0)
      | ask i f ih =>
        intro g' hg' v
        rw [foldReqF]
        obtain ⟨z, hz⟩ := hE1_ask i (fun a => foldReqF r H g' (f a) v)
        rw [hz]; exact ih z hg' v
    have hreadyF : ∀ {G : Config (sig 2)} (R : Ready G) (r : Fin (sig 2).length) (t : Tree (sig 2))
        {g' : U (sig 2)}, (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (nodeF g' .z v) ≤ E₁ ((R.alg r).f g' t v) := by
      intro G R r
      induction hrv : r.val using Nat.strong_induction_on generalizing r with
      | h m ihm =>
        intro t g' hg' v
        rw [Ready.alg]; simp only [reqAlgs]
        refine hfoldF r _ (fun z g₁ hg₁ w => ?_) t hg' v
        split
        · exact hnodeF_gen (R.liftReply r z) hg₁ w
        · rename_i j hj
          have hjlt : j < m := hrv ▸ R.wellTyped r j hj
          exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) hg₁ w
    intro g₂ hg₂ t y
    unfold algsK boundedAlgs
    split
    · exact hnodeF_gen t hg₂ y
    · exact hreadyF (canonEnv 2).R _ t hg₂ y
  -- `c₂ g₂ y₂ < readScoped (zeroK 2) c₂ T₂ g₂ y₂` under `E₁`
  have hread2_gt : ∀ (T₂ : Tree (sig 3)) {c₂ : C (sig 2)},
      (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c₂ g' v)) →
      ∀ {g₂ : U (sig 2)}, (∀ v, E₁ v < E₁ (g₂ v)) → ∀ y₂,
        E₁ (c₂ g₂ y₂) < E₁ (readScoped (zeroK 2) c₂ T₂ g₂ y₂) := by
    have hnodeB2 : ∀ (t : Tree (sig 2)) {c' : C (sig 2)},
        (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c' g' v)) →
        ∀ {g' : U (sig 2)}, (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (c' g' v) < E₁ (nodeB c' t g' v) := by
      intro t
      induction t with
      | z =>
        intro c' hc' g' hg' v
        have hinc1 : ∀ w, E₁ w < E₁ (c' g' w) := fun w => (hg' w).trans (hc' g' hg' w)
        have hdy : dy c' g' 1 = c' (c' g') := rfl
        rw [nodeB, hE1_lim]
        exact (hc' (c' g') hinc1 v).trans_le (hdy ▸ Ordinal.le_iSup (fun m => E₁ (dy c' g' (m + 1) v)) 0)
      | s t ih =>
        intro c' hc' g' hg' v
        have hc2 : ∀ g₁, (∀ w, E₁ w < E₁ (g₁ w)) → ∀ w, E₁ (g₁ w) < E₁ (nodeB c' t g₁ w) :=
          fun g₁ hg₁ w => (hc' g₁ hg₁ w).trans (ih hc' hg₁ w)
        have hdy : dy (fun e => nodeB e t) c' 1 = nodeB (nodeB c' t) t := rfl
        rw [nodeB, hE1_lim]
        exact ((ih hc' hg' v).trans (ih hc2 hg' v)).trans_le
          (hdy ▸ Ordinal.le_iSup (fun m => E₁ (dy (fun e => nodeB e t) c' (m + 1) g' v)) 0)
      | lim f ih =>
        intro c' hc' g' hg' v
        rw [nodeB, hE1_lim]
        exact (ih 1 hc' hg' v).trans_le (Ordinal.le_iSup (fun m => E₁ (nodeB c' (f (m + 1)) g' v)) 0)
      | ask i f ih =>
        intro c' hc' g' hg' v
        rw [nodeB]
        obtain ⟨z, hz⟩ := hE1_ask i (fun a => nodeB c' (f a) g' v)
        rw [hz]; exact ih z hc' hg' v
    have hfoldB2 : ∀ (r : Fin (sig 2).length) (H : (sig 2).get r → C (sig 2) → C (sig 2))
        (_hH : ∀ z c', (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c' g' v)) →
          ∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (c' g' v) < E₁ (H z c' g' v))
        (t : Tree (sig 2)) {c' : C (sig 2)},
        (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c' g' v)) →
        ∀ {g' : U (sig 2)}, (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (c' g' v) < E₁ (foldReqB r H c' t g' v) := by
      intro r H hH t
      induction t with
      | z =>
        intro c' hc' g' hg' v
        rw [foldReqB]
        obtain ⟨z, hz⟩ := hE1_ask r (fun a => H a c' g' v)
        rw [hz]; exact hH z c' hc' g' hg' v
      | s t ih =>
        intro c' hc' g' hg' v
        have hc2 : ∀ g₁, (∀ w, E₁ w < E₁ (g₁ w)) → ∀ w, E₁ (g₁ w) < E₁ (foldReqB r H c' t g₁ w) :=
          fun g₁ hg₁ w => (hc' g₁ hg₁ w).trans (ih hc' hg₁ w)
        have hdy : dy (fun e => foldReqB r H e t) c' 1 = foldReqB r H (foldReqB r H c' t) t := rfl
        rw [foldReqB, hE1_lim]
        exact ((ih hc' hg' v).trans (ih hc2 hg' v)).trans_le
          (hdy ▸ Ordinal.le_iSup (fun m => E₁ (dy (fun e => foldReqB r H e t) c' (m + 1) g' v)) 0)
      | lim f ih =>
        intro c' hc' g' hg' v
        rw [foldReqB, hE1_lim]
        exact (ih 1 hc' hg' v).trans_le (Ordinal.le_iSup (fun m => E₁ (foldReqB r H c' (f (m + 1)) g' v)) 0)
      | ask i f ih =>
        intro c' hc' g' hg' v
        rw [foldReqB]
        obtain ⟨z, hz⟩ := hE1_ask i (fun a => foldReqB r H c' (f a) g' v)
        rw [hz]; exact ih z hc' hg' v
    have hreadyB2 : ∀ {G : Config (sig 2)} (R : Ready G) (r : Fin (sig 2).length) (t : Tree (sig 2))
        {c' : C (sig 2)}, (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c' g' v)) →
        ∀ {g' : U (sig 2)}, (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (c' g' v) < E₁ ((R.alg r).b c' t g' v) := by
      intro G R r
      induction hrv : r.val using Nat.strong_induction_on generalizing r with
      | h m ihm =>
        intro t c' hc' g' hg' v
        rw [Ready.alg]; simp only [reqAlgs]
        refine hfoldB2 r _ (fun z c₁ hc₁ g₁ hg₁ w => ?_) t hc' hg' v
        split
        · exact hnodeB2 (R.liftReply r z) hc₁ hg₁ w
        · rename_i j hj
          have hjlt : j < m := hrv ▸ R.wellTyped r j hj
          exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) hc₁ hg₁ w
    have hzero2 : ∀ {c' : C (sig 2)},
        (∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (c' g' v)) →
        ∀ {g' : U (sig 2)}, (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (c' g' v) < E₁ (zeroK 2 c' g' v) := by
      intro c' hc' g' hg' v
      change E₁ (c' g' v) < E₁ ((algsK 2).b c' v g' v)
      unfold algsK boundedAlgs
      split
      · exact hnodeB2 v hc' hg' v
      · exact hreadyB2 (canonEnv 2).R _ v hc' hg' v
    intro T₂
    induction T₂ with
    | z =>
      intro c₂ hc₂ g₂ hg₂ y₂
      rw [DotConeOwnerComposition.readScoped.eq_def]
      exact hzero2 hc₂ hg₂ y₂
    | s T₂ ih =>
      intro c₂ hc₂ g₂ hg₂ y₂
      have hc3 : ∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (readScoped (zeroK 2) c₂ T₂ g' v) :=
        fun g' hg' v => (hc₂ g' hg' v).trans (ih hc₂ hg' v)
      have hdy : dy (fun d => readScoped (zeroK 2) d T₂) c₂ 1 =
          readScoped (zeroK 2) (readScoped (zeroK 2) c₂ T₂) T₂ := rfl
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only; rw [hE1_lim]
      exact ((ih hc₂ hg₂ y₂).trans (ih hc3 hg₂ y₂)).trans_le
        (hdy ▸ Ordinal.le_iSup (fun m => E₁ (dy (fun d => readScoped (zeroK 2) d T₂) c₂ (m + 1) g₂ y₂)) 0)
    | lim f ih =>
      intro c₂ hc₂ g₂ hg₂ y₂
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only; rw [hE1_lim]
      exact (ih 1 hc₂ hg₂ y₂).trans_le
        (Ordinal.le_iSup (fun m => E₁ (readScoped (zeroK 2) c₂ (f (m + 1)) g₂ y₂)) 0)
    | ask i f ih =>
      intro c₂ hc₂ g₂ hg₂ y₂
      by_cases hi : i.val < (sig 2).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 2).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
        rw [ownerEnv_oldSlot]; dsimp only
        obtain ⟨z, hz⟩ := hE1_ask j (fun a => readScoped (zeroK 2) c₂ (f (cast (oldSlot_get j).symm a)) g₂ y₂)
        exact (ih _ hc₂ hg₂ y₂).trans_eq hz.symm
      · have heq : i = newSlot (sig 2) := eq_newSlot_of_not_old i hi
        subst heq
        rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
        rw [ownerEnv_newSlot]; dsimp only
        exact ih _ hc₂ hg₂ y₂
  have hmu2_ext : ∀ g', (∀ v, E₁ v < E₁ (g' v)) → ∀ v, E₁ (g' v) < E₁ (muK 2 g' v) := fun g' hg' v => by
    have h1 : E₁ (g' v) < E₁ (nodeF g' .z v) := by
      have hdy : dy g' v 1 = g' (g' v) := rfl
      rw [nodeF, hE1_lim]
      exact (hg' (g' v)).trans_le (hdy ▸ Ordinal.le_iSup (fun m => E₁ (dy g' v (m + 1))) 0)
    exact h1.trans_le (hnodeF_le_algsF hg' v v)
  have h1 : E₁ (dy (seedK 2) .z (n + 1)) ≤ E₁ (nodeF (seedK 2) .z .z) := by
    rw [nodeF, hE1_lim]
    exact Ordinal.le_iSup (fun m => E₁ (dy (seedK 2) .z (m + 1))) n
  have h2 : E₁ (nodeF (seedK 2) .z .z) ≤ E₁ (muK 2 (seedK 2) .z) :=
    hnodeF_le_algsF hseed_gt .z .z
  have h3 : E₁ (muK 2 (seedK 2) .z) < E₁ (pendingK 2 0 .z) :=
    hread2_gt (singleHead (canonEnv 2).R (canonEnv 2).o (canonEnv 2).h .z) hmu2_ext hseed_gt .z
  exact (h1.trans h2).trans h3.le

end StageRelSeedKTwo

/-! ### Section 5: Breaking `psiN 2 1 (psiN 2 1 0 + n)` at `n = 1` Alone (`psiN 2 1 (psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ ω))`) -/

section BreakingAtN1

private theorem mul_lt_of_E {a b c : O} (hc : E c) (ha : a < c) (hb : b < c) : a * b < c := by
  have h1 : a * b ≤ ω ^ a * ω ^ b :=
    mul_le_mul' (right_le_opow a one_lt_omega0) (right_le_opow b one_lt_omega0)
  rw [← opow_add] at h1
  exact h1.trans_lt (pow hc (plus hc ha hb))

theorem psiN_zero_lt_B0 : psiN 2 1 0 < B0 :=
  psiN_lt_of_hull ((omegaN_pos 1).trans (psiN_spec 2 1 0).1)
    (GenHull.old (((omegaN_pos 1).trans (psiN_spec 2 1 0).1).trans_le (psiN_mono_two_one (zero_le (a := psiN 2 1 0)))))

theorem omegaN_one_lt_B0 : ΩN 1 < B0 :=
  (psiN_spec 2 1 0).1.trans psiN_zero_lt_B0

theorem omega_opow_omega_lt_B0 : ω ^ (ω ^ ω) < B0 := by
  have hω : ω < B0 := (omega0_lt_omegaN_succ 0).trans omegaN_one_lt_B0
  exact pow (psiN_E 2 1 (psiN 2 1 0)) (pow (psiN_E 2 1 (psiN 2 1 0)) hω)

/-- Helper: `readScoped (zeroK 1) c ((seedK 2)^[k] .z)` multiplies any `StepC δ` shift by
`ω ^ (ω ^ k)` (and advances `β = 0` to `psiN 2 1 0 + δ * ω ^ (ω ^ k)`). -/
theorem stepC_readScoped_seedK_iter : ∀ (k : ℕ) {δ : O} {K : Fam (C (sig 1))},
    0 < δ → psiN 2 1 0 + δ * ω ^ (ω ^ (k : O)) < B0 → StepC δ K →
    (∀ ⦃G : Fam (U (sig 1))⦄, GoodU 0 0 G →
      GoodU 0 (psiN 2 1 0 + δ * ω ^ (ω ^ (k : O)))
        (pair (fun u c => c u) G (fun d => ∃ c, K c ∧ d = readScoped (zeroK 1) c ((seedK 2)^[k] .z)))) ∧
    StepC (δ * ω ^ (ω ^ (k : O)))
      (fun d => ∃ c, K c ∧ d = readScoped (zeroK 1) c ((seedK 2)^[k] .z))
  | 0, δ, K, hδ_pos, hδ_lt, hK => by
    simp only [Nat.cast_zero, opow_zero, opow_one, Function.iterate_zero, id_eq] at hδ_lt ⊢
    obtain ⟨h0, hS⟩ := goodU_nodeB_zero_of_stepC hδ_pos hδ_lt hK
    have hprojU : ∀ {β : O} {G : Fam (U (sig 1))},
        GoodU 0 β (pair (fun u c => c u) G (fun d => ∃ c, K c ∧ d = nodeB c .z)) →
        (∀ u, G u → IncStage 0 u) →
        GoodU 0 β (pair (fun u c => c u) G (fun d => ∃ c, K c ∧ d = readScoped (zeroK 1) c .z)) := by
      intro β G hG hGinc
      refine ⟨?_, fun p α P hp hα_ge hα_lt hP => ?_⟩
      · rintro _ ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩
        exact incStage_of_extStage0 (extStage0_readScoped_one (hK.1 c hc) .z) (hGinc u hu)
      · apply (MTest 2 0 (by omega)).project (hG.2 hp hα_ge hα_lt hP)
        rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
        refine ⟨nodeB c .z u v, ⟨v, hv, nodeB c .z u, ⟨u, hu, nodeB c .z, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        exact stageRel_nodeB_zero_le_zeroK_one (hK.1 c hc) (hGinc u hu) x v
    refine ⟨fun G hG => hprojU (h0 hG) hG.1,
      by rintro _ ⟨c, hc, rfl⟩; exact extStage0_readScoped_one (hK.1 c hc) .z,
      fun G hG => hprojU (hS.2.1 hG) hG.1,
      fun β G hβ_ge hβ_lt hG => hprojU (hS.2.2 hβ_ge hβ_lt hG) hG.1⟩
  | k + 1, δ, K, hδ_pos, hδ_lt, hK => by
    let θ : O := ω ^ (ω ^ (k : O))
    have hθ_pos : 0 < θ := opow_pos _ omega0_pos
    have hθ_pow : θ ^ ω = ω ^ (ω ^ ((k + 1 : ℕ) : O)) := by
      dsimp only [θ]
      rw [← opow_mul, Nat.cast_succ, opow_add_one]
    have hδ_lt_pow : psiN 2 1 0 + δ * θ ^ ω < B0 := hθ_pow ▸ hδ_lt
    let F : C (sig 1) → C (sig 1) := fun c => readScoped (zeroK 1) c ((seedK 2)^[k] .z)
    let K' : Fam (C (sig 1)) := fun d => ∃ c, K c ∧ d = readScoped (zeroK 1) c ((seedK 2)^[k + 1] .z)
    have hiterC : ∀ j : ℕ, ∃ Kj : Fam (C (sig 1)),
        (∀ ⦃G : Fam (U (sig 1))⦄, GoodU 0 0 G →
          GoodU 0 (psiN 2 1 0 + δ * θ ^ (j + 1 : ℕ)) (pair (fun u c => c u) G Kj)) ∧
        StepC (δ * θ ^ (j + 1 : ℕ)) Kj ∧
        (∀ c, K c → Kj (F^[j + 1] c)) := by
      intro j
      induction j with
      | zero =>
        simp only [Nat.reduceAdd, pow_one, Function.iterate_one]
        have h1_lt : psiN 2 1 0 + δ * θ < B0 := by
          have hle : θ ≤ θ ^ ω := by
            simpa [opow_one] using opow_le_opow_right hθ_pos one_lt_omega0.le
          exact (add_le_add_right (mul_le_mul_right hle δ) _).trans_lt hδ_lt_pow
        obtain ⟨h0, hS⟩ := stepC_readScoped_seedK_iter k hδ_pos h1_lt hK
        exact ⟨fun d => ∃ c, K c ∧ d = F c, h0, hS, fun c hc => ⟨c, hc, rfl⟩⟩
      | succ j ih =>
        obtain ⟨Kj, _, hSj, hmem⟩ := ih
        have hδj_pos : 0 < δ * θ ^ (j + 1 : ℕ) := mul_pos hδ_pos (by
          rw [← opow_natCast]; exact opow_pos _ hθ_pos)
        have hmul_eq : (δ * θ ^ (j + 1 : ℕ)) * θ = δ * θ ^ (j + 2 : ℕ) := by
          rw [mul_assoc, ← pow_succ]
        have hlt_j2 : psiN 2 1 0 + (δ * θ ^ (j + 1 : ℕ)) * θ < B0 := by
          rw [hmul_eq, ← opow_natCast]
          have hle : θ ^ ((j + 2 : ℕ) : O) ≤ θ ^ ω :=
            opow_le_opow_right hθ_pos (Ordinal.natCast_lt_omega0 (j + 2)).le
          exact (add_le_add_right (mul_le_mul_right hle δ) _).trans_lt hδ_lt_pow
        obtain ⟨h0', hS'⟩ := stepC_readScoped_seedK_iter k hδj_pos hlt_j2 hSj
        rw [hmul_eq] at h0' hS'
        refine ⟨fun d => ∃ c, Kj c ∧ d = F c, h0', hS', fun c hc => ?_⟩
        rw [Function.iterate_succ_apply']
        exact ⟨F^[j + 1] c, hmem c hc, rfl⟩
    have hK'_ext : ∀ d, K' d → ExtStage0 d := by
      rintro _ ⟨c, hc, rfl⟩
      exact extStage0_readScoped_one (hK.1 c hc) _
    have hdom_dy : ∀ (c : C (sig 1)) (hc : ExtStage0 c) (g : U (sig 1)) (hg : IncStage 0 g)
        (n : ℕ) (x : Tree (sig 0)) (v : Tree (sig 1)),
        stageRel 0 x (dy F c (n + 1) g v) (readScoped (zeroK 1) c ((seedK 2)^[k + 1] .z) g v) := by
      intro c hc g hg n x v ds c₀ q hx hc₀ u₀ hu₀
      have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (dy F c (n + 1) g v) x) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c (.s ((seedK 2)^[k] .z)) g v) x) := by
        rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
        rw [evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup (fun m => evalM 0 (evalStage 0 ds c₀ u₀ (dy F c (m + 1) g v) x)) n
      have h2 : evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c (.s ((seedK 2)^[k] .z)) g v) x) ≤
          evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c (seedK 2 ((seedK 2)^[k] .z)) g v) x) :=
        evalM_evalStage_readScoped_s_le_seedK_two ds c₀ u₀ x
          (hc ds c₀ q x hx hc₀ u₀ hu₀) (hg ds c₀ q x hx hc₀ u₀ hu₀) v ((seedK 2)^[k] .z)
      rw [Function.iterate_succ_apply']
      exact h1.trans h2
    have hjoin_from : ∀ (β₀ : O) {G : Fam (U (sig 1))},
        (∀ u, G u → IncStage 0 u) →
        (∀ n : ℕ, ∃ Kj : Fam (C (sig 1)),
          GoodU 0 (β₀ + δ * θ ^ (2 ^ (n + 1) : ℕ)) (pair (fun u c => c u) G Kj) ∧
          (∀ c, K c → Kj (dy F c (n + 1)))) →
        GoodU 0 (β₀ + δ * ω ^ (ω ^ ((k + 1 : ℕ) : O))) (pair (fun u c => c u) G K') := by
      intro β₀ G hGinc hseq
      refine ⟨?_, ?_⟩
      · rintro _ ⟨u, hu, d, hd, rfl⟩
        exact incStage_of_extStage0 (hK'_ext d hd) (hGinc u hu)
      · intro p α P _ hα_ge hα_lt hP
        let Q := pair (fun v u => u v) P (pair (fun u c => c u) G K')
        have hsub : ∀ n : ℕ, PartK 0 (MTest 2 0 (by omega)).r (MTest 2 0 (by omega)).R Q p
            (psi2 (β₀ + δ * θ ^ (2 ^ (n + 1) : ℕ)) α) := by
          intro n
          obtain ⟨Kj, hGj, hmemj⟩ := hseq n
          refine ⟨pair (fun v u => u v) P (pair (fun u c => c u) G Kj), ?_, ?_⟩
          · exact hGj.2 (zero_le (a := p)) hα_ge hα_lt hP
          rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
          refine ⟨dy F c (n + 1) u v,
            ⟨v, hv, dy F c (n + 1) u, ⟨u, hu, dy F c (n + 1), hmemj c hc, rfl⟩, rfl⟩,
            hdom_dy c (hK.1 c hc) u (hGinc u hu) n x v⟩
        have hjoin : MultiStrongKF 2 0 (by omega) p
            (⨆ n : ℕ, psi2 (β₀ + δ * θ ^ (2 ^ (n + 1) : ℕ)) α) Q := by
          refine (MTest 2 0 (by omega)).join ⟨p, le_rfl, _, hsub 0⟩ ?_
          intro a _ pa _ z hz _
          obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hz
          exact ⟨p, pa, _, hn, hsub n⟩
        have hle : psi2 (β₀ + δ * ω ^ (ω ^ ((k + 1 : ℕ) : O))) α ≤
            ⨆ n : ℕ, psi2 (β₀ + δ * θ ^ (2 ^ (n + 1) : ℕ)) α := by
          rw [← hθ_pow]
          apply psi2_limit_le_iSup hα_lt
          intro _ _ _ u hu _
          have h1_lt_θ : 1 < θ := by
            dsimp only [θ]
            rw [← opow_zero ω]
            exact (isNormal_opow one_lt_omega0).strictMono (opow_pos _ omega0_pos)
          have hnorm := ((isNormal_add_right β₀).comp (isNormal_mul_right hδ_pos)).comp
            (isNormal_opow h1_lt_θ)
          obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hu
          refine ⟨j, ?_⟩
          rw [← opow_natCast]
          exact hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
        exact multiStrongKF_weaken hjoin le_rfl hle
    have hzero : ∀ ⦃G : Fam (U (sig 1))⦄, GoodU 0 0 G →
        GoodU 0 (psiN 2 1 0 + δ * ω ^ (ω ^ ((k + 1 : ℕ) : O))) (pair (fun u c => c u) G K') := by
      intro G hG
      refine hjoin_from (psiN 2 1 0) hG.1 fun n => ?_
      have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      have heq : 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) := Nat.sub_add_cancel hpos
      obtain ⟨Kj, h0j, _, hmemj⟩ := hiterC (2 ^ (n + 1) - 1)
      refine ⟨Kj, heq ▸ h0j hG, fun c hc => ?_⟩
      have h1 := hmemj c hc
      rw [heq] at h1
      exact h1
    refine ⟨hzero, hK'_ext, fun G hG => goodU_weaken (hzero hG) le_rfl le_self_add, ?_⟩
    intro β G hβ_ge hβ_lt hG
    refine hjoin_from β hG.1 fun n => ?_
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have heq : 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) := Nat.sub_add_cancel hpos
    obtain ⟨Kj, _, hSj, hmemj⟩ := hiterC (2 ^ (n + 1) - 1)
    have hlt_n : β + δ * θ ^ (2 ^ (n + 1) : ℕ) < B0 := by
      rw [← opow_natCast]
      have hle : θ ^ ((2 ^ (n + 1) : ℕ) : O) ≤ θ ^ ω :=
        opow_le_opow_right hθ_pos (Ordinal.natCast_lt_omega0 _).le
      exact (add_le_add_right (mul_le_mul_right hle δ) β).trans_lt (hθ_pow ▸ hβ_lt)
    refine ⟨Kj, (heq ▸ hSj).2.2 hβ_ge hlt_n hG, fun c hc => ?_⟩
    have h1 := hmemj c hc
    rw [heq] at h1
    exact h1

/-- **Unconditional Level-2 Strength at `n = 1` for Every Tower Level `k : ℕ`:**
`pendingK 1 1 .z` attains `MultiStrongK 2 0 _ (psiN 2 1 (psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ k)))`. -/
theorem multiStrongK_pendingK_one_one_tower_k (k : ℕ) :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ (k : O)))) (pendingK 1 1 .z) := by
  have hpow_lt : ω ^ (ω ^ (k : O)) < B0 :=
    ((isNormal_opow one_lt_omega0).strictMono
      ((isNormal_opow one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 k))).trans omega_opow_omega_lt_B0
  have hδ_lt : psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ (k : O)) < B0 :=
    plus (psiN_E 2 1 (psiN 2 1 0)) psiN_zero_lt_B0
      (mul_lt_of_E (psiN_E 2 1 (psiN 2 1 0)) omegaN_one_lt_B0 hpow_lt)
  -- `T := (seedK 2)^[k] .z`; `c' := readScoped (zeroK 1) (muK 1) T` dominates `zeroK 1 (muK 1)`,
  -- hence satisfies `StepC (ΩN 1)`.
  let T : Tree (sig 2) := (seedK 2)^[k] .z
  let c' : C (sig 1) := readScoped (zeroK 1) (muK 1) T
  have hc'_step : StepC (ΩN 1) (ConeDownCrossLevelBridge.one c') := by
    have hdom : ∀ (g : U (sig 1)), IncStage 0 g → ∀ x v,
        stageRel 0 x (nodeB (muK 1) (weaken x) g v) (c' g v) := by
      intro g hg x v ds c₀ q hx hc₀ u₀ hu₀
      have h1 : ∀ (T' : Tree (sig 2)) {c₁ : C (sig 1)},
          (∀ g₁, (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x)) →
            ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₁ g₁ w) x)) →
          ∀ {g₁ : U (sig 1)},
            (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x)) →
            ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c₁ (weaken x) g₁ w) x) ≤
              evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ T' g₁ w) x) := by
        intro T'
        induction T' with
        | z =>
          intro c₁ hc₁ g₁ hg₁ w
          rw [DotConeOwnerComposition.readScoped.eq_def]
          exact evalM_evalStage_nodeB_weaken_le_zeroK_one ds c₀ u₀ x hc₁ hg₁ w
        | s T' ih =>
          intro c₁ hc₁ g₁ hg₁ w
          let c₂ := readScoped (zeroK 1) c₁ T'
          have hc₂ : ∀ g₂, (∀ y, evalM 0 (evalStage 0 ds c₀ u₀ y x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₂ y) x)) →
              ∀ y, evalM 0 (evalStage 0 ds c₀ u₀ (g₂ y) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g₂ y) x) :=
            fun g₂ hg₂ y => (hc₁ g₂ hg₂ y).trans
              ((lt_add_one _).trans_le (evalM_evalStage_readScoped_ge_pub ds c₀ u₀ x T' hc₁ hg₂ y))
          have h2 : evalM 0 (evalStage 0 ds c₀ u₀ (c₂ g₁ w) x) ≤
              evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₂ T' g₁ w) x) :=
            (lt_add_one _).le.trans (evalM_evalStage_readScoped_ge_pub ds c₀ u₀ x T' hc₂ hg₁ w)
          have hdy : dy (fun d => readScoped (zeroK 1) d T') c₁ 1 = readScoped (zeroK 1) c₂ T' := rfl
          rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
          rw [evalStage_lim, evalM_lim_tree]
          exact ((ih hc₁ hg₁ w).trans h2).trans
            (hdy ▸ Ordinal.le_iSup
              (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun d => readScoped (zeroK 1) d T') c₁ (n + 1) g₁ w) x)) 0)
        | lim f ih =>
          intro c₁ hc₁ g₁ hg₁ w
          rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
          rw [evalStage_lim, evalM_lim_tree]
          exact (ih 1 hc₁ hg₁ w).trans
            (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c₁ (f (n + 1)) g₁ w) x)) 0)
        | ask i f ih =>
          intro c₁ hc₁ g₁ hg₁ w
          rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
          by_cases hi : i.val < (sig 1).length
          · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
            rw [ownerEnv_oldSlot]
            have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
            subst hj; rw [evalStage_ask_new]; exact ih _ hc₁ hg₁ w
          · have heq : i = newSlot (sig 1) := eq_newSlot_of_not_old i hi
            subst heq; rw [ownerEnv_newSlot]; exact ih _ hc₁ hg₁ w
      exact h1 T (extStage0_muK_one ds c₀ q x hx hc₀ u₀ hu₀) (hg ds c₀ q x hx hc₀ u₀ hu₀) v
    -- Direct upgrade from `goodU_zeroK_add_omegaN_one` by projecting `nodeB (muK 1) (weaken x) ≤ c'`
    have hproj : ∀ {β : O} {G : Fam (U (sig 1))},
        β + ΩN 1 ≤ psiN 2 1 β → GoodU 0 β G →
        GoodU 0 (β + ΩN 1) (pair (fun u c => c u) G (ConeDownCrossLevelBridge.one c')) := by
      intro β G hβ_safe hG
      refine ⟨by rintro _ ⟨u, hu, _, rfl, rfl⟩
                 exact incStage_of_extStage0 (extStage0_readScoped_one extStage0_muK_one T) (hG.1 u hu), ?_⟩
      intro p α P _ hα_ge hα_lt hP
      let Q := pair (fun v u => u v) P (pair (fun u c => c u) G (ConeDownCrossLevelBridge.one c'))
      have hq_part : ∀ q : O, p ≤ q → q < ΩN 1 →
          MultiStrongKF 2 0 (by omega) q (psi2 (β + ω ^ (1 + q)) α) Q := by
        intro q hpq hq_lt
        have hB := goodC_aboveB q hq_lt zero_lt_one goodC_muK_one
        have hU := hB.2 (zero_le (a := q)) (goodU_weaken hG (zero_le (a := q)) le_rfl)
        have hF := hU.2 le_rfl hα_ge hα_lt (multiStrongKF_weaken hP hpq le_rfl)
        rw [one_mul] at hF
        apply (MTest 2 0 (by omega)).project hF
        rintro x hx _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
        exact ⟨nodeB (muK 1) (weaken x) u v,
          ⟨v, hv, nodeB (muK 1) (weaken x) u,
            ⟨u, hu, nodeB (muK 1) (weaken x), ⟨muK 1, rfl, x, hx, rfl⟩, rfl⟩, rfl⟩,
          hdom u (hG.1 u hu) x v⟩
      -- Same join as `goodU_zeroK_add_omegaN_one` via `stepC_zeroK_muK`
      have hbase : PartK 0 (MTest 2 0 (by omega)).r (MTest 2 0 (by omega)).R Q p
          (psi2 (β + ω ^ ((1 : O) + 0)) α) := by
        by_cases hp_lt : p < ΩN 1
        · refine ⟨Q, multiStrongKF_weaken (hq_part p le_rfl hp_lt) le_rfl
            (psi2_mono_left hα_lt (add_le_add_right (opow_le_opow_right omega0_pos
              (add_le_add_right (zero_le (a := p)) (1 : O))) β)),
            fun x _ v hv => ⟨v, hv, (MTest 2 0 (by omega)).refl x v⟩⟩
        · refine ⟨Q, ?_, fun x _ v hv => ⟨v, hv, (MTest 2 0 (by omega)).refl x v⟩⟩
          intro m
          refine (stageT 2 0 (by omega) m).join
            ⟨p, le_rfl, 0, P, (stageT 2 0 (by omega) m).weaken (hP m) le_rfl (zero_le (a := α)),
              fun x hx _ _ => False.elim ((evalM_lt_omegaN_succ 0 x).not_ge ((not_lt.mp hp_lt).trans hx))⟩ ?_
          intro a _ pa ha_lt _ _ _
          exact False.elim (ha_lt.not_ge ((not_lt.mp hp_lt).trans pa.le))
      refine (MTest 2 0 (by omega)).join ⟨p, le_rfl, _, hbase⟩ ?_
      intro a ea pa ha_lt z hz cz
      have hfind : ∃ q : O, p ≤ q ∧ q < a ∧ z < psi2 (β + ω ^ (1 + q)) α := by
        induction cz with
        | old hlt =>
          exact ⟨p, le_rfl, pa, (hlt.trans ha_lt).trans (hα_ge.trans_lt (psi2_spec _ hα_lt).1)⟩
        | c hc =>
          simp only [List.mem_singleton] at hc; subst hc
          exact False.elim (hz.not_ge (psi2_spec (β + ΩN 1) hα_lt).2.1.le)
        | add _ _ ih1 ih2 =>
          obtain ⟨q₁, hp1, h1a, hz1⟩ := ih1 (le_self_add.trans_lt hz)
          obtain ⟨q₂, hp2, h2a, hz2⟩ := ih2 (le_add_self.trans_lt hz)
          let q := max q₁ q₂
          have hq_le1 : psi2 (β + ω ^ (1 + q₁)) α ≤ psi2 (β + ω ^ (1 + q)) α :=
            psi2_mono_left hα_lt (add_le_add_right (opow_le_opow_right omega0_pos
              (add_le_add_right (le_max_left q₁ q₂) 1)) β)
          have hq_le2 : psi2 (β + ω ^ (1 + q₂)) α ≤ psi2 (β + ω ^ (1 + q)) α :=
            psi2_mono_left hα_lt (add_le_add_right (opow_le_opow_right omega0_pos
              (add_le_add_right (le_max_right q₁ q₂) 1)) β)
          exact ⟨q, hp1.trans (le_max_left q₁ q₂), max_lt h1a h2a,
            plus (psi2_E _ hα_lt) (hz1.trans_le hq_le1) (hz2.trans_le hq_le2)⟩
        | exp _ ih =>
          obtain ⟨q, hpq, hqa, hzq⟩ := ih ((right_le_opow _ one_lt_omega0).trans_lt hz)
          exact ⟨q, hpq, hqa, pow (psi2_E _ hα_lt) hzq⟩
        | @app f u hf hu _ =>
          have hfs : fsN 2 0 = [psiN 2 1] := rfl
          rw [hfs, List.mem_singleton] at hf; subst hf
          rcases lt_psi2_of_psiN_lt hz with hle | hu_lt
          · exact ⟨p, le_rfl, pa, hle.trans_lt (psi2_spec _ hα_lt).1⟩
          · obtain ⟨r, hra, hur⟩ := genHull_lt_add_omegaN_one ea ha_lt hu_lt hu
            let q := max p r
            have hqa : q < a := max_lt pa hra
            have hr_le : r ≤ ω ^ ((1 : O) + q) :=
              (le_max_right p r).trans ((le_add_self (a := q) (b := (1 : O))).trans (right_le_opow _ one_lt_omega0))
            have hu_lt_q : u < β + ω ^ ((1 : O) + q) := hur.trans_le (add_le_add_right hr_le β)
            have hu_lt_γ : u < psi2 (β + ω ^ ((1 : O) + q)) α :=
              hu_lt.trans_le (hβ_safe.trans ((psiN_mono_two_one le_self_add).trans (psi2_mono_right hα_lt hα_ge)))
            have hspec := psi2_spec (β + ω ^ ((1 : O) + q)) hα_lt
            obtain ⟨c, hc_gt, hc_lt, hc_ref⟩ :=
              hspec.2.2.sub hu_lt_q (GenHull.old hu_lt_γ) (hα_ge.trans_lt hspec.1)
            exact ⟨q, le_max_left p r, hqa, (genPsi_le hc_gt hc_ref).trans_lt hc_lt⟩
      obtain ⟨q, hpq, hqa, hzq⟩ := hfind
      exact ⟨q, hqa, psi2 (β + ω ^ (1 + q)) α, hzq, Q, hq_part q hpq (hqa.trans ha_lt),
        fun x _ v hv => ⟨v, hv, (MTest 2 0 (by omega)).refl x v⟩⟩
    refine ⟨by rintro _ rfl; exact extStage0_readScoped_one extStage0_muK_one T, ?_, ?_⟩
    · intro G hG
      have h0 := hproj (β := 0) (by rw [zero_add]; exact (psiN_spec 2 1 0).1.le) hG
      rw [zero_add] at h0
      exact goodU_omegaN_one_to_psiN_zero h0
    · intro β G hβ_ge hβ_lt hG
      exact hproj (hβ_lt.le.trans (psiN_mono_two_one hβ_ge)) hG
  -- Apply `stepC_readScoped_seedK_iter k` to `K = one c'`!
  obtain ⟨h0, _⟩ := stepC_readScoped_seedK_iter k (omegaN_pos 1) hδ_lt hc'_step
  have hU := h0 goodU_pendingK_zero
  have hF := hU.2 le_rfl le_rfl (omegaN_strictMono (Nat.lt_succ_self 1))
    (multiStrongK_omegaN_all (N := 2) (k := 0) (by omega) .z)
  rw [psi2_eq_psiN] at hF
  -- Project `readScoped (zeroK 1) c' T` below `readScoped (zeroK 1) (muK 1) (pendingK 2 0 .z)`
  -- via `readScoped (zeroK 1) c' T = dy (fun d => readScoped (zeroK 1) d T) (muK 1) 1 ≤ .s T ≤ seedK 2 T ≤ (seedK 2)^[2^(k+1)] .z ≤ pendingK 2 0 .z`.
  apply (MTest 2 0 (by omega)).project hF
  rintro x _ _ rfl
  refine ⟨readScoped (zeroK 1) c' T (pendingK 1 0) .z,
    ⟨.z, rfl, readScoped (zeroK 1) c' T (pendingK 1 0),
      ⟨pendingK 1 0, rfl, readScoped (zeroK 1) c' T, ⟨c', rfl, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  intro ds c₀ q hx hc₀ u₀ hu₀
  have hmu := extStage0_muK_one ds c₀ q x hx hc₀ u₀ hu₀
  have hinc := incStage_pendingK 0 0 ds c₀ q x hx hc₀ u₀ hu₀
  have hstep1 : evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c' T (pendingK 1 0) .z) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) (muK 1) (.s T) (pendingK 1 0) .z) x) := by
    have hdy : dy (fun d => readScoped (zeroK 1) d T) (muK 1) 1 = readScoped (zeroK 1) c' T := rfl
    change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) c' T (pendingK 1 0) .z) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (Tree.lim (fun m => dy (fun d => readScoped (zeroK 1) d T) (muK 1) m (pendingK 1 0) .z)) x)
    rw [evalStage_lim, evalM_lim_tree]
    exact hdy ▸ Ordinal.le_iSup
      (fun m => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun d => readScoped (zeroK 1) d T) (muK 1) (m + 1) (pendingK 1 0) .z) x)) 0
  have hstep2 : evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) (muK 1) (.s T) (pendingK 1 0) .z) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) (muK 1) ((seedK 2)^[k + 1] .z) (pendingK 1 0) .z) x) := by
    rw [Function.iterate_succ_apply']
    exact evalM_evalStage_readScoped_s_le_seedK_two ds c₀ u₀ x hmu hinc .z T
  have hstep3 : evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) (muK 1) ((seedK 2)^[k + 1] .z) (pendingK 1 0) .z) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) (muK 1) (dy (seedK 2) .z (k + 1)) (pendingK 1 0) .z) x) := by
    have hle_pow : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle_pow
    change evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) (muK 1) ((seedK 2)^[k + 1] .z) (pendingK 1 0) .z) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) (muK 1) ((seedK 2)^[2 ^ (k + 1)] .z) (pendingK 1 0) .z) x)
    rw [hd]
    clear hd hle_pow
    induction d with
    | zero => exact le_rfl
    | succ d ihd =>
      conv_rhs => rw [← Nat.add_assoc, Function.iterate_succ_apply']
      exact ihd.trans ((evalM_evalStage_readScoped_lt_s ds c₀ u₀ x _ hmu hinc .z).le.trans
        (evalM_evalStage_readScoped_s_le_seedK_two ds c₀ u₀ x hmu hinc .z _))
  have hstep4 : evalM 0 (evalStage 0 ds c₀ u₀ (readScoped (zeroK 1) (muK 1) (dy (seedK 2) .z (k + 1)) (pendingK 1 0) .z) x) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ (pendingK 1 1 .z) x) :=
    evalM_evalStage_readScoped_dy_seedK_le_pendingK_two ds c₀ u₀ x hmu hinc .z k
  exact ((hstep1.trans hstep2).trans hstep3).trans hstep4

/-- **Main Unconditional Level-2 Theorem at `n = 1`:**
`pendingK 1 1 .z` attains `MultiStrongK 2 0 _ (psiN 2 1 (psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ ω)))`
unconditionally in ZFC, strictly surpassing `psiN 2 1 (psiN 2 1 0 + n)` for every `n : ℕ`. -/
theorem multiStrongK_pendingK_one_one_omega_omega :
    MultiStrongK 2 0 (by omega) (psiN 2 1 (psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ ω))) (pendingK 1 1 .z) := by
  apply multiStrongK_psiN_join
  intro m a _ ha_pos _ x hx_lt _
  have hnorm : Order.IsNormal (fun z : O => psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ z)) :=
    ((isNormal_add_right (psiN 2 1 0)).comp (isNormal_mul_right (omegaN_pos 1))).comp
      ((isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0))
  rw [hnorm.apply_of_isSuccLimit isSuccLimit_omega0] at hx_lt
  obtain ⟨⟨y, hy⟩, hxy⟩ := Ordinal.lt_iSup_iff.mp hx_lt
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hy
  have hlt_k : psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ (k : O)) < psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ ((k + 1 : ℕ) : O)) :=
    hnorm.strictMono (by exact_mod_cast Nat.lt_succ_self k)
  have hpow_lt : ω ^ (ω ^ (k : O)) < B0 :=
    ((isNormal_opow one_lt_omega0).strictMono
      ((isNormal_opow one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 k))).trans omega_opow_omega_lt_B0
  have harg_lt : psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ (k : O)) < psiN 2 1 (psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ ((k + 1 : ℕ) : O))) :=
    (plus (psiN_E 2 1 (psiN 2 1 0)) psiN_zero_lt_B0
      (mul_lt_of_E (psiN_E 2 1 (psiN 2 1 0)) omegaN_one_lt_B0 hpow_lt)).trans_le
      (psiN_mono_two_one le_self_add)
  have hpsi_lt : psiN 2 1 x < psiN 2 1 (psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ ((k + 1 : ℕ) : O))) :=
    (psiN_mono_two_one hxy.le).trans_lt (psiN_lt_of_hull hlt_k (GenHull.old harg_lt))
  refine ⟨0, ha_pos, psiN 2 1 (psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ ((k + 1 : ℕ) : O))), psiN_E 2 1 _, hpsi_lt, ?_⟩
  exact ⟨ConeDownCrossLevelBridge.one (pendingK 1 1 .z), multiStrongK_pendingK_one_one_tower_k (k + 1) m,
    fun x' _ v hv => ⟨v, hv, (stageT 2 0 (by omega) m).refl x' v⟩⟩

/-- Strict separation: `pendingK 1 1 .z` strictly beats `psiN 2 1 (psiN 2 1 0 + n)` for EVERY `n : ℕ`. -/
theorem psiN_add_nat_lt_omega_omega (n : ℕ) :
    psiN 2 1 (psiN 2 1 0 + (n : O)) < psiN 2 1 (psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ ω)) := by
  have hn_lt : (n : O) < ΩN 1 * ω ^ (ω ^ ω) :=
    ((Ordinal.natCast_lt_omega0 n).trans (omega0_lt_omegaN_succ 0)).trans_le
      (by simpa [mul_one] using mul_le_mul_right (Order.one_le_iff_ne_zero.mpr (opow_pos _ omega0_pos).ne') (ΩN 1))
  have hlt : psiN 2 1 0 + (n : O) < psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ ω) :=
    (isNormal_add_right (psiN 2 1 0)).strictMono hn_lt
  have harg_lt : psiN 2 1 0 + (n : O) < psiN 2 1 (psiN 2 1 0 + ΩN 1 * ω ^ (ω ^ ω)) :=
    (plus (psiN_E 2 1 (psiN 2 1 0)) psiN_zero_lt_B0
      (((Ordinal.natCast_lt_omega0 n).trans (omega0_lt_omegaN_succ 0)).trans omegaN_one_lt_B0)).trans_le
      (psiN_mono_two_one le_self_add)
  exact psiN_lt_of_hull hlt (GenHull.old harg_lt)

end BreakingAtN1

/-! ### Section 6: `R1Calculator` `< ε₀` Sanity Checks & Axiom Audit -/

section SanityAndAxioms

theorem r1_cone_down_unrestricted_psi2_check :
    R1Calculator.endpoint (ONote.ofNat 0) = ONote.ofNat 0 ∧
    R1Calculator.endpoint (ONote.ofNat 1) = ONote.ofNat 1 ∧
    R1Calculator.endpoint ONote.omega = ONote.add ONote.omega (ONote.ofNat 1) ∧
    R1Calculator.intervalCheck (NONote.ofNat 1) (NONote.ofNat 1) = true := by
  decide

end SanityAndAxioms

#print axioms psi2_spec
#print axioms psi2_succ_le_nfp
#print axioms psi2_limit_le_iSup
#print axioms psi2_omegaN_two_le_nfp
#print axioms lt_psi2_of_psiN_lt
#print axioms capTower_strictMono
#print axioms capN_two_eq_iSup_capTower
#print axioms psiN_capTower_strictMono
#print axioms multiStrongK_capN_two_of_capTower
#print axioms transfer2_of_capTower
#print axioms level_two_of_capTower
#print axioms genHull_split_omegaN_one
#print axioms genHull_lt_add_omegaN_one
#print axioms goodC_muK_one
#print axioms goodC_nodeB_zero
#print axioms goodC_aboveB
#print axioms goodU_omegaN_one_to_psiN_zero
#print axioms goodU_zeroK_add_omegaN_one
#print axioms stepC_zeroK_muK
#print axioms goodU_nodeB_zero_of_stepC
#print axioms evalM_evalStage_readScoped_s_le_seedK_two
#print axioms evalM_evalStage_readScoped_dy_seedK_le_pendingK_two
#print axioms stepC_readScoped_seedK_iter
#print axioms multiStrongK_pendingK_one_one_tower_k
#print axioms multiStrongK_pendingK_one_one_omega_omega
#print axioms psiN_add_nat_lt_omega_omega
#print axioms r1_cone_down_unrestricted_psi2_check

end LogicUnity.CrossRepo.ConeDownUnrestrictedPsi2
