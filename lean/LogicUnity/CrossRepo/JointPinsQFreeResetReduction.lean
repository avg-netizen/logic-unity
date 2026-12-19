import LogicUnity.CrossRepo.JointPinsSuccInsertInduction
import LogicUnity.CrossRepo.JointPinsSuccessorInterval
import LogicUnity.CrossRepo.JointPinsEps0MulOmega

/-!
# JOINTPINS (`E` side): ZFC sharpening of `QFreeResetKeepLe`, unconditional validity through `ε₀ · ω`,
and `IntervalAt` trap-witness localization

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS`, `E`-side):
Can `p* = leastFailParam` be a successor (`FixedParam S_E q → FixedParam S_E p` for `q ⋖ p`)?

All theorems are **unconditional in ZFC** (no normal measure, no large-cardinal hypothesis,
no `PLAll`, no `sorry`, no `native_decide`).

## Main results

1. **General ZFC top-source lowering & sharpened `IsStrictQFreeHardRow` reduction** (`Section 1`):
   - `not_reach_of_covBy_lt`: for `q ⋖ p < b`, `¬ Reach p b` unconditionally in ZFC.
   - `E_lower_top_source_covBy_of_limit`: for `q ⋖ p`, `m ≥ 1`, `E m u v` with `u m = p < v m`,
     `u (m - 1) < q`, and `v m` a limit, `E m (Function.update u m q) v` holds unconditionally in ZFC.
   - `reset_keep_top_source_of_limit`: unconditionally discharges the limit-roof top-source subcase
     of `QFreeResetKeepLe` in ZFC at every roof `c`.
   - `succInsertAnyLe_of_strictQFree_reset_keep` & `not_strictQFree_reset_keep_of_succ_leastFailParam`:
     sharpens A-R1619's reduction by removing `m = 0` rows and limit-roof top-source rows with
     `u (m - 1) < q` and `∀ i < m, v i ≠ p` from `IsQFreeHardRow`.

2. **Unconditional ZFC validity of `QFreeResetKeepLe` and `SuccInsertAnyLe` through `ε₀ · ω`** (`Section 2`):
   - `qFreeResetKeepLe_of_le_eps0_mul_omega`: for every `q ⋖ p` in `Ordinal.{0}` and `c ≤ ε₀ · ω`,
     `QFreeResetKeepLe q p c` holds unconditionally in ZFC.
   - `succInsertAnyLe_of_le_eps0_mul_omega`: corollary giving `SuccInsertAnyLe q p c` for all
     `q ⋖ p` and `c ≤ ε₀ · ω`.
   - Consequence: `QFreeResetKeepLe` has no counterexample at or below `ε₀ · ω`; any failure
     witnessing a successor `p*` must live strictly above `ε₀ · ω` (where interior moving pins
     can first appear).

3. **General ZFC `IntervalAt` trap-witness localization & successor `E 1 (q, d) (q, a)` laws** (`Section 3`):
   - `trapped_below_bound`: for any `IntervalAt a p d`, a trap witness `W' ⊂ a` exists
     (requiring no `[NoMaxOrder]` or `exists_copy`).
   - `copy_of_E1_covBy`: for `q ⋖ p` and `E 1 (cons q (fun _ => d)) (cons q (fun _ => a))`,
     every finite `F ⊂ a` admits `Copy a p F f` landing strictly below `d`.
   - `trapped_below_trap_of_E1_covBy`: under `q ⋖ p`, `IntervalAt a p d`, and
     `E 1 (cons q (fun _ => d)) (cons q (fun _ => a))`, the trap witness localizes strictly below `d`.
   - `fixedParam_trap_of_E1`: `E 1 (cons q (fun _ => d)) (cons q (fun _ => a)) → FixedParam a q → FixedParam d q`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`)** (`Section 4`).

## Honest scope

This module does **not** prove `S_E = C_E`, does **not** prove `FixedParam S_E q → FixedParam S_E p`
at general roofs above `ε₀ · ω`, and does **not** settle `StrictQFreeResetKeepLe q p C_E`.
-/

namespace LogicUnity.CrossRepo.JointPinsQFreeResetReduction

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsSuccInsertInduction
open LogicUnity.CrossRepo.JointPinsSuccessorInterval
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration
open LogicUnity.CrossRepo.JointPinsEps0MulOmega
open Ordinal
open scoped Ordinal

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

universe u

/-! ### Section 1: General ZFC Top-Source Lowering & Sharpened `IsStrictQFreeHardRow` Reduction -/

section GeneralZFCReduction

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **No strict `Reach` from a successor in ZFC:**
if `q ⋖ p` and `p < b`, then `¬ Reach p b`. -/
theorem not_reach_of_covBy_lt {q p b : Ω} (hqp : q ⋖ p) (hpb : p < b) : ¬ Reach p b := by
  classical
  intro hR
  let F : Finset Ω := {q, p}
  have hlow : ∀ z ∈ F, z < b := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hqp.lt.trans hpb
    · rw [Finset.mem_singleton.mp hz]; exact hpb
  obtain ⟨f, rf⟩ := hR.respond F hlow
  have hfq : f q = q := rf.fix q (by simp [F]) hqp.lt
  have hfp : f p < p := rf.bound p (by simp [F])
  have hmono : f q < f p := rf.mono q (by simp [F]) p (by simp [F]) hqp.lt
  rw [hfq] at hmono
  exact hqp.2 hmono hfp

/-- **General ZFC top-source lowering at a limit roof:**
for `q ⋖ p`, `m ≥ 1`, `E m u v` with `u m = p < v m`, `u (m - 1) < q`, and `v m` a limit,
lowering the top source from `p` to `q` preserves `E m`. -/
theorem E_lower_top_source_covBy_of_limit {q p : Ω} (hqp : q ⋖ p)
    {m : ℕ} (hm0 : 0 < m) {u v : ℕ → Ω} (hE : E m u v)
    (hum : u m = p) (hpv : p < v m) (hprev : u (m - 1) < q)
    (hlim : ∀ z < v m, ∃ w, z < w ∧ w < v m) :
    E m (Function.update u m q) v := by
  classical
  have hu_ne : ∀ i < m, Function.update u m q i = u i := fun i hi =>
    Function.update_of_ne hi.ne _ _
  refine unfold_E.mpr ⟨⟨?_, hE.shape.right, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hjm
    rw [hu_ne i (by omega)]
    rcases hjm.eq_or_lt with hjm_eq | hjlt
    · rw [hjm_eq, Function.update_self]
      rcases (show i ≤ m - 1 by omega).eq_or_lt with rfl | hilt
      · exact hprev
      · exact (hE.shape.left i (m - 1) hilt (by omega)).trans hprev
    · rw [hu_ne j hjlt]
      exact hE.shape.left i j hij hjm
  · intro i him
    rcases him.eq_or_lt with rfl | hilt
    · rw [Function.update_self]; exact (hqp.lt.trans hpv).le
    · rw [hu_ne i hilt]; exact hE.shape.le i him
  · obtain ⟨w, hwF, hwv⟩ : ∃ w, (∀ z ∈ F, z < w) ∧ w < v m := by
      by_cases hFne : F.Nonempty
      · obtain ⟨w, hmw, hwv⟩ := hlim (F.max' hFne) (hlow _ (F.max'_mem hFne))
        exact ⟨w, fun z hz => (F.le_max' z hz).trans_lt hmw, hwv⟩
      · obtain ⟨w, _, hwv⟩ := hlim p hpv
        exact ⟨w, fun z hz => (hFne ⟨z, hz⟩).elim, hwv⟩
    let G : Finset Ω := insert w F
    have hFG : F ⊆ G := Finset.subset_insert w F
    have hwG : w ∈ G := Finset.mem_insert_self w F
    have hlowG : ∀ z ∈ G, z < v m := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzF
      · exact hwv
      · exact hlow z hzF
    obtain ⟨f, rf⟩ := hE.respond G hlowG
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun a ha b hb hab => rf.mono a (hFG ha) b (hFG hb) hab
    · intro z hz hzu0
      rw [hu_ne 0 hm0] at hzu0
      exact rf.fix z (hFG hz) hzu0
    · intro i hi hvi
      rcases hi.eq_or_lt with rfl | hilt
      · exact absurd (hlow _ hvi) (lt_irrefl _)
      · rw [hu_ne i hilt]
        exact rf.pin i hi (hFG hvi)
    · intro z hz
      rw [Function.update_self]
      have hfw_lt : f w < p := hum ▸ rf.bound w hwG
      have hfw_le : f w ≤ q := hqp.le_of_lt hfw_lt
      exact (rf.mono z (hFG hz) w hwG (hwF z hz)).trans_le hfw_le
    · exact fun k a b hrow hab =>
        rf.keep k a b hrow fun i hi => ⟨hFG (hab i hi).1, hFG (hab i hi).2⟩

/-- **Unconditional ZFC discharge of the limit-roof top-source subcase of `QFreeResetKeepLe`:**
whenever `q ⋖ p`, `m ≥ 1`, `u m = p < v m`, `u (m - 1) < q`, `v m` is a limit, and `∀ i < m, v i ≠ p`,
the point-reset `h'` preserves `E m u v` unconditionally in ZFC at any roof. -/
theorem reset_keep_top_source_of_limit {q p : Ω} (hqp : q ⋖ p)
    {n : ℕ} {x y : ℕ → Ω} {j : ℕ} (hjn : j ≤ n)
    (hxj : x j = q) (hyj : y j = q)
    {F : Finset Ω} {h : Ω → Ω}
    (hqF : q ∈ F) (hpF : p ∈ F)
    (rh : Response (n + 1) x y E E F h) (hmove : p < h p)
    {m : ℕ} (hm0 : 0 < m) {u v : ℕ → Ω} (hRow : E m u v)
    (huvF : ∀ i ≤ m, u i ∈ F ∧ v i ∈ F)
    (hum : u m = p) (hpv : p < v m) (hprev : u (m - 1) < q)
    (hlim : ∀ z < v m, ∃ w, z < w ∧ w < v m)
    (hvne : ∀ i < m, v i ≠ p) :
    E m ((fun z => if z = p then p else h z) ∘ u)
        ((fun z => if z = p then p else h z) ∘ v) := by
  have hhq : h q = q := by
    have := rh.pin j (by omega) (by rwa [hyj])
    rwa [hyj, hxj] at this
  have hlow : E m (Function.update u m q) v :=
    E_lower_top_source_covBy_of_limit hqp hm0 hRow hum hpv hprev hlim
  have hlowF : ∀ i ≤ m, Function.update u m q i ∈ F ∧ v i ∈ F := by
    intro i hi
    refine ⟨?_, (huvF i hi).2⟩
    rcases hi.eq_or_lt with rfl | hilt
    · simpa using hqF
    · rw [Function.update_of_ne hilt.ne]; exact (huvF i hi).1
  have himg : E m (h ∘ Function.update u m q) (h ∘ v) :=
    rh.keep m _ _ hlow hlowF
  have hp_lt_hvm : p < h (v m) :=
    hmove.trans (rh.mono p hpF (v m) (huvF m le_rfl).2 hpv)
  have hweak : E m (Function.update (h ∘ Function.update u m q) m p)
      (Function.update (h ∘ v) m (h (v m))) :=
    E.weaken himg
      (by simp [Function.comp_apply, hhq, hqp.le])
      (by simp [hp_lt_hvm.le])
      (by simp [Function.comp_apply])
      (fun i hi => by
        simpa [Function.comp_apply] using
          rh.mono (v i) (huvF i hi.le).2 (v m) (huvF m le_rfl).2 (hRow.shape.right i m hi le_rfl))
      (Or.inl hm0)
  refine hweak.congr (fun i hi => ?_) (fun i hi => ?_)
  · rcases hi.eq_or_lt with rfl | hilt
    · simp [Function.update_self, Function.comp_apply, hum]
    · have hu_lt : u i < p := hum ▸ hRow.shape.left i m hilt le_rfl
      simp [Function.update_of_ne hilt.ne, Function.comp_apply, ne_of_lt hu_lt]
  · rcases hi.eq_or_lt with rfl | hilt
    · simp [Function.update_self, Function.comp_apply, ne_of_gt hpv]
    · simp [Function.update_of_ne hilt.ne, Function.comp_apply, hvne i hilt]

/-- **Sharpened residual class `IsStrictQFreeHardRow`:**
excludes `m = 0` top-source rows (vacuous in ZFC by `not_reach_of_covBy_lt`) and
`m ≥ 1` limit-roof top-source rows with `u (m - 1) < q` and `∀ i < m, v i ≠ p`
(discharged unconditionally in ZFC by `reset_keep_top_source_of_limit`). -/
def IsStrictQFreeHardRow (q p : Ω) (m : ℕ) (u v : ℕ → Ω) : Prop :=
  IsQFreeHardRow q p m u v ∧
  0 < m ∧
  ¬ (u m = p ∧ p < v m ∧ u (m - 1) < q ∧ (∀ z < v m, ∃ w, z < w ∧ w < v m) ∧ (∀ i < m, v i ≠ p))

/-- Point-reset preservation restricted to `IsStrictQFreeHardRow`. -/
def StrictQFreeResetKeepLe (q p c : Ω) : Prop :=
  ∀ (n : ℕ) (x y : ℕ → Ω) (j : ℕ), j ≤ n → E (n + 1) x y → y (n + 1) ≤ c →
    x j = q → y j = q → p < x (j + 1) →
    ∀ (F : Finset Ω) (h : Ω → Ω),
      q ∈ F → p ∈ F → (∀ z ∈ F, z < y (n + 1)) →
      Response (n + 1) x y E E F h → p < h p →
      ∀ (m : ℕ) (u v : ℕ → Ω),
        IsStrictQFreeHardRow q p m u v →
        (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) →
        E m ((fun z => if z = p then p else h z) ∘ u)
            ((fun z => if z = p then p else h z) ∘ v)

/-- `StrictQFreeResetKeepLe` implies full `QFreeResetKeepLe` unconditionally in ZFC. -/
theorem qFreeResetKeepLe_of_strict {q p c : Ω} (hqp : q ⋖ p)
    (hstrict : StrictQFreeResetKeepLe q p c) : QFreeResetKeepLe q p c := by
  intro n x y j hjn hE hyc hxj hyj hpx F h hqF hpF hlowF rh hmove m u v hhard huvF
  have hm0 : 0 < m := by
    by_contra h0
    have hm : m = 0 := by omega
    subst hm
    rcases hhard.2.2 with ⟨hpv, hdisj⟩ | ⟨hpos, _⟩
    · rcases hdisj with ⟨k, hk0, hkm, _⟩ | ⟨k, hkm, _⟩ | ⟨k, hkm, huk, hvk⟩
      · omega
      · omega
      · obtain rfl : k = 0 := Nat.le_zero.mp hkm
        have hR : Reach p (v 0) :=
          hhard.1.congr
            (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact huk)
            (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl)
        exact not_reach_of_covBy_lt hqp hvk hR
    · omega
  by_cases htop :
      u m = p ∧ p < v m ∧ u (m - 1) < q ∧ (∀ z < v m, ∃ w, z < w ∧ w < v m) ∧ (∀ i < m, v i ≠ p)
  · exact reset_keep_top_source_of_limit hqp hjn hxj hyj hqF hpF rh hmove hm0 hhard.1 huvF
      htop.1 htop.2.1 htop.2.2.1 htop.2.2.2.1 htop.2.2.2.2
  · exact hstrict n x y j hjn hE hyc hxj hyj hpx F h hqF hpF hlowF rh hmove m u v
      ⟨hhard, hm0, htop⟩ huvF

/-- Sharpened well-founded roof-induction reduction: `StrictQFreeResetKeepLe` suffices for
`SuccInsertAnyLe`. -/
theorem succInsertAnyLe_of_strictQFree_reset_keep {q p c : Ω} (hqp : q ⋖ p)
    (hstrict : StrictQFreeResetKeepLe q p c) : SuccInsertAnyLe q p c :=
  succInsertAnyLe_of_qFree_reset_keep hqp (qFreeResetKeepLe_of_strict hqp hstrict)

/-- Sharpened obstruction for a successor `leastFailParam`:
if `S_E < C_E` and `q ⋖ leastFailParam`, then `StrictQFreeResetKeepLe q p* C_E` must fail. -/
theorem not_strictQFree_reset_keep_of_succ_leastFailParam
    (hreg : OmegaRegular Ω)
    (hgap : (iterCore hreg 1).1 < coreLimit hreg)
    {q : Ω} (hqp : q ⋖ leastFailParam hreg hgap) :
    ¬ StrictQFreeResetKeepLe q (leastFailParam hreg hgap) (coreLimit hreg) :=
  fun hstrict =>
    not_qFree_reset_keep_of_succ_leastFailParam hreg hgap hqp
      (qFreeResetKeepLe_of_strict hqp hstrict)

end GeneralZFCReduction

/-! ### Section 2: Unconditional ZFC `QFreeResetKeepLe` and `SuccInsertAnyLe` through `ε₀ · ω` -/

section BelowEps0MulOmega

/-- **Unconditional ZFC `QFreeResetKeepLe` through `ε₀ · ω`:**
for every `q ⋖ p` in `Ordinal.{0}` and every roof bound `c ≤ ε₀ · ω`,
`QFreeResetKeepLe q p c` holds unconditionally in ZFC. -/
theorem qFreeResetKeepLe_of_le_eps0_mul_omega {q p c : O} (hqp : q ⋖ p) (hc : c ≤ eps0 * ω) :
    QFreeResetKeepLe q p c := by
  intro n x y j hjn hE hyc hxj hyj hpx F h hqF hpF hlowF rh hmove m u v hhard huvF
  have hRow : E m u v := hhard.1
  have hhq : h q = q := by
    have := rh.pin j (by omega) (by rwa [hyj])
    rwa [hyj, hxj] at this
  have hvm_lt : v m < eps0 * ω :=
    (hlowF (v m) (huvF m le_rfl).2).trans_le (hyc.trans hc)
  have hhvm_lt : h (v m) < eps0 * ω :=
    (rh.bound (v m) (huvF m le_rfl).2).trans_le
      ((hE.shape.le (n + 1) le_rfl).trans (hyc.trans hc))
  have huv_eq : ∀ i < m, u i = v i :=
    E_eq_below_top_of_lt_eps0_mul_omega hRow hvm_lt
  let h' : O → O := fun z => if z = p then p else h z
  have hh'p : h' p = p := by simp [h']
  have hh'ne : ∀ z, z ≠ p → h' z = h z := fun z hz => by simp [h', hz]
  have hh'_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → h' a < h' b := by
    intro a ha b hb hab
    by_cases hap : a = p
    · have hpb : p < b := hap ▸ hab
      rw [hap, hh'p, hh'ne b (ne_of_gt hpb)]
      exact hmove.trans (rh.mono p hpF b hb hpb)
    · by_cases hbp : b = p
      · rw [hh'ne a hap, hbp, hh'p]
        have haq : a ≤ q := hqp.le_of_lt (hbp ▸ hab)
        rcases haq.lt_or_eq with hlt | rfl
        · exact ((rh.mono a ha q hqF hlt).trans_eq hhq).trans hqp.lt
        · exact hhq.le.trans_lt hqp.lt
      · rw [hh'ne a hap, hh'ne b hbp]
        exact rh.mono a ha b hb hab
  have hh'_le : ∀ z, h' z ≤ h z := by
    intro z
    by_cases hzp : z = p
    · rw [hzp, hh'p]; exact hmove.le
    · rw [hh'ne z hzp]
  rcases hhard.2.2 with ⟨hpv, hdisj⟩ | ⟨hm0, hum, hvm, _⟩
  · -- Case A: p < v m
    rcases hdisj with ⟨k, hk0, hkm, huk, hvk⟩ | ⟨k, hkm, huk, hvk⟩ | ⟨k, hkm, huk, hvk⟩
    · -- Subcase A1: 0 < k < m ∧ u k = p ∧ v k = p
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hh'vm_eq : (h' ∘ v) (m' + 1) = h (v (m' + 1)) := by
        simp [Function.comp_apply, hh'ne _ (ne_of_gt hpv)]
      have hh'um_eq : (h' ∘ u) (m' + 1) = h (u (m' + 1)) := by
        have hpu : p < u (m' + 1) := huk ▸ hRow.shape.left k (m' + 1) hkm le_rfl
        simp [Function.comp_apply, hh'ne _ (ne_of_gt hpu)]
      rw [E_succ_lt_eps0_mul_omega_iff (by rwa [hh'vm_eq])]
      have himg : E (m' + 1) (h ∘ u) (h ∘ v) := rh.keep (m' + 1) u v hRow huvF
      have himg_cls := (E_succ_lt_eps0_mul_omega_iff (by simpa [Function.comp_apply] using hhvm_lt)).mp himg
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro a b hab hb
        exact hh'_mono _ (huvF a (by omega)).1 _ (huvF b hb).1 (hRow.shape.left a b hab hb)
      · intro a b hab hb
        exact hh'_mono _ (huvF a (by omega)).2 _ (huvF b hb).2 (hRow.shape.right a b hab hb)
      · intro i hi
        rcases hi.eq_or_lt with rfl | hilt
        · rcases (hRow.shape.le (m' + 1) le_rfl).eq_or_lt with heq | hlt
          · simp [Function.comp_apply, heq]
          · exact (hh'_mono _ (huvF (m' + 1) le_rfl).1 _ (huvF (m' + 1) le_rfl).2 hlt).le
        · simp [Function.comp_apply, huv_eq i hilt]
      · intro i hi
        simp [Function.comp_apply, huv_eq i (by omega)]
      · rcases himg_cls.2.2 with heq | ⟨r, hr_gt, hr_le, hR⟩
        · exact Or.inl (by change (h' ∘ u) (m' + 1) = (h' ∘ v) (m' + 1); rw [hh'um_eq, hh'vm_eq]; exact heq)
        · refine Or.inr ⟨r, ?_, ?_, ?_⟩
          · exact (hh'_le (v m')).trans_lt hr_gt
          · change r ≤ (h' ∘ u) (m' + 1); rw [hh'um_eq]; exact hr_le
          · change Reach r ((h' ∘ v) (m' + 1)); rw [hh'vm_eq]; exact hR
    · -- Subcase A2: ∃ k < m, u k < p ∧ v k = p — vacuous below ε₀ · ω
      exact absurd (huv_eq k hkm ▸ hvk) (ne_of_lt huk)
    · -- Subcase A3: ∃ k ≤ m, u k = p ∧ p < v k
      have hkm_eq : k = m := by
        rcases hkm.eq_or_lt with rfl | hlt
        · rfl
        · exfalso; exact ne_of_lt (huk ▸ hvk) (huv_eq k hlt)
      subst k
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · -- m = 0: Reach p (v 0) is impossible in ZFC for q ⋖ p < v 0
        exfalso
        have hR : Reach p (v 0) :=
          hRow.congr
            (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; exact huk)
            (fun i hi => by obtain rfl : i = 0 := Nat.le_zero.mp hi; rfl)
        exact not_reach_of_covBy_lt hqp hvk hR
      · -- m = m' + 1: extract Reach-root r ≤ q, lower u m to q, apply rh.keep + E.weaken
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm0)
        have hcls := (E_succ_lt_eps0_mul_omega_iff hvm_lt).mp hRow
        rcases hcls.2.2 with heq | ⟨r, hr_gt, hr_le, hR⟩
        · exact absurd (huk.symm.trans heq) (ne_of_lt hvk)
        · have hr_lt_p : r < p := by
            rcases (hr_le.trans_eq huk).eq_or_lt with rfl | hlt
            · exact absurd hR (not_reach_of_covBy_lt hqp hvk)
            · exact hlt
          have hr_le_q : r ≤ q := hqp.le_of_lt hr_lt_p
          have hvm'_lt_q : v m' < q := hr_gt.trans_le hr_le_q
          have hlow_row : E (m' + 1) (Function.update u (m' + 1) q) v := by
            rw [E_succ_lt_eps0_mul_omega_iff hvm_lt]
            refine ⟨⟨?_, hRow.shape.right, ?_⟩, ?_, Or.inr ⟨r, hr_gt, by simpa using hr_le_q, hR⟩⟩
            · intro a b hab hb
              rw [Function.update_of_ne (by omega : a ≠ m' + 1)]
              rcases hb.eq_or_lt with hb_eq | hblt
              · rw [hb_eq, Function.update_self]
                rcases (show a ≤ m' by omega).eq_or_lt with ha_eq | halt
                · rw [ha_eq, huv_eq m' (Nat.lt_succ_self m')]; exact hvm'_lt_q
                · exact (hRow.shape.left a m' halt (by omega)).trans
                    (huv_eq m' (Nat.lt_succ_self m') ▸ hvm'_lt_q)
              · rw [Function.update_of_ne hblt.ne]
                exact hRow.shape.left a b hab hb
            · intro i hi
              rcases hi.eq_or_lt with rfl | hilt
              · rw [Function.update_self]; exact (hqp.lt.trans hvk).le
              · rw [Function.update_of_ne hilt.ne]; exact hRow.shape.le i hi
            · intro i hi
              rw [Function.update_of_ne (by omega : i ≠ m' + 1)]
              exact huv_eq i (by omega)
          have hlowF : ∀ i ≤ m' + 1, Function.update u (m' + 1) q i ∈ F ∧ v i ∈ F := by
            intro i hi
            refine ⟨?_, (huvF i hi).2⟩
            rcases hi.eq_or_lt with rfl | hilt
            · simpa using hqF
            · rw [Function.update_of_ne hilt.ne]; exact (huvF i hi).1
          have himg : E (m' + 1) (h ∘ Function.update u (m' + 1) q) (h ∘ v) :=
            rh.keep (m' + 1) _ _ hlow_row hlowF
          have hp_lt_hvm : p < h (v (m' + 1)) :=
            hmove.trans (rh.mono p hpF (v (m' + 1)) (huvF (m' + 1) le_rfl).2 hvk)
          have hweak : E (m' + 1) (Function.update (h ∘ Function.update u (m' + 1) q) (m' + 1) p)
              (Function.update (h ∘ v) (m' + 1) (h (v (m' + 1)))) :=
            E.weaken himg
              (by simp [Function.comp_apply, hhq, hqp.le])
              (by simp [hp_lt_hvm.le])
              (by simp [Function.comp_apply])
              (fun i hi => by
                simpa [Function.comp_apply] using
                  rh.mono (v i) (huvF i hi.le).2 (v (m' + 1)) (huvF (m' + 1) le_rfl).2
                    (hRow.shape.right i (m' + 1) hi le_rfl))
              (Or.inl (Nat.zero_lt_succ m'))
          refine hweak.congr (fun i hi => ?_) (fun i hi => ?_)
          · rcases hi.eq_or_lt with rfl | hilt
            · simp [Function.update_self, Function.comp_apply, huk]
            · have hu_lt : u i < p := huk ▸ hRow.shape.left i (m' + 1) hilt le_rfl
              simp [Function.update_of_ne hilt.ne, Function.comp_apply, ne_of_lt hu_lt]
          · rcases hi.eq_or_lt with rfl | hilt
            · simp [Function.update_self, Function.comp_apply, ne_of_gt hvk]
            · have hv_lt : v i < p :=
                (huv_eq i hilt).symm ▸ (huk ▸ hRow.shape.left i (m' + 1) hilt le_rfl)
              simp [Function.update_of_ne hilt.ne, Function.comp_apply, ne_of_lt hv_lt]
  · -- Case B4: 0 < m ∧ u m = p ∧ v m = p — u = v on ≤ m, so E.refl applies
    have h_eq_all : ∀ i ≤ m, u i = v i := by
      intro i hi
      rcases hi.eq_or_lt with rfl | hilt
      · exact hum.trans hvm.symm
      · exact huv_eq i hilt
    have hinc : ∀ a b, a < b → b ≤ m → (h' ∘ u) a < (h' ∘ u) b := fun a b hab hb =>
      hh'_mono _ (huvF a (by omega)).1 _ (huvF b hb).1 (hRow.shape.left a b hab hb)
    refine (E.refl (n := m) (x := h' ∘ u) hinc).congr (fun _ _ => rfl) (fun i hi => ?_)
    simp [h', Function.comp_apply, h_eq_all i hi]

/-- **Unconditional ZFC general interior successor insertion through `ε₀ · ω`:**
for every `q ⋖ p` in `Ordinal.{0}` and every `c ≤ ε₀ · ω`, `SuccInsertAnyLe q p c` holds. -/
theorem succInsertAnyLe_of_le_eps0_mul_omega {q p c : O} (hqp : q ⋖ p) (hc : c ≤ eps0 * ω) :
    SuccInsertAnyLe q p c :=
  succInsertAnyLe_of_qFree_reset_keep hqp (qFreeResetKeepLe_of_le_eps0_mul_omega hqp hc)

end BelowEps0MulOmega

/-! ### Section 3: General ZFC `IntervalAt` Trap-Witness Localization & `E 1 (q, d) (q, a)` Laws -/

section IntervalLocalization

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Trap-witness localization below the bound `a` (unconditional in ZFC):**
every `IntervalAt a p d` admits a finite trap witness `W' ⊂ a` (`p ∈ W'`, `∀ z ∈ W', z < a`,
`∀ g, Copy a p W' g → g p < d`), with no `[NoMaxOrder]` or extra hypothesis required. -/
theorem trapped_below_bound {a p d : Ω} (hI : IntervalAt a p d) :
    ∃ W' : Finset Ω, p ∈ W' ∧ (∀ z ∈ W', z < a) ∧ ∀ g, Copy a p W' g → g p < d := by
  classical
  obtain ⟨W, hpW, cap⟩ := hI.least.1
  obtain ⟨f₀, hf₀, hpf₀⟩ := above_of_least hI.least W hI.lt
  let W' : Finset Ω := insert p (W.image f₀)
  refine ⟨W', Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzimg
    · exact hI.lt.trans_le hI.le
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzimg
      exact hf₀.bound w hw
  · intro g hg
    have hcomp : Copy a p W (g ∘ f₀) :=
      hf₀.comp (hg.restrict (Finset.subset_insert _ _))
    have hgf : g (f₀ p) < d := cap (g ∘ f₀) hcomp
    rcases hpf₀.eq_or_lt with heq | hlt
    · rwa [heq]
    · exact (hg.mono p (Finset.mem_insert_self _ _) (f₀ p)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f₀ hpW)) hlt).trans hgf

/-- **Successor `E 1 (q, d) (q, a)` induces a `Copy a p` landing strictly below `d`:**
for `q ⋖ p` and `E 1 (cons q (fun _ => d)) (cons q (fun _ => a))`, every finite `F ⊂ a`
admits `f` with `Copy a p F f` and `∀ z ∈ F, f z < d`. -/
theorem copy_of_E1_covBy {a q p d : Ω} (hqp : q ⋖ p)
    (hE : E 1 (cons q (fun _ => d)) (cons q (fun _ => a)))
    (F : Finset Ω) (hlow : ∀ z ∈ F, z < a) :
    ∃ f, Copy a p F f ∧ ∀ z ∈ F, f z < d := by
  classical
  have hqd : q < d := by simpa [cons] using hE.shape.left 0 1 Nat.zero_lt_one le_rfl
  have hda : d ≤ a := by simpa [cons] using hE.shape.le 1 le_rfl
  let G : Finset Ω := insert q F
  have hFG : F ⊆ G := Finset.subset_insert q F
  have hqG : q ∈ G := Finset.mem_insert_self q F
  have hlowG : ∀ z ∈ G, z < cons q (fun _ => a) 1 := by
    intro z hz
    simp only [cons]
    rcases Finset.mem_insert.mp hz with rfl | hzF
    · exact hqd.trans_le hda
    · exact hlow z hzF
  obtain ⟨f, rf⟩ := hE.respond G hlowG
  have hfq : f q = q := by simpa [cons] using rf.pin 0 (Nat.zero_le 1) (by simpa [cons] using hqG)
  refine ⟨f, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x hx y hy hxy => rf.mono x (hFG hx) y (hFG hy) hxy
  · intro x hx hxp
    rcases (hqp.le_of_lt hxp).lt_or_eq with hlt | rfl
    · exact rf.fix x (hFG hx) (by simpa [cons] using hlt)
    · exact hfq
  · intro x hx
    exact (by simpa [cons] using rf.bound x (hFG hx) : f x < d).trans_le hda
  · exact fun n x y hrow hxy =>
      rf.keep n x y hrow fun i hi => ⟨hFG (hxy i hi).1, hFG (hxy i hi).2⟩
  · intro x hx
    simpa [cons] using rf.bound x (hFG hx)

/-- **Trap-witness localization below `d` under `E 1 (q, d) (q, a)`:**
when `q ⋖ p`, `IntervalAt a p d`, and `E 1 (cons q (fun _ => d)) (cons q (fun _ => a))`,
the trap witness localizes strictly below `d`. -/
theorem trapped_below_trap_of_E1_covBy {a q p d : Ω} (hqp : q ⋖ p)
    (hI : IntervalAt a p d)
    (hE : E 1 (cons q (fun _ => d)) (cons q (fun _ => a))) :
    ∃ W'' : Finset Ω, p ∈ W'' ∧ (∀ z ∈ W'', z < d) ∧ ∀ g, Copy a p W'' g → g p < d := by
  classical
  obtain ⟨W', hpW', hW'a, cap'⟩ := trapped_below_bound hI
  let W₁ : Finset Ω := insert q W'
  have hW₁a : ∀ z ∈ W₁, z < a := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact (hqp.lt.trans hI.lt).trans_le hI.le
    · exact hW'a z hz'
  obtain ⟨f₀, hf₀, hf₀d⟩ := copy_of_E1_covBy hqp hE W₁ hW₁a
  have hfq : f₀ q = q := hf₀.fix q (Finset.mem_insert_self _ _) hqp.lt
  have hpf₀ : p ≤ f₀ p := by
    have hq_lt : q < f₀ p :=
      hfq ▸ hf₀.mono q (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hpW') hqp.lt
    exact hqp.ge_of_gt hq_lt
  have hf₀' : Copy a p W' f₀ := hf₀.restrict (Finset.subset_insert _ _)
  let W'' : Finset Ω := insert p (W'.image f₀)
  refine ⟨W'', Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzimg
    · exact hI.lt
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hzimg
      exact hf₀d w (Finset.mem_insert_of_mem hw)
  · intro g hg
    have hcomp : Copy a p W' (g ∘ f₀) :=
      hf₀'.comp (hg.restrict (Finset.subset_insert _ _))
    have hgf : g (f₀ p) < d := cap' (g ∘ f₀) hcomp
    rcases hpf₀.eq_or_lt with heq | hlt
    · rwa [heq]
    · exact (hg.mono p (Finset.mem_insert_self _ _) (f₀ p)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f₀ hpW')) hlt).trans hgf

/-- **Top-coordinate transitivity for `E 1 (q, ·)`:**
`E 1 (q, d) (q, a)` and `E 1 (q, a) (q, b)` compose to `E 1 (q, d) (q, b)`. -/
theorem E1_trans_top {q d a b : Ω}
    (h1 : E 1 (cons q (fun _ => d)) (cons q (fun _ => a)))
    (h2 : E 1 (cons q (fun _ => a)) (cons q (fun _ => b))) :
    E 1 (cons q (fun _ => d)) (cons q (fun _ => b)) := by
  classical
  have hqd : q < d := by simpa [cons] using h1.shape.left 0 1 Nat.zero_lt_one le_rfl
  have hda : d ≤ a := by simpa [cons] using h1.shape.le 1 le_rfl
  have hab : a ≤ b := by simpa [cons] using h2.shape.le 1 le_rfl
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simpa [cons] using hqd
  · intro i j hij hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simpa [cons] using hqd.trans_le (hda.trans hab)
  · rintro (_ | i) hi
    · exact le_rfl
    · obtain rfl : i = 0 := by omega
      simpa [cons] using hda.trans hab
  · obtain ⟨f₂, rf₂⟩ := h2.respond F hlow
    have im (z) (hz : z ∈ F) := Finset.mem_image_of_mem f₂ hz
    obtain ⟨f₁, rf₁⟩ := h1.respond (F.image f₂) (by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      simpa [cons] using rf₂.bound z hz)
    refine ⟨f₁ ∘ f₂, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun x hx y hy hxy => rf₁.mono _ (im x hx) _ (im y hy) (rf₂.mono x hx y hy hxy)
    · intro z hz hzq
      have hfz : f₂ z = z := rf₂.fix z hz hzq
      simpa [Function.comp_apply, hfz] using rf₁.fix (f₂ z) (im z hz) (by rwa [hfz])
    · intro i hi hyF
      rcases i with _ | i
      · have hqF : q ∈ F := by simpa [cons] using hyF
        have hfq₂ : f₂ q = q := by simpa [cons] using rf₂.pin 0 (Nat.zero_le 1) hyF
        have hfq₁ : f₁ q = q := by
          simpa [cons] using rf₁.pin 0 (Nat.zero_le 1) (by simpa [cons, hfq₂] using im q hqF)
        simpa [cons, Function.comp_apply, hfq₂] using hfq₁
      · obtain rfl : i = 0 := by omega
        exact absurd (hlow _ hyF) (lt_irrefl _)
    · intro z hz
      exact rf₁.bound (f₂ z) (im z hz)
    · exact fun m u v hrow huv =>
        rf₁.keep m _ _ (rf₂.keep m u v hrow huv) fun i hi => ⟨im _ (huv i hi).1, im _ (huv i hi).2⟩

/-- **Downward transfer of `FixedParam · q` along `E 1 (q, d) (q, a)`:**
if `E 1 (q, d) (q, a)` holds and `FixedParam a q`, then `FixedParam d q`. -/
theorem fixedParam_trap_of_E1 {a q d : Ω}
    (hE : E 1 (cons q (fun _ => d)) (cons q (fun _ => a)))
    (hfix : FixedParam a q) : FixedParam d q := by
  intro b hdb
  rcases le_total b a with hba | hab
  · have hqd : q < d := by simpa [cons] using hE.shape.left 0 1 Nat.zero_lt_one le_rfl
    have hweak := E.weaken hE (e := d) (c := b) (by simp [cons]) hdb (by simp [cons, hba])
      (fun i hi => by
        obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
        simpa [cons] using hqd.trans_le hdb)
      (Or.inl Nat.zero_lt_one)
    refine hweak.congr (fun i hi => ?_) (fun i hi => ?_)
    · rcases i with _ | i
      · simp [cons]
      · obtain rfl : i = 0 := by omega
        simp [cons]
    · rcases i with _ | i
      · simp [cons]
      · obtain rfl : i = 0 := by omega
        simp [cons]
  · exact E1_trans_top hE (hfix b hab)

end IntervalLocalization

/-! ### Section 4: `R1Calculator` Kernel Checks below `ε₀` (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def noteOmega : ONote := ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 ONote.zero
private def noteOmegaSucc : ONote :=
  ONote.oadd (ONote.oadd ONote.zero 1 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero)
private def noteOmegaSq : ONote :=
  ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 ONote.zero
private def noteOmegaSqSucc : ONote :=
  ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 (ONote.oadd ONote.zero 1 ONote.zero)
private def noteOmegaSqPlusOmega : ONote :=
  ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 noteOmega
private def noteOmegaSqPlusOmegaSucc : ONote :=
  ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 noteOmegaSucc

/-- `endpoint (ω + 1) = ω + 1`: successor `ω + 1` reaches nothing strictly above itself
(matching `not_reach_of_covBy_lt`). -/
example : endpoint noteOmegaSucc = noteOmegaSucc := by decide

/-- `endpoint (ω² + 1) = ω² + 1`: successor `ω² + 1` reaches nothing strictly above itself. -/
example : endpoint noteOmegaSqSucc = noteOmegaSqSucc := by decide

/-- `¬ (ω² + 1 ≤₁ ω² + ω)` and `¬ (ω² + 1 ≤₁ ω² + ω + 1)`. -/
example : intervalCheck ⟨noteOmegaSqSucc, by decide⟩ ⟨noteOmegaSqPlusOmega, by decide⟩ = false := by decide
example : intervalCheck ⟨noteOmegaSqSucc, by decide⟩ ⟨noteOmegaSqPlusOmegaSucc, by decide⟩ = false := by decide

/-- `ω² ≤₁ ω² + 1` while `¬ (ω² ≤₁ ω² + ω)` and `¬ (ω² + 1 ≤₁ ω² + ω)`. -/
example : intervalCheck ⟨noteOmegaSq, by decide⟩ ⟨noteOmegaSqSucc, by decide⟩ = true := by decide
example : intervalCheck ⟨noteOmegaSq, by decide⟩ ⟨noteOmegaSqPlusOmega, by decide⟩ = false := by decide
example : intervalCheck ⟨noteOmegaSq, by decide⟩ ⟨noteOmegaSqPlusOmegaSucc, by decide⟩ = false := by decide

/-- `ω ≤₁ ω + 1` while `¬ (ω + 1 ≤₁ ω² + ω)`. -/
example : intervalCheck ⟨noteOmega, by decide⟩ ⟨noteOmegaSucc, by decide⟩ = true := by decide
example : intervalCheck ⟨noteOmegaSucc, by decide⟩ ⟨noteOmegaSqPlusOmega, by decide⟩ = false := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.JointPinsQFreeResetReduction

#print axioms LogicUnity.CrossRepo.JointPinsQFreeResetReduction.not_reach_of_covBy_lt
#print axioms LogicUnity.CrossRepo.JointPinsQFreeResetReduction.E_lower_top_source_covBy_of_limit
#print axioms LogicUnity.CrossRepo.JointPinsQFreeResetReduction.reset_keep_top_source_of_limit
#print axioms LogicUnity.CrossRepo.JointPinsQFreeResetReduction.qFreeResetKeepLe_of_strict
#print axioms LogicUnity.CrossRepo.JointPinsQFreeResetReduction.succInsertAnyLe_of_strictQFree_reset_keep
#print axioms LogicUnity.CrossRepo.JointPinsQFreeResetReduction.not_strictQFree_reset_keep_of_succ_leastFailParam
#print axioms LogicUnity.CrossRepo.JointPinsQFreeResetReduction.qFreeResetKeepLe_of_le_eps0_mul_omega
#print axioms LogicUnity.CrossRepo.JointPinsQFreeResetReduction.succInsertAnyLe_of_le_eps0_mul_omega
#print axioms LogicUnity.CrossRepo.JointPinsQFreeResetReduction.trapped_below_bound
#print axioms LogicUnity.CrossRepo.JointPinsQFreeResetReduction.copy_of_E1_covBy
#print axioms LogicUnity.CrossRepo.JointPinsQFreeResetReduction.trapped_below_trap_of_E1_covBy
#print axioms LogicUnity.CrossRepo.JointPinsQFreeResetReduction.E1_trans_top
#print axioms LogicUnity.CrossRepo.JointPinsQFreeResetReduction.fixedParam_trap_of_E1
