import LogicUnity.CrossRepo.Wilken2021Compare
import LogicUnity.CrossRepo.Wilken2021OneInf

/-!
# Wilken 2021, Theorem 2.13 and Corollary 2.14: `Tⁿₘ ∩ Ωₘ₊₁ = θⁿₘ`

Clean-room, ordinal-only.  `T Ω n m = Cⁿₘ(Ωₘ₊₂, 0)` (Def. 2.5) is from `Wilken2021Compare`,
`bigTheta`/`thetaSup` (`Θⁿₘ(k)`, `θⁿₘ`, Def. 2.12) from `Wilken2021OneInf`.

Proved (from `Ladder Ω`):
* `bigTheta_lt_succ`, `bigTheta_strictMono`, `lt_thetaSup` — `k ↦ Θⁿₘ(k)` is strictly increasing;
* `union_closed` — the covering argument: `Cⁿₘ(α, 0)` lies in the directed union
  `⋃ⱼ Cⁿₘ(Aⱼ, ϑⁿₘ(Aⱼ))` once every element below `α` of that union is below some `Aⱼ`;
* `T_iff_lt_thetaSup` — **Theorem 2.13**: `x ∈ Tⁿₘ ↔ x < θⁿₘ` for `x < Ωₘ₊₁`;
* `dom` — the end-extension domain of `ϑⁿₖ` (`θⁿₖ₊₁` for `k + 1 < n`, `Ωₙ` for `k = n - 1`);
* `lt_dom` — **Corollary 2.14**: every `ξ ∈ Cⁿₘ(α, β) ∩ Ωₖ₊₂` (`β ≤ Ωₘ₊₁`, `m ≤ k < n`) is
  below `θⁿₖ₊₁` (resp. `Ωₙ`), so every term `ϑⁿₖ(ξ)` of the hull has `ξ < θⁿₖ₊₁`;
* `Tp_of_lt_dom` — conversely every ordinal below `dom` lies in `Tⁿₖ₊₁`;
* `T_dom` — `Tⁿₘ = Cⁿₘ(dom, 0)`: only arguments below `θⁿₘ₊₁` are ever collapsed.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-- The end-extension domain of `ϑⁿₖ`: `θⁿₖ₊₁` for `k + 1 < n`, and `Ωₙ` at the top level
`k = n - 1` (Wilken's convention is `θⁿₙ := θⁿₙ₋₁ < Ωₙ`; `Ωₙ` is larger). -/
noncomputable def dom (Ω : ℕ → Ordinal.{0}) (n k : ℕ) : Ordinal.{0} :=
  if k + 1 < n then thetaSup Ω n (k + 1) else Ω (k + 1)

/-- The covering argument behind Theorem 2.13. -/
theorem union_closed {n m : ℕ} (A : ℕ → Ordinal.{0}) (hA : Monotone A)
    (hB : Monotone fun j => theta Ω n m (A j)) {α : Ordinal.{0}}
    (hcov : ∀ ξ, (∃ j, C Ω n m (A j) (theta Ω n m (A j)) ξ) → ξ < α → ∃ j, ξ < A j)
    {x : Ordinal.{0}} (h : C Ω n m α 0 x) : ∃ j, C Ω n m (A j) (theta Ω n m (A j)) x := by
  induction h with
  | lowΩ hx => exact ⟨0, Hull.lowΩ hx⟩
  | lowβ hx => exact absurd hx (not_lt_zero0 _)
  | add _ _ ih₁ ih₂ =>
    obtain ⟨i, hi⟩ := ih₁
    obtain ⟨j, hj⟩ := ih₂
    exact ⟨max i j, Hull.add (hi.mono (hA (le_max_left _ _)) (hB (le_max_left _ _)))
      (hj.mono (hA (le_max_right _ _)) (hB (le_max_right _ _)))⟩
  | high hk hkn hξ _ ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨j, Hull.high hk hkn hξ hj⟩
  | @self ξ hξ _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := hcov ξ ⟨i, hi⟩ hξ
    exact ⟨max i j, Hull.self (hj.trans_le (hA (le_max_right _ _)))
      (hi.mono (hA (le_max_left _ _)) (hB (le_max_left _ _)))⟩

section Segment

variable (L : Ladder Ω)
include L

theorem bigTheta_lt_succ {n j : ℕ} (hj : j < n) (k : ℕ) :
    bigTheta Ω n k j < bigTheta Ω n (k + 1) j := by
  suffices H : ∀ d j, j + 1 + d = n → bigTheta Ω n k j < bigTheta Ω n (k + 1) j from
    H (n - (j + 1)) j (by omega)
  intro d
  induction d with
  | zero =>
    intro j hjd
    rw [bigTheta_top (by omega), bigTheta_top (by omega), Function.iterate_succ_apply']
    exact lt_theta (by omega) L (iterate_collapse L (by omega) k).1
  | succ d ih =>
    intro j hjd
    have hlt : j + 1 < n := by omega
    rw [bigTheta_of_lt hlt, bigTheta_of_lt hlt]
    have h1 := bigTheta_collapse L hlt k
    have h2 := bigTheta_collapse L hlt (k + 1)
    exact theta_lt_theta (by omega) (ih (j + 1) (by omega))
      (theta_lt_of_mem (by omega) L (L.pos _) (h2.2 j (Nat.lt_succ_self j) _ 0))
      (h1.2 j (Nat.lt_succ_self j) _ _)
      (theta_lt_of_mem (by omega) L (L.pos _) (h1.2 j (Nat.lt_succ_self j) _ 0))

theorem bigTheta_strictMono {n j : ℕ} (hj : j < n) : StrictMono fun k => bigTheta Ω n k j :=
  strictMono_nat_of_lt_succ (bigTheta_lt_succ L hj)

theorem lt_thetaSup {n j : ℕ} (hj : j < n) (k : ℕ) : bigTheta Ω n k j < thetaSup Ω n j :=
  (bigTheta_lt_succ L hj k).trans_le (Ordinal.le_iSup (fun k => bigTheta Ω n k j) (k + 1))

/-- The top-level iterates `(ϑⁿₘ)^k(0)` lie in `Cⁿₘ(α, β)` once `Ωₘ₊₁ ≤ α`. -/
theorem iterate_mem {n m : ℕ} (hm : m < n) {α β : Ordinal.{0}} (hα : Ω (m + 1) ≤ α) (k : ℕ) :
    C Ω n m α β ((theta Ω n m)^[k] 0) := by
  induction k with
  | zero => exact Hull.zero_mem L
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Hull.self (((iterate_collapse L hm k).1.trans_le hα)) ih

theorem bigTheta_mem_T {n m : ℕ} (hm : m < n) (k : ℕ) : T Ω n m (bigTheta Ω n k m) := by
  by_cases h : m + 1 < n
  · rw [bigTheta_of_lt h]
    exact Hull.self (bigTheta_collapse L h k).1 ((bigTheta_collapse L h k).2 m (Nat.lt_succ_self m) _ _)
  · rw [bigTheta_top h]
    exact iterate_mem L hm (L.lt_succ (m + 1)).le k

/-- **Theorem 2.13** (= 3.14 of [55]): `Tⁿₘ ∩ Ωₘ₊₁ = θⁿₘ`. -/
theorem T_iff_lt_thetaSup {n m : ℕ} (hm : m < n) {x : Ordinal.{0}} (hx : x < Ω (m + 1)) :
    T Ω n m x ↔ x < thetaSup Ω n m := by
  suffices H : ∀ d m, m + 1 + d = n → ∀ x, x < Ω (m + 1) → (T Ω n m x ↔ x < thetaSup Ω n m) from
    H (n - (m + 1)) m (by omega) x hx
  intro d
  induction d with
  | zero =>
    intro m hmd x hx
    have hm : m < n := by omega
    have htop : ¬ m + 1 < n := by omega
    refine ⟨fun h => ?_, fun h => ?_⟩
    · -- covering by the iterates `Aⱼ = (ϑⁿₘ)^j(0)`
      let A : ℕ → Ordinal.{0} := fun j => bigTheta Ω n j m
      have hAB : ∀ j, theta Ω n m (A j) = A (j + 1) := fun j => by
        simp only [A, bigTheta_top htop, Function.iterate_succ_apply']
      have hA : Monotone A := (bigTheta_strictMono L hm).monotone
      have hB : Monotone fun j => theta Ω n m (A j) := fun i j hij => by
        simp only [hAB]; exact hA (by omega)
      have hcoll : ∀ j, theta Ω n m (A j) < Ω (m + 1) := fun j => by
        rw [hAB]; exact (bigTheta_collapse L hm (j + 1)).1
      have hcov : ∀ ξ, (∃ j, C Ω n m (A j) (theta Ω n m (A j)) ξ) → ξ < Ω (m + 2) →
          ∃ j, ξ < A j := by
        rintro ξ ⟨j, hj⟩ _
        have hξ : ξ < Ω (m + 1) := Tp_top_lt L (by omega) (lift L le_rfl hm (theta_le hm) hj)
        exact ⟨j + 1, by rw [← hAB]; exact (lt_theta_iff hm (hcoll j)).2 ⟨hj, hξ⟩⟩
      obtain ⟨j, hj⟩ := union_closed A hA hB hcov h
      exact ((lt_theta_iff hm (hcoll j)).2 ⟨hj, hx⟩).trans_le
        ((hAB j).le.trans (Ordinal.le_iSup (fun k => bigTheta Ω n k m) (j + 1)))
    · obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 h
      exact hull_closed hm L _ 0 (L.pos _) _ (bigTheta_mem_T L hm k)
        (bigTheta_collapse L hm k).1 x hk
  | succ d ih =>
    intro m hmd x hx
    have hm : m < n := by omega
    have hmn : m + 1 < n := by omega
    refine ⟨fun h => ?_, fun h => ?_⟩
    · let A : ℕ → Ordinal.{0} := fun j => bigTheta Ω n j (m + 1)
      have hAB : ∀ j, theta Ω n m (A j) = bigTheta Ω n j m := fun j => (bigTheta_of_lt hmn).symm
      have hA : Monotone A := (bigTheta_strictMono L hmn).monotone
      have hB : Monotone fun j => theta Ω n m (A j) := fun i j hij => by
        simp only [hAB]; exact (bigTheta_strictMono L hm).monotone hij
      have hcoll : ∀ j, theta Ω n m (A j) < Ω (m + 1) := fun j => by
        rw [hAB]; exact (bigTheta_collapse L hm j).1
      have hcov : ∀ ξ, (∃ j, C Ω n m (A j) (theta Ω n m (A j)) ξ) → ξ < Ω (m + 2) →
          ∃ j, ξ < A j := by
        rintro ξ ⟨j, hj⟩ hξ
        have hT : T Ω n (m + 1) ξ := (Tp_iff_T L hmn).1 (lift L le_rfl hm (theta_le hm) hj)
        exact Ordinal.lt_iSup_iff.1 ((ih (m + 1) (by omega) ξ hξ).1 hT)
      obtain ⟨j, hj⟩ := union_closed A hA hB hcov h
      exact ((lt_theta_iff hm (hcoll j)).2 ⟨hj, hx⟩).trans_le
        ((hAB j).le.trans (Ordinal.le_iSup (fun k => bigTheta Ω n k m) j))
    · obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 h
      exact hull_closed hm L _ 0 (L.pos _) _ (bigTheta_mem_T L hm k)
        (bigTheta_collapse L hm k).1 x hk

/-- **Corollary 2.14** (= 3.15 of [55]): elements of `Cⁿₘ(α, β)` below `Ωₖ₊₂` lie below the
end-extension domain of `ϑⁿₖ`; so all terms `ϑⁿₖ(η)` occurring in a hull have `η < θⁿₖ₊₁`. -/
theorem lt_dom {n m k : ℕ} (hmk : m ≤ k) (hk : k < n) {α β x : Ordinal.{0}}
    (hβ : β ≤ Ω (m + 1)) (h : C Ω n m α β x) (hx : x < Ω (k + 2)) : x < dom Ω n k := by
  have hT := lift L hmk hk hβ h
  unfold dom
  split_ifs with hkn
  · exact (T_iff_lt_thetaSup L hkn hx).1 ((Tp_iff_T L hkn).1 hT)
  · exact Tp_top_lt L (by omega) hT

theorem Tp_of_lt_dom {n k : ℕ} {x : Ordinal.{0}} (hx : x < dom Ω n k) :
    Tp Ω n k x := by
  unfold dom at hx
  split_ifs at hx with hkn
  · exact (Tp_iff_T L hkn).2 ((T_iff_lt_thetaSup L hkn (hx.trans (thetaSup_lt L hkn))).2 hx)
  · exact Hull.lowβ hx

theorem dom_le {n k : ℕ} : dom Ω n k ≤ Ω (k + 2) := by
  unfold dom
  split_ifs with h
  · exact (thetaSup_lt L h).le
  · exact (L.lt_succ (k + 1)).le

/-- `Tⁿₘ = Cⁿₘ(dom, 0)`: only arguments below `θⁿₘ₊₁` (resp. `Ωₙ`) are ever collapsed. -/
theorem T_dom {n m : ℕ} (hm : m < n) {x : Ordinal.{0}} (h : T Ω n m x) :
    C Ω n m (dom Ω n m) 0 x := by
  unfold T at h
  induction h with
  | lowΩ hx => exact Hull.lowΩ hx
  | lowβ hx => exact absurd hx (not_lt_zero0 _)
  | add _ _ ih₁ ih₂ => exact Hull.add ih₁ ih₂
  | high hk hkn hξ _ ih => exact Hull.high hk hkn hξ ih
  | self hξ hmem ih => exact Hull.self (lt_dom L le_rfl hm zero_le hmem hξ) ih

end Segment

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.union_closed
#print axioms LogicUnity.CrossRepo.Wilken2021.bigTheta_lt_succ
#print axioms LogicUnity.CrossRepo.Wilken2021.bigTheta_strictMono
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_thetaSup
#print axioms LogicUnity.CrossRepo.Wilken2021.iterate_mem
#print axioms LogicUnity.CrossRepo.Wilken2021.bigTheta_mem_T
#print axioms LogicUnity.CrossRepo.Wilken2021.T_iff_lt_thetaSup
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_dom
#print axioms LogicUnity.CrossRepo.Wilken2021.Tp_of_lt_dom
#print axioms LogicUnity.CrossRepo.Wilken2021.dom_le
#print axioms LogicUnity.CrossRepo.Wilken2021.T_dom
