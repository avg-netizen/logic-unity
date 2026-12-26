import LogicUnity.CrossRepo.RoadPatOrdNotCN
import LogicUnity.CrossRepo.RoadPatOrdTrans
import LogicUnity.CrossRepo.RoadPatMatRefl

/-!
# Row 35 (`pattern-order`, §8–9): a candidate pair for the incompleteness of `(D, W, R, T, T⁺, LSR₁)` at Order 3, and Multi-Point Parameterized Limit-Source Reflection

(By Gemini. Header corrected when filed, N:integrate-gemini-12: incompleteness is not proved in this module, in spite of its name; it follows from
`¬ DerivesLSR BStar PStar`, which is proved in `GeminiPatOrdLSRRefute`, N:integrate-evening.)

Works on, and does not settle, the open question at the end of `pattern-order/NOTE.md` (§8–9) and `BLOCKED-OPUS56.md` Row 35:
whether adding the 1-point limit-source reflection rule `LSR₁` (from `GeminiPatOrdPairPA` /
`GeminiPatOrdHigherLSR`) to `(D, W, R, T, T⁺)` makes the order-3 pattern calculus complete.

**Partial.** Proves the general multi-point parameterized LSR law,
soundness and D-and-W-last for `(D, W, R, T, T⁺, LSR₁)` in every pure or additive presentation
`presents A b R` (`A 1 ∧ A 2 ∧ A 3`), and constructs the order-3 pair `(PStar, BStar)` with
`HasPatCoverTop R PStar γ ↔ HasPatCoverTop R BStar γ`, `DerivesLSR PStar BStar`, and
`¬ DerivesLSR PStar (plus BStar)`. The remaining syntactic half `¬ DerivesLSR BStar PStar`
is in `GeminiPatOrdLSRRefute`.

## Main Theorems

1. **General Multi-Point Parameterized Limit-Source Reflection (`limit_source_reflection_param`)**:
   In every presentation `presents A b R` (`b : Bool`), for all `m ≥ 3` with
   `∀ r, 1 ≤ r → r ≤ m → A r` and any `k : ℕ`, if `bnd < a₀ < a₁ < a₂` with `R m a₀ a₁`,
   `R 1 a₁ a₂`, and `b : Fin k → Ordinal` with `∀ i, a₀ < b i ∧ b i < a₁ ∧ R 2 (b i) a₁`,
   then there exist `p₀` and `b' : Fin k → Ordinal` with `bnd < p₀`, `∀ i, p₀ < b' i ∧ b' i < a₀`,
   and `∀ i j, b i < b j → b' i < b' j` such that `R 2 p₀ a₀`, `∀ i, R 2 (b' i) a₀`, and
   for every `d` with `a₀ ≤ d` and `R 2 a₀ d`, `d` is a limit of `δ < d` satisfying
   `R m p₀ δ ∧ ∀ i, R 2 (b' i) δ`.

2. **Soundness & D-and-W-Last for `(D, W, R, T, T⁺, LSR₁)`**:
   - `isClosure_LSR1`: the explicit relation `lsd.lsrRel` is the exact pattern closure (`IsClosure`)
     of the raw `LSR₁` relations (`old`, `p₀ ≤₂ emb a`, `p₀ ≤₃ δ`).
   - `derivesLSR_iff_covered`: `D` and `W` can be pushed to the end of any `(D, W, R, T, T⁺, LSR₁)`
     derivation.
   - `derivesLSR_sound`: every `(D, W, R, T, T⁺, LSR₁)` derivation preserves `HasPatCoverLe R · γ`
     in every presentation `presents A b R` (`A 1 ∧ A 2 ∧ A 3`).

3. **Order-3 Candidate Counterexample Pair `(PStar, BStar)` (Semantic Equivalence & One-Sided Unprovability)**:
   - `PStar_derivesLSR_BStar`: `DerivesLSR PStar BStar`.
   - `hasPatCoverTop_PStar_iff_BStar`: `HasPatCoverTop R PStar γ ↔ HasPatCoverTop R BStar γ`
     in every presentation `presents A b R` (`A 1 ∧ A 2 ∧ A 3`).
   - `BStar_realizable`: `BStar` is realizable in `canon (fun _ => True) false`.
   - `PStar_not_derivesLSR_plus_BStar`: `¬ DerivesLSR PStar (plus BStar)`.
   (The remaining syntactic half `¬ DerivesLSR BStar PStar`: `GeminiPatOrdLSRRefute.BStar_not_derivesLSR_PStar`.)
-/

namespace LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push
open LogicUnity.CrossRepo.RnFirstPairWitness (push)
open LogicUnity.CrossRepo.PatMat
open LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN (Pat)
open LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN.Pat
open LogicUnity.CrossRepo.RoadPatOrdNotCN

private abbrev O := Ordinal.{0}

/-! ### Part 1: Multi-Point Parameterized Limit-Source Reflection (`m ≥ 3`, arbitrary `k`) -/

private lemma row_le_of_row {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hAk : A k) (hAm : A m) {x y : O} (h : R m x y) : R k x y := by
  have hm : 1 ≤ m := le_trans hk hkm
  have H := (hR.2 m hm hAm x y).1 h
  exact (hR.2 k hk hAk x y).2 ⟨H.1, fun bs hbs => H.2 bs (hbs.trans hkm)⟩

private lemma row_refl' {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k) (x : O) : R k x x :=
  (hR.2 k hk hAk x x).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

private lemma exists_bound_lt {k : ℕ} {β : O} (hβ : 0 < β) (w : Fin k → O) (hw : ∀ j, w j < β) :
    ∃ M < β, ∀ j, w j ≤ M := by
  induction k with
  | zero => exact ⟨0, hβ, fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨M, hMβ, hM⟩ := ih (fun j => w j.castSucc) (fun j => hw j.castSucc)
    refine ⟨max M (w (Fin.last k)), max_lt hMβ (hw (Fin.last k)), fun j => ?_⟩
    refine Fin.lastCases (le_max_right _ _) (fun i => (hM i).trans (le_max_left _ _)) j

/-- Right limit-closure of `R 2` along a cofinal set of `δ < β` with `R 2 a δ`. -/
private lemma rowTwo_closed_right_of_cofinal {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (hA2 : A 2) {a β : O} (hab : a < β)
    (hcof : ∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 2 a δ) :
    R 2 a β := by
  have hβ0 : 0 < β := (zero_le : (0 : O) ≤ a).trans_lt hab
  refine (hR.2 2 (by decide) hA2 a β).mpr ⟨hab.le, fun blocks hlen n p hs v hv => ?_⟩
  rcases blocks with _ | ⟨k₁, _ | ⟨k₂, rest⟩⟩
  · simp [sigma]
  · constructor
    · rintro ⟨w, hw, hnot⟩
      exact ⟨w, fun j => (hw j).trans hab, hnot⟩
    · rintro ⟨w, hw, hnot⟩
      obtain ⟨M, hMβ, hM⟩ := exists_bound_lt hβ0 w hw
      obtain ⟨δ, hMδ, _, hRaδ⟩ := hcof (max a M) (max_lt hab hMβ)
      have hwδ : ∀ j, w j < δ := fun j => (hM j).trans_lt ((le_max_right a M).trans_lt hMδ)
      exact (((hR.2 2 (by decide) hA2 a δ).1 hRaδ).2 [k₁] (by simp) n p hs v hv).2 ⟨w, hwδ, hnot⟩
  · have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst hrest
    have hs1 : p.inScope ([k₂].sum + (k₁ + n)) := by
      have : [k₂].sum + (k₁ + n) = [k₁, k₂].sum + n := by simp; omega
      rwa [this]
    constructor
    · rintro ⟨w₁, hw₁, hnot⟩
      refine ⟨w₁, fun j => (hw₁ j).trans hab, fun hβ1 => ?_⟩
      rcases hβ1 with ⟨w₂, hw₂, hnot₂⟩
      obtain ⟨M, hMβ, hM⟩ := exists_bound_lt hβ0 w₂ hw₂
      obtain ⟨δ, hMδ, _, hRaδ⟩ := hcof (max a M) (max_lt hab hMβ)
      have hw₂δ : ∀ j, w₂ j < δ := fun j => (hM j).trans_lt ((le_max_right a M).trans_lt hMδ)
      have hpw₁a : ∀ i < k₁ + n, push k₁ w₁ v i < a := fun i hi => by
        unfold push; split
        · exact hw₁ _
        · exact hv _ (by omega)
      exact hnot ((((hR.2 2 (by decide) hA2 a δ).1 hRaδ).2 [k₂] (by simp) (k₁ + n) p hs1
        (push k₁ w₁ v) hpw₁a).2 ⟨w₂, hw₂δ, hnot₂⟩)
    · rintro ⟨w₁, hw₁, hnot⟩
      obtain ⟨M, hMβ, hM⟩ := exists_bound_lt hβ0 w₁ hw₁
      obtain ⟨δ, hMδ, hδβ, hRaδ⟩ := hcof (max a M) (max_lt hab hMβ)
      have hw₁δ : ∀ j, w₁ j < δ := fun j => (hM j).trans_lt ((le_max_right a M).trans_lt hMδ)
      have hnotδ : ¬ sigma R A b δ p [k₂] (push k₁ w₁ v) := fun hδ1 => by
        rcases hδ1 with ⟨w₂, hw₂, hnot₂⟩
        exact hnot ⟨w₂, fun j => (hw₂ j).trans hδβ, hnot₂⟩
      exact (((hR.2 2 (by decide) hA2 a δ).1 hRaδ).2 [k₁, k₂] (by simp) n p hs v hv).2
        ⟨w₁, hw₁δ, hnotδ⟩

/-- **General Multi-Point Parameterized Limit-Source Reflection (`m ≥ 3`, arbitrary `k`)**:
In every pure or additive presentation `presents A b R`, if `bnd < a₀ < a₁ < a₂` with
`R m a₀ a₁`, `R 1 a₁ a₂`, and `b : Fin k → O` in `(a₀, a₁)` with `R 2 (b i) a₁`, then there exist
`p₀` and `b' : Fin k → O` in `(bnd, a₀)` preserving the order of `b` such that `R 2 p₀ a₀`,
`∀ i, R 2 (b' i) a₀`, and for every `d ≥ a₀` with `R 2 a₀ d`, `d` is a limit of `δ < d`
satisfying `R m p₀ δ ∧ ∀ i, R 2 (b' i) δ`. -/
theorem limit_source_reflection_param {R : Rows} {A : ℕ → Prop} {bb : Bool}
    (hR : presents A bb R) {m : ℕ} (hm : 3 ≤ m)
    (hA : ∀ r, 1 ≤ r → r ≤ m → A r) {k : ℕ}
    {bnd a₀ a₁ a₂ : O} (hbnd : bnd < a₀) (ha01 : a₀ < a₁) (ha12 : a₁ < a₂)
    (hRm : R m a₀ a₁) (hR1 : R 1 a₁ a₂)
    (b : Fin k → O) (hb_lo : ∀ i, a₀ < b i) (hb_hi : ∀ i, b i < a₁)
    (hb_R2 : ∀ i, R 2 (b i) a₁) :
    ∃ (p₀ : O) (b' : Fin k → O),
      bnd < p₀ ∧ p₀ < a₀ ∧
      (∀ i, p₀ < b' i ∧ b' i < a₀) ∧
      (∀ i j, b i < b j → b' i < b' j) ∧
      R 2 p₀ a₀ ∧ (∀ i, R 2 (b' i) a₀) ∧
      ∀ d : O, a₀ ≤ d → R 2 a₀ d →
        ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ ∧ ∀ i, R 2 (b' i) δ := by
  have hA1 : A 1 := hA 1 le_rfl (by omega)
  have hA2 : A 2 := hA 2 (by decide) (by omega)
  have hA3 : A 3 := hA 3 (by decide) hm
  have hAm : A m := hA m (by omega) le_rfl
  have ha0_pos : 0 < a₀ := (zero_le : (0 : O) ≤ bnd).trans_lt hbnd
  have ha1_pos : 0 < a₁ := ha0_pos.trans ha01
  -- Step 1: `Bad0` on `1 + (1 + (k + 1))` vars: v 0 = δ, v 1 = q, v 2 = p₀, v (3+i) = b' i
  have hr0 : 0 < 1 + (1 + (k + 1)) := by omega
  have hBad0 : Sg R A bb 0 (1 + (1 + (k + 1))) (fun _ v =>
      (v 0 ≤ v 1 ∨ ¬ R m (v 2) (v 0)) ∨ ∃ i : Fin k, ¬ R 2 (v (3 + i.val)) (v 0)) := by
    refine ((sg_le 0 (by omega) (by omega)).or
      (sg_not_row 0 hAm (by omega) (by omega))).or ?_
    exact Sg.exFin hr0 fun i => sg_not_row 0 hA2 (by omega) (by omega)
  -- Step 2: `Good1` (Σ₁) on `1 + (k + 1)` vars: v 0 = q, v 1 = p₀, v (2+i) = b' i
  have hGood1_raw := Sg.ex (m := 1) hBad0
  have hGood1 : Sg R A bb 1 (1 + (k + 1)) (fun L v =>
      ∃ δ < L, v 0 < δ ∧ R m (v 1) δ ∧ ∀ i : Fin k, R 2 (v (2 + i.val)) δ) := by
    refine hGood1_raw.congr fun L _ v => ?_
    constructor
    · rintro ⟨δ, hδ, hqδ, hRmδ, hR2δ⟩
      refine ⟨fun _ => δ, fun _ => hδ, ?_⟩
      rintro ((h1 | h2) | ⟨i, hi⟩)
      · simp [push] at h1; exact not_le.mpr hqδ h1
      · simp [push] at h2; exact h2 hRmδ
      · have heq : push 1 (fun _ => δ) v (3 + i.val) = v (2 + i.val) := by
          unfold push; split_ifs with h1
          · omega
          · congr 1; omega
        rw [heq] at hi; simp [push] at hi; exact hi (hR2δ i)
    · rintro ⟨a, ha, hnot⟩
      refine ⟨a 0, ha 0, ?_, ?_, ?_⟩
      · have : ¬ (push 1 a v 0 ≤ push 1 a v 1) := fun h => hnot (.inl (.inl h))
        simpa [push] using this
      · have : ¬ ¬ R m (push 1 a v 2) (push 1 a v 0) := fun h => hnot (.inl (.inr h))
        simpa [push] using this
      · intro i
        have : ¬ ¬ R 2 (push 1 a v (3 + i.val)) (push 1 a v 0) :=
          fun h => hnot (.inr ⟨i, h⟩)
        have heq : push 1 a v (3 + i.val) = v (2 + i.val) := by
          unfold push; split_ifs with h1
          · omega
          · congr 1; omega
        simpa [push, heq] using this
  -- Step 3: `Fail2` (Σ₂) on `k + 1` vars: v 0 = p₀, v (1+i) = b' i
  have hFail2_raw := Sg.ex (m := 1) hGood1
  have hFail2 : Sg R A bb 2 (k + 1) (fun L v =>
      ∃ q < L, ¬ ∃ δ < L, q < δ ∧ R m (v 0) δ ∧ ∀ i : Fin k, R 2 (v (1 + i.val)) δ) := by
    refine hFail2_raw.congr fun L _ v => ?_
    constructor
    · rintro ⟨q, hq, hnot⟩
      refine ⟨fun _ => q, fun _ => hq, fun ⟨δ, hδ, hqδ, hRmδ, hR2δ⟩ => hnot ⟨δ, hδ, ?_, ?_, ?_⟩⟩
      · simpa [push] using hqδ
      · simpa [push] using hRmδ
      · intro i
        have heq : push 1 (fun _ => q) v (2 + i.val) = v (1 + i.val) := by
          unfold push; split_ifs with h1
          · omega
          · congr 1; omega
        simpa [heq] using hR2δ i
    · rintro ⟨a, ha, hnot⟩
      refine ⟨a 0, ha 0, fun ⟨δ, hδ, hqδ, hRmδ, hR2δ⟩ => hnot ⟨δ, hδ, ?_, ?_, ?_⟩⟩
      · simpa [push] using hqδ
      · simpa [push] using hRmδ
      · intro i
        have heq : push 1 a v (2 + i.val) = v (1 + i.val) := by
          unfold push; split_ifs with h1
          · omega
          · congr 1; omega
        simpa [heq] using hR2δ i
  -- Step 4: `Bad2` (Σ₂) on `(k + 1) + 1` vars: v 0 = p₀, v (1+i) = b' i, v (k+1) = bnd
  have hr2 : 0 < (k + 1) + 1 := by omega
  have hFail2_ren : Sg R A bb 2 ((k + 1) + 1) (fun L v =>
      ∃ q < L, ¬ ∃ δ < L, q < δ ∧ R m (v 0) δ ∧ ∀ i : Fin k, R 2 (v (1 + i.val)) δ) := by
    refine (hFail2.ren (r' := (k + 1) + 1) (fun i => i) (fun i hi => by omega)).congr
      fun _ _ _ => Iff.rfl
  have hBad2 : Sg R A bb 2 ((k + 1) + 1) (fun L v =>
      (((v 0 ≤ v (k + 1) ∨ ∃ i : Fin k, v (1 + i.val) ≤ v 0) ∨
        ∃ i : Fin k, ∃ j : Fin k, b i < b j ∧ v (1 + j.val) ≤ v (1 + i.val)) ∨
        ∃ q < L, ¬ ∃ δ < L, q < δ ∧ R m (v 0) δ ∧ ∀ i : Fin k, R 2 (v (1 + i.val)) δ)) := by
    refine ((((sg_le 2 (by omega) (by omega)).or
      (Sg.exFin hr2 fun i => sg_le 2 (by omega) (by omega))).or
      (Sg.exFin hr2 fun i => Sg.exFin hr2 fun j =>
        (sg_le 2 (by omega) (by omega)).and_const hr2 _)).or hFail2_ren)
  -- Step 5: `Good3` (Σ₃) on 1 var: v 0 = bnd
  have hGood3 := Sg.ex (m := k + 1) hBad2
  -- Step 6: Witness `Good3` in `L = a₁` using `p₀ = a₀`, `b' = b`
  have hCof_a1 : ∀ q < a₁, ∃ δ < a₁, q < δ ∧ R m a₀ δ ∧ ∀ i : Fin k, R 2 (b i) δ := by
    intro q hq
    let vq : ℕ → O := fun idx =>
      if idx = 0 then q
      else if idx = 1 then a₀
      else if h : idx - 2 < k then b ⟨idx - 2, h⟩
      else 0
    have hvq : ∀ idx < 1 + (k + 1), vq idx < a₁ := by
      intro idx hidx
      unfold vq
      split_ifs with h0 h1 h2
      · exact hq
      · exact ha01
      · exact hb_hi _
      · exact ha1_pos
    have hG_a2 : ∃ δ < a₂, vq 0 < δ ∧ R m (vq 1) δ ∧ ∀ i : Fin k, R 2 (vq (2 + i.val)) δ := by
      refine ⟨a₁, ha12, ?_, ?_, ?_⟩
      · simp [vq, hq]
      · simp [vq, hRm]
      · intro i
        have h1 : 2 + i.val ≠ 0 := by omega
        have h2 : 2 + i.val ≠ 1 := by omega
        have h3 : 2 + i.val - 2 < k := by omega
        have h4 : (⟨2 + i.val - 2, h3⟩ : Fin k) = i := by ext; simp
        simp only [vq, h1, h2, h3, if_false, dif_pos, h4]
        exact hb_R2 i
    have hG_a1 := (hGood1.transfer hR (by decide) hA1 le_rfl ha1_pos hR1 vq hvq).2 hG_a2
    rcases hG_a1 with ⟨δ, hδ, hqδ, hRmδ, hR2δ⟩
    refine ⟨δ, hδ, by simpa [vq] using hqδ, by simpa [vq] using hRmδ, fun i => ?_⟩
    have h1 : 2 + i.val ≠ 0 := by omega
    have h2 : 2 + i.val ≠ 1 := by omega
    have h3 : 2 + i.val - 2 < k := by omega
    have h4 : (⟨2 + i.val - 2, h3⟩ : Fin k) = i := by ext; simp
    have := hR2δ i
    simp only [vq, h1, h2, h3, if_false, dif_pos, h4] at this
    exact this
  let w₁ : Fin (k + 1) → O := fun j =>
    if h : j.val = 0 then a₀ else b ⟨j.val - 1, by omega⟩
  have hw₁_lt : ∀ j, w₁ j < a₁ := fun j => by
    unfold w₁; split_ifs with h
    · exact ha01
    · exact hb_hi _
  have hGood3_a1 : ∃ a : Fin (k + 1) → O, (∀ j, a j < a₁) ∧
      ¬ ((((push (k + 1) a (fun _ => bnd) 0 ≤ push (k + 1) a (fun _ => bnd) (k + 1) ∨
        ∃ i : Fin k, push (k + 1) a (fun _ => bnd) (1 + i.val) ≤ push (k + 1) a (fun _ => bnd) 0) ∨
        ∃ i : Fin k, ∃ j : Fin k, b i < b j ∧
          push (k + 1) a (fun _ => bnd) (1 + j.val) ≤ push (k + 1) a (fun _ => bnd) (1 + i.val)) ∨
        ∃ q < a₁, ¬ ∃ δ < a₁, q < δ ∧ R m (push (k + 1) a (fun _ => bnd) 0) δ ∧
          ∀ i : Fin k, R 2 (push (k + 1) a (fun _ => bnd) (1 + i.val)) δ)) := by
    refine ⟨w₁, hw₁_lt, ?_⟩
    have hp0 : push (k + 1) w₁ (fun _ => bnd) 0 = a₀ := by
      unfold push; split_ifs with h1
      · simp [w₁]
      · omega
    have hpk : push (k + 1) w₁ (fun _ => bnd) (k + 1) = bnd := by
      unfold push; split_ifs with h1
      · omega
      · rfl
    have hpi : ∀ i : Fin k, push (k + 1) w₁ (fun _ => bnd) (1 + i.val) = b i := fun i => by
      unfold push; split_ifs with h1
      · simp [w₁]
      · omega
    rintro (((h1 | ⟨i, hi⟩) | ⟨i, j, hij, hji⟩) | ⟨q, hq, hnot⟩)
    · rw [hp0, hpk] at h1; exact not_le.mpr hbnd h1
    · rw [hpi, hp0] at hi; exact not_le.mpr (hb_lo i) hi
    · rw [hpi, hpi] at hji; exact not_le.mpr hij hji
    · rw [hp0] at hnot
      obtain ⟨δ, hδ, hqδ, hRmδ, hR2δ⟩ := hCof_a1 q hq
      exact hnot ⟨δ, hδ, hqδ, hRmδ, fun i => by rw [hpi]; exact hR2δ i⟩
  -- Step 7: Transfer `Good3` down from `a₁` to `a₀` along `R m a₀ a₁` (`3 ≤ m`)
  have hGood3_a0 := (hGood3.transfer hR (by omega) hAm hm ha0_pos hRm (fun _ => bnd)
    (fun _ _ => hbnd)).2 hGood3_a1
  rcases hGood3_a0 with ⟨w, hw_lt, hnot⟩
  let p₀ : O := w ⟨0, by omega⟩
  let b' : Fin k → O := fun i => w ⟨1 + i.val, by omega⟩
  have hp0_eq : push (k + 1) w (fun _ => bnd) 0 = p₀ := by
    unfold push; split_ifs with h1
    · rfl
    · omega
  have hpk_eq : push (k + 1) w (fun _ => bnd) (k + 1) = bnd := by
    unfold push; split_ifs with h1
    · omega
    · rfl
  have hpi_eq : ∀ i : Fin k, push (k + 1) w (fun _ => bnd) (1 + i.val) = b' i := fun i => by
    unfold push; split_ifs with h1
    · rfl
    · omega
  have hbnd_p0 : bnd < p₀ := by
    by_contra hle; exact hnot (.inl (.inl (.inl (by rw [hp0_eq, hpk_eq]; exact le_of_not_gt hle))))
  have hp0_lt : p₀ < a₀ := hw_lt ⟨0, by omega⟩
  have hb'_lo : ∀ i, p₀ < b' i := fun i => by
    by_contra hle
    exact hnot (.inl (.inl (.inr ⟨i, by rw [hpi_eq, hp0_eq]; exact le_of_not_gt hle⟩)))
  have hb'_hi : ∀ i, b' i < a₀ := fun i => hw_lt ⟨1 + i.val, by omega⟩
  have hb'_ord : ∀ i j, b i < b j → b' i < b' j := fun i j hij => by
    by_contra hle
    exact hnot (.inl (.inr ⟨i, j, hij, by rw [hpi_eq, hpi_eq]; exact le_of_not_gt hle⟩))
  have hCof_a0 : ∀ q < a₀, ∃ δ < a₀, q < δ ∧ R m p₀ δ ∧ ∀ i : Fin k, R 2 (b' i) δ := by
    intro q hq
    by_contra hno
    exact hnot (.inr ⟨q, hq, fun ⟨δ, hδ, hqδ, hRmδ, hR2δ⟩ =>
      hno ⟨δ, hδ, hqδ, by rwa [hp0_eq] at hRmδ, fun i => by
        have := hR2δ i; rwa [hpi_eq] at this⟩⟩)
  -- Step 8: Limit closure of `R 2` at `a₀`
  have hR2_p0 : R 2 p₀ a₀ :=
    rowTwo_closed_right_of_cofinal hR hA2 hp0_lt fun q hq => by
      obtain ⟨δ, hδ, hqδ, hRmδ, _⟩ := hCof_a0 q hq
      exact ⟨δ, hqδ, hδ, row_le_of_row hR (by decide) (by omega) hA2 hAm hRmδ⟩
  have hR2_b' : ∀ i, R 2 (b' i) a₀ := fun i =>
    rowTwo_closed_right_of_cofinal hR hA2 (hb'_hi i) fun q hq => by
      obtain ⟨δ, hδ, hqδ, _, hR2δ⟩ := hCof_a0 q hq
      exact ⟨δ, hqδ, hδ, hR2δ i⟩
  -- Step 9: Upward `Π₂` transfer to any `d ≥ a₀` with `R 2 a₀ d`
  refine ⟨p₀, b', hbnd_p0, hp0_lt, fun i => ⟨hb'_lo i, hb'_hi i⟩, hb'_ord, hR2_p0, hR2_b', ?_⟩
  intro d _ hR2d q hq
  let vp : ℕ → O := fun idx =>
    if idx = 0 then p₀
    else if h : idx - 1 < k then b' ⟨idx - 1, h⟩
    else 0
  have hvp_lt : ∀ idx < k + 1, vp idx < a₀ := fun idx hidx => by
    unfold vp; split_ifs with h0 h1
    · exact hp0_lt
    · exact hb'_hi _
    · exact ha0_pos
  have hNotFail_a0 : ¬ (∃ q < a₀, ¬ ∃ δ < a₀, q < δ ∧ R m (vp 0) δ ∧
      ∀ i : Fin k, R 2 (vp (1 + i.val)) δ) := by
    rintro ⟨q₀, hq₀, hno⟩
    obtain ⟨δ, hδ, hqδ, hRmδ, hR2δ⟩ := hCof_a0 q₀ hq₀
    refine hno ⟨δ, hδ, hqδ, by simpa [vp] using hRmδ, fun i => ?_⟩
    have h1 : 1 + i.val ≠ 0 := by omega
    have h2 : 1 + i.val - 1 < k := by omega
    have h3 : (⟨1 + i.val - 1, h2⟩ : Fin k) = i := by ext; simp
    simpa [vp, h1, h2, h3] using hR2δ i
  have hNotFail_d := mt (hFail2.transfer hR (by decide) hA2 le_rfl ha0_pos hR2d vp hvp_lt).2 hNotFail_a0
  push Not at hNotFail_d
  obtain ⟨δ, hδ, hqδ, hRmδ, hR2δ⟩ := hNotFail_d q hq
  refine ⟨δ, hδ, hqδ, by simpa [vp] using hRmδ, fun i => ?_⟩
  have h1 : 1 + i.val ≠ 0 := by omega
  have h2 : 1 + i.val - 1 < k := by omega
  have h3 : (⟨1 + i.val - 1, h2⟩ : Fin k) = i := by ext; simp
  have := hR2δ i
  simpa [vp, h1, h2, h3] using this

/-! ### Part 2: The Order-3 Calculus `(D, W, R, T, T⁺, LSR₁)` -/

/-- Data for one application of the 1-point Limit-Source Reflection rule `LSR₁` on `S : Pat 3`:
`a < c < d` with `a ≤₃ c`, `c ≤₁ d`, and target `u ≥ a` with `a ≤₂ u`.
Inserts `p₀` directly below `a` and `δ` directly below `u` with `p₀ ≤₂ a` and `p₀ ≤₃ δ`. -/
structure LSRData (S : Pat 3) where
  a : Fin S.size
  c : Fin S.size
  d : Fin S.size
  u : Fin S.size
  hac : a < c
  hcd : c < d
  hau : a ≤ u
  h3 : S.rel a c = 3
  h1 : 1 ≤ S.rel c d
  h2 : 2 ≤ S.rel a u

namespace LSRData

variable {S : Pat 3} (lsd : LSRData S)

/-- Embedding of old points of `S` into `S.size + 2`. -/
def emb (x : Fin S.size) : Fin (S.size + 2) :=
  if x < lsd.a then ⟨x.val, by omega⟩
  else if x < lsd.u then ⟨x.val + 1, by omega⟩
  else ⟨x.val + 2, by omega⟩

/-- The reflected source `p₀`, inserted directly below `a`. -/
def p0 : Fin (S.size + 2) := ⟨lsd.a.val, by omega⟩

/-- The reflected witness `δ`, inserted directly below `u`. -/
def dl : Fin (S.size + 2) := ⟨lsd.u.val + 1, by omega⟩

/-- Classification of points in `Fin (S.size + 2)`: old (`emb x`), `p0`, or `dl`. -/
inductive Kind (n : ℕ)
  | old (x : Fin n)
  | isP0
  | isDl

def classify (p : Fin (S.size + 2)) : Kind S.size :=
  if h1 : p.val < lsd.a.val then .old ⟨p.val, by omega⟩
  else if h2 : p.val = lsd.a.val then .isP0
  else if h3 : p.val < lsd.u.val + 1 then .old ⟨p.val - 1, by omega⟩
  else if h4 : p.val = lsd.u.val + 1 then .isDl
  else .old ⟨p.val - 2, by omega⟩

lemma emb_strictMono : StrictMono lsd.emb := by
  intro x y hxy
  have hau : lsd.a.val ≤ lsd.u.val := lsd.hau
  have hxy' : x.val < y.val := hxy
  simp only [emb, Fin.lt_def]
  split_ifs <;> dsimp <;> omega

lemma emb_mono : Monotone lsd.emb := lsd.emb_strictMono.monotone

lemma emb_lt_emb_iff {x y : Fin S.size} : lsd.emb x < lsd.emb y ↔ x < y :=
  lsd.emb_strictMono.lt_iff_lt

lemma emb_le_emb_iff {x y : Fin S.size} : lsd.emb x ≤ lsd.emb y ↔ x ≤ y :=
  lsd.emb_strictMono.le_iff_le

lemma p0_lt_dl : lsd.p0 < lsd.dl := by
  have hau : lsd.a.val ≤ lsd.u.val := lsd.hau
  simp only [p0, dl, Fin.lt_def]; omega

lemma emb_lt_p0_iff {x : Fin S.size} : lsd.emb x < lsd.p0 ↔ x < lsd.a := by
  have hau : lsd.a.val ≤ lsd.u.val := lsd.hau
  simp only [emb, p0, Fin.lt_def]
  split_ifs <;> dsimp <;> omega

lemma p0_lt_emb_iff {x : Fin S.size} : lsd.p0 < lsd.emb x ↔ lsd.a ≤ x := by
  have hau : lsd.a.val ≤ lsd.u.val := lsd.hau
  simp only [emb, p0, Fin.lt_def, Fin.le_def]
  split_ifs <;> dsimp <;> omega

lemma emb_lt_dl_iff {x : Fin S.size} : lsd.emb x < lsd.dl ↔ x < lsd.u := by
  have hau : lsd.a.val ≤ lsd.u.val := lsd.hau
  simp only [emb, dl, Fin.lt_def]
  split_ifs <;> dsimp <;> omega

lemma dl_lt_emb_iff {x : Fin S.size} : lsd.dl < lsd.emb x ↔ lsd.u ≤ x := by
  have hau : lsd.a.val ≤ lsd.u.val := lsd.hau
  simp only [emb, dl, Fin.lt_def, Fin.le_def]
  split_ifs <;> dsimp <;> omega

lemma emb_ne_p0 (x : Fin S.size) : lsd.emb x ≠ lsd.p0 := by
  intro h
  rcases lt_or_ge x lsd.a with hlt | hge
  · exact ne_of_lt (lsd.emb_lt_p0_iff.mpr hlt) h
  · exact ne_of_gt (lsd.p0_lt_emb_iff.mpr hge) h

lemma emb_ne_dl (x : Fin S.size) : lsd.emb x ≠ lsd.dl := by
  intro h
  rcases lt_or_ge x lsd.u with hlt | hge
  · exact ne_of_lt (lsd.emb_lt_dl_iff.mpr hlt) h
  · exact ne_of_gt (lsd.dl_lt_emb_iff.mpr hge) h

lemma classify_emb (x : Fin S.size) : lsd.classify (lsd.emb x) = .old x := by
  have hau : lsd.a.val ≤ lsd.u.val := lsd.hau
  unfold classify emb
  by_cases h1 : x < lsd.a
  · have h1' : x.val < lsd.a.val := h1
    simp [h1, h1']
  · by_cases h2 : x < lsd.u
    · have h1' : ¬ (x.val + 1 < lsd.a.val) := by
        have : lsd.a.val ≤ x.val := not_lt.mp h1; omega
      have h2' : x.val + 1 ≠ lsd.a.val := by
        have : lsd.a.val ≤ x.val := not_lt.mp h1; omega
      have h3' : x.val + 1 < lsd.u.val + 1 := by
        have : x.val < lsd.u.val := h2; omega
      simp [h1, h2, h1', h2', h3']
    · have h1' : ¬ (x.val + 2 < lsd.a.val) := by
        have : lsd.a.val ≤ x.val := not_lt.mp h1; omega
      have h2' : x.val + 2 ≠ lsd.a.val := by
        have : lsd.a.val ≤ x.val := not_lt.mp h1; omega
      have h3' : ¬ (x.val + 2 < lsd.u.val + 1) := by
        have : lsd.u.val ≤ x.val := not_lt.mp h2; omega
      have h4' : x.val + 2 ≠ lsd.u.val + 1 := by
        have : lsd.u.val ≤ x.val := not_lt.mp h2; omega
      simp [h1, h2, h1', h2', h3', h4']

lemma classify_p0 : lsd.classify lsd.p0 = .isP0 := by
  unfold classify p0; simp

lemma classify_dl : lsd.classify lsd.dl = .isDl := by
  have hau : lsd.a.val ≤ lsd.u.val := lsd.hau
  unfold classify dl
  have h1 : ¬ (lsd.u.val + 1 < lsd.a.val) := by omega
  have h2 : lsd.u.val + 1 ≠ lsd.a.val := by omega
  simp [h1, h2]

lemma classify_spec (p : Fin (S.size + 2)) :
    (∃ x, p = lsd.emb x) ∨ p = lsd.p0 ∨ p = lsd.dl := by
  have hau : lsd.a.val ≤ lsd.u.val := lsd.hau
  by_cases h1 : p.val < lsd.a.val
  · left; refine ⟨⟨p.val, by omega⟩, ?_⟩; ext; simp [emb, Fin.lt_def, h1]
  · by_cases h2 : p.val = lsd.a.val
    · right; left; ext; simp [p0, h2]
    · by_cases h3 : p.val < lsd.u.val + 1
      · left; refine ⟨⟨p.val - 1, by omega⟩, ?_⟩
        ext; simp only [emb, Fin.lt_def]; split_ifs <;> dsimp <;> omega
      · by_cases h4 : p.val = lsd.u.val + 1
        · right; right; ext; simp [dl, h4]
        · left; refine ⟨⟨p.val - 2, by omega⟩, ?_⟩
          ext; simp only [emb, Fin.lt_def]; split_ifs <;> dsimp <;> omega

/-- Exact closed relation matrix after one `LSR₁` step. -/
def lsrRel (p r : Fin (S.size + 2)) : ℕ :=
  if p = r then 3
  else if p < r then
    match lsd.classify p, lsd.classify r with
    | .old x, .old y => S.rel x y
    | .old x, .isP0 => S.rel x lsd.a
    | .old x, .isDl => if x < lsd.a then S.rel x lsd.a else min (S.rel x lsd.u) 1
    | .isP0, .old y => min 2 (S.rel lsd.a y)
    | .isP0, .isDl => 3
    | .isDl, .old _ => 0
    | _, _ => 0
  else 0

lemma lsrRel_refl (p : Fin (S.size + 2)) : lsd.lsrRel p p = 3 := by
  simp [lsrRel]

lemma lsrRel_le_3 (p r : Fin (S.size + 2)) : lsd.lsrRel p r ≤ 3 := by
  unfold lsrRel
  split_ifs
  · omega
  · cases lsd.classify p <;> cases lsd.classify r <;> dsimp
    all_goals first | exact S.le_N _ _ | omega | (split_ifs <;> first | exact S.le_N _ _ | omega)
  · omega

lemma lsrRel_emb_emb {x y : Fin S.size} (h : x ≤ y) :
    lsd.lsrRel (lsd.emb x) (lsd.emb y) = S.rel x y := by
  rcases h.eq_or_lt with rfl | hlt
  · rw [lsd.lsrRel_refl, S.refl]
  · have hlt' := lsd.emb_strictMono hlt
    simp [lsrRel, ne_of_lt hlt', hlt', lsd.classify_emb]

lemma lsrRel_emb_p0 {x : Fin S.size} (h : x < lsd.a) :
    lsd.lsrRel (lsd.emb x) lsd.p0 = S.rel x lsd.a := by
  have hlt := lsd.emb_lt_p0_iff.mpr h
  simp [lsrRel, ne_of_lt hlt, hlt, lsd.classify_emb, lsd.classify_p0]

lemma lsrRel_emb_dl_lt {x : Fin S.size} (h : x < lsd.a) :
    lsd.lsrRel (lsd.emb x) lsd.dl = S.rel x lsd.a := by
  have hlt := lsd.emb_lt_dl_iff.mpr (lt_of_lt_of_le h lsd.hau)
  simp [lsrRel, ne_of_lt hlt, hlt, lsd.classify_emb, lsd.classify_dl, h]

lemma lsrRel_emb_dl_ge {x : Fin S.size} (hax : lsd.a ≤ x) (hxu : x < lsd.u) :
    lsd.lsrRel (lsd.emb x) lsd.dl = min (S.rel x lsd.u) 1 := by
  have hlt := lsd.emb_lt_dl_iff.mpr hxu
  have hnot : ¬ (x < lsd.a) := not_lt.mpr hax
  simp [lsrRel, ne_of_lt hlt, hlt, lsd.classify_emb, lsd.classify_dl, hnot]

lemma lsrRel_p0_emb {y : Fin S.size} (h : lsd.a ≤ y) :
    lsd.lsrRel lsd.p0 (lsd.emb y) = min 2 (S.rel lsd.a y) := by
  have hlt := lsd.p0_lt_emb_iff.mpr h
  simp [lsrRel, ne_of_lt hlt, hlt, lsd.classify_p0, lsd.classify_emb]

lemma lsrRel_p0_dl : lsd.lsrRel lsd.p0 lsd.dl = 3 := by
  have hlt := lsd.p0_lt_dl
  simp [lsrRel, ne_of_lt hlt, hlt, lsd.classify_p0, lsd.classify_dl]

lemma lsrRel_dl_emb {y : Fin S.size} (h : lsd.u ≤ y) :
    lsd.lsrRel lsd.dl (lsd.emb y) = 0 := by
  have hlt := lsd.dl_lt_emb_iff.mpr h
  simp [lsrRel, ne_of_lt hlt, hlt, lsd.classify_dl, lsd.classify_emb]

lemma lsrRel_trans {p r s : Fin (S.size + 2)} (hpr : p ≤ r) (hrs : r ≤ s) :
    min (lsd.lsrRel p r) (lsd.lsrRel r s) ≤ lsd.lsrRel p s := by
  rcases hpr.eq_or_lt with rfl | hpr
  · exact min_le_right _ _
  rcases hrs.eq_or_lt with rfl | hrs
  · exact min_le_left _ _
  have hps : p < s := lt_trans hpr hrs
  rcases lsd.classify_spec p with ⟨x, rfl⟩ | rfl | rfl <;>
  rcases lsd.classify_spec r with ⟨y, rfl⟩ | rfl | rfl <;>
  rcases lsd.classify_spec s with ⟨z, rfl⟩ | rfl | rfl
  · -- emb, emb, emb
    rw [lsd.lsrRel_emb_emb (lsd.emb_lt_emb_iff.mp hpr).le,
        lsd.lsrRel_emb_emb (lsd.emb_lt_emb_iff.mp hrs).le,
        lsd.lsrRel_emb_emb (lsd.emb_lt_emb_iff.mp hps).le]
    exact S.trans (lsd.emb_lt_emb_iff.mp hpr).le (lsd.emb_lt_emb_iff.mp hrs).le
  · -- emb, emb, p0
    have hxy := lsd.emb_lt_emb_iff.mp hpr
    have hya := lsd.emb_lt_p0_iff.mp hrs
    rw [lsd.lsrRel_emb_emb hxy.le, lsd.lsrRel_emb_p0 hya, lsd.lsrRel_emb_p0 (hxy.trans hya)]
    exact S.trans hxy.le hya.le
  · -- emb, emb, dl
    have hxy := lsd.emb_lt_emb_iff.mp hpr
    have hyu := lsd.emb_lt_dl_iff.mp hrs
    rw [lsd.lsrRel_emb_emb hxy.le]
    by_cases hya : y < lsd.a
    · have hxa := hxy.trans hya
      rw [lsd.lsrRel_emb_dl_lt hya, lsd.lsrRel_emb_dl_lt hxa]
      exact S.trans hxy.le hya.le
    · have hay := le_of_not_gt hya
      rw [lsd.lsrRel_emb_dl_ge hay hyu]
      by_cases hxa : x < lsd.a
      · rw [lsd.lsrRel_emb_dl_lt hxa]
        have h1 := S.trans hxy.le hyu.le
        have h2 := S.respect hxa.le lsd.hau
        have h3 := lsd.h2
        omega
      · rw [lsd.lsrRel_emb_dl_ge (le_of_not_gt hxa) (hxy.trans hyu)]
        have h1 := S.trans hxy.le hyu.le
        omega
  · -- emb, p0, emb
    have hxa := lsd.emb_lt_p0_iff.mp hpr
    have haz := lsd.p0_lt_emb_iff.mp hrs
    rw [lsd.lsrRel_emb_p0 hxa, lsd.lsrRel_p0_emb haz, lsd.lsrRel_emb_emb (hxa.le.trans haz)]
    have h1 := S.trans hxa.le haz
    omega
  · exact absurd hrs (lt_irrefl _)
  · -- emb, p0, dl
    have hxa := lsd.emb_lt_p0_iff.mp hpr
    rw [lsd.lsrRel_emb_p0 hxa, lsd.lsrRel_p0_dl, lsd.lsrRel_emb_dl_lt hxa]
    exact min_le_left _ _
  · -- emb, dl, emb
    rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hrs)]; simp
  · exact absurd (hrs.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd hrs (lt_irrefl _)
  · -- p0, emb, emb
    have hay := lsd.p0_lt_emb_iff.mp hpr
    have hyz := lsd.emb_lt_emb_iff.mp hrs
    rw [lsd.lsrRel_p0_emb hay, lsd.lsrRel_emb_emb hyz.le, lsd.lsrRel_p0_emb (hay.trans hyz.le)]
    have h1 := S.trans hay hyz.le
    omega
  · exact absurd hps (lt_irrefl _)
  · -- p0, emb, dl
    rw [lsd.lsrRel_p0_dl]; exact (min_le_left _ _).trans (lsd.lsrRel_le_3 _ _)
  · exact absurd hpr (lt_irrefl _)
  · exact absurd hpr (lt_irrefl _)
  · exact absurd hpr (lt_irrefl _)
  · -- p0, dl, emb
    rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hrs)]; simp
  · exact absurd (hrs.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd hrs (lt_irrefl _)
  · -- dl, emb, emb
    rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hpr)]; simp
  · exact absurd (hpr.trans hrs |>.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd (hpr.trans hrs) (lt_irrefl _)
  · exact absurd (hpr.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd (hpr.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd (hpr.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd hpr (lt_irrefl _)
  · exact absurd hpr (lt_irrefl _)
  · exact absurd hpr (lt_irrefl _)

lemma lsrRel_respect {p r s : Fin (S.size + 2)} (hpr : p ≤ r) (hrs : r ≤ s) :
    min (lsd.lsrRel p s) (lsd.lsrRel r s + 1) ≤ lsd.lsrRel p r := by
  rcases hpr.eq_or_lt with rfl | hpr
  · rw [lsd.lsrRel_refl]; exact (min_le_left _ _).trans (lsd.lsrRel_le_3 _ _)
  rcases hrs.eq_or_lt with rfl | hrs
  · exact min_le_left _ _
  have hps : p < s := lt_trans hpr hrs
  rcases lsd.classify_spec p with ⟨x, rfl⟩ | rfl | rfl <;>
  rcases lsd.classify_spec r with ⟨y, rfl⟩ | rfl | rfl <;>
  rcases lsd.classify_spec s with ⟨z, rfl⟩ | rfl | rfl
  · -- emb, emb, emb
    rw [lsd.lsrRel_emb_emb (lsd.emb_lt_emb_iff.mp hpr).le,
        lsd.lsrRel_emb_emb (lsd.emb_lt_emb_iff.mp hrs).le,
        lsd.lsrRel_emb_emb (lsd.emb_lt_emb_iff.mp hps).le]
    exact S.respect (lsd.emb_lt_emb_iff.mp hpr).le (lsd.emb_lt_emb_iff.mp hrs).le
  · -- emb, emb, p0
    have hxy := lsd.emb_lt_emb_iff.mp hpr
    have hya := lsd.emb_lt_p0_iff.mp hrs
    rw [lsd.lsrRel_emb_emb hxy.le, lsd.lsrRel_emb_p0 hya, lsd.lsrRel_emb_p0 (hxy.trans hya)]
    exact S.respect hxy.le hya.le
  · -- emb, emb, dl
    have hxy := lsd.emb_lt_emb_iff.mp hpr
    have hyu := lsd.emb_lt_dl_iff.mp hrs
    rw [lsd.lsrRel_emb_emb hxy.le]
    by_cases hya : y < lsd.a
    · have hxa := hxy.trans hya
      rw [lsd.lsrRel_emb_dl_lt hya, lsd.lsrRel_emb_dl_lt hxa]
      exact S.respect hxy.le hya.le
    · have hay := le_of_not_gt hya
      rw [lsd.lsrRel_emb_dl_ge hay hyu]
      by_cases hxa : x < lsd.a
      · rw [lsd.lsrRel_emb_dl_lt hxa]
        have h1 := S.respect hay hyu.le
        have h2 := lsd.h2
        have h3 := S.trans hxa.le hay
        omega
      · rw [lsd.lsrRel_emb_dl_ge (le_of_not_gt hxa) (hxy.trans hyu)]
        have h1 := S.respect hxy.le hyu.le
        omega
  · -- emb, p0, emb
    have hxa := lsd.emb_lt_p0_iff.mp hpr
    have haz := lsd.p0_lt_emb_iff.mp hrs
    rw [lsd.lsrRel_emb_p0 hxa, lsd.lsrRel_p0_emb haz, lsd.lsrRel_emb_emb (hxa.le.trans haz)]
    have h1 := S.respect hxa.le haz
    omega
  · exact absurd hrs (lt_irrefl _)
  · -- emb, p0, dl
    have hxa := lsd.emb_lt_p0_iff.mp hpr
    rw [lsd.lsrRel_emb_p0 hxa, lsd.lsrRel_emb_dl_lt hxa]
    exact min_le_left _ _
  · -- emb, dl, emb
    have hxu := lsd.emb_lt_dl_iff.mp hpr
    have huz := lsd.dl_lt_emb_iff.mp hrs
    rw [lsd.lsrRel_dl_emb huz, lsd.lsrRel_emb_emb (hxu.le.trans huz)]
    by_cases hxa : x < lsd.a
    · rw [lsd.lsrRel_emb_dl_lt hxa]
      have h1 := S.respect hxu.le huz
      have h2 := S.respect hxa.le lsd.hau
      have h3 := lsd.h2
      omega
    · rw [lsd.lsrRel_emb_dl_ge (le_of_not_gt hxa) hxu]
      have h1 := S.respect hxu.le huz
      omega
  · exact absurd (hrs.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd hrs (lt_irrefl _)
  · -- p0, emb, emb
    have hay := lsd.p0_lt_emb_iff.mp hpr
    have hyz := lsd.emb_lt_emb_iff.mp hrs
    rw [lsd.lsrRel_p0_emb hay, lsd.lsrRel_emb_emb hyz.le, lsd.lsrRel_p0_emb (hay.trans hyz.le)]
    have h1 := S.respect hay hyz.le
    omega
  · exact absurd hps (lt_irrefl _)
  · -- p0, emb, dl
    have hay := lsd.p0_lt_emb_iff.mp hpr
    have hyu := lsd.emb_lt_dl_iff.mp hrs
    rw [lsd.lsrRel_p0_emb hay, lsd.lsrRel_emb_dl_ge hay hyu, lsd.lsrRel_p0_dl]
    have h1 := S.respect hay hyu.le
    have h2 := lsd.h2
    omega
  · exact absurd hpr (lt_irrefl _)
  · exact absurd hpr (lt_irrefl _)
  · exact absurd hpr (lt_irrefl _)
  · -- p0, dl, emb
    rw [lsd.lsrRel_p0_dl]; exact (min_le_left _ _).trans (lsd.lsrRel_le_3 _ _)
  · exact absurd (hrs.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd hrs (lt_irrefl _)
  · -- dl, emb, emb
    have huy := lsd.dl_lt_emb_iff.mp hpr
    have hyz := lsd.emb_lt_emb_iff.mp hrs
    rw [lsd.lsrRel_dl_emb huy, lsd.lsrRel_dl_emb (huy.trans hyz.le)]; simp
  · exact absurd (hpr.trans hrs |>.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd (hpr.trans hrs) (lt_irrefl _)
  · exact absurd (hpr.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd (hpr.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd (hpr.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd hpr (lt_irrefl _)
  · exact absurd hpr (lt_irrefl _)
  · exact absurd hpr (lt_irrefl _)

/-- The pattern resulting from applying `LSR₁` to `S`. -/
def apply : Pat 3 where
  size := S.size + 2
  pos := by have := S.pos; omega
  rel := lsd.lsrRel
  le_N := lsd.lsrRel_le_3
  refl := lsd.lsrRel_refl
  trans := lsd.lsrRel_trans
  respect := lsd.lsrRel_respect

lemma apply_top : lsd.apply.top = lsd.emb S.top := by
  have hu_le : lsd.u.val ≤ S.size - 1 := by have := lsd.u.isLt; omega
  have ha_le : lsd.a.val ≤ S.size - 1 := by have := lsd.a.isLt; omega
  ext
  simp only [Pat.top, apply, emb, Fin.lt_def]
  have h1 : ¬ (S.size - 1 < lsd.a.val) := by omega
  have h2 : ¬ (S.size - 1 < lsd.u.val) := by omega
  simp [h1, h2]
  have := S.pos; omega

/-- Raw relations written down by `LSR₁`: old relations, `p₀ ≤₂ emb a`, and `p₀ ≤₃ δ`. -/
inductive RawLSR1 : Fin (S.size + 2) → Fin (S.size + 2) → ℕ → Prop
  | old (x y : Fin S.size) (m : ℕ) (h : m ≤ S.rel x y) : RawLSR1 (lsd.emb x) (lsd.emb y) m
  | p0_a : RawLSR1 lsd.p0 (lsd.emb lsd.a) 2
  | p0_dl : RawLSR1 lsd.p0 lsd.dl 3

lemma rawLSR1_le {p r m} (hpr : p < r) (h : RawLSR1 lsd p r m) : m ≤ lsd.lsrRel p r := by
  cases h with
  | old x y m h =>
    have hxy := lsd.emb_lt_emb_iff.mp hpr
    rwa [lsd.lsrRel_emb_emb hxy.le]
  | p0_a =>
    rw [lsd.lsrRel_p0_emb le_rfl, S.refl]; simp
  | p0_dl =>
    rw [lsd.lsrRel_p0_dl]

/-- The exact pattern closure of the raw `LSR₁` relations is `lsd.apply`. -/
theorem isClosure_LSR1 : IsClosure lsd.apply (RawLSR1 lsd) := by
  refine ⟨fun p r m hpr h => rawLSR1_le lsd hpr h, fun rel' hN hr ht hresp hraw p r hpr => ?_⟩
  have hle : lsd.lsrRel p r ≤ 3 := lsd.lsrRel_le_3 p r
  change lsd.lsrRel p r ≤ rel' p r
  rcases lsd.classify_spec p with ⟨x, rfl⟩ | rfl | rfl <;>
  rcases lsd.classify_spec r with ⟨y, rfl⟩ | rfl | rfl
  · have hxy := lsd.emb_lt_emb_iff.mp hpr
    exact hraw _ _ _ hpr hle (.old x y _ (by rw [lsd.lsrRel_emb_emb hxy.le]))
  · have hxa := lsd.emb_lt_p0_iff.mp hpr
    rw [lsd.lsrRel_emb_p0 hxa]
    have h1 : S.rel x lsd.a ≤ rel' (lsd.emb x) (lsd.emb lsd.a) :=
      hraw _ _ _ (lsd.emb_strictMono hxa) (S.le_N _ _) (.old x lsd.a _ le_rfl)
    have h2 : 2 ≤ rel' lsd.p0 (lsd.emb lsd.a) :=
      hraw _ _ _ (lsd.p0_lt_emb_iff.mpr le_rfl) (by decide) .p0_a
    have h3 := hresp (lsd.emb x) lsd.p0 (lsd.emb lsd.a) hpr.le (lsd.p0_lt_emb_iff.mpr le_rfl).le
    have h4 := S.le_N x lsd.a
    omega
  · have hxu := lsd.emb_lt_dl_iff.mp hpr
    by_cases hxa : x < lsd.a
    · rw [lsd.lsrRel_emb_dl_lt hxa]
      have h1 : S.rel x lsd.a ≤ rel' (lsd.emb x) (lsd.emb lsd.a) :=
        hraw _ _ _ (lsd.emb_strictMono hxa) (S.le_N _ _) (.old x lsd.a _ le_rfl)
      have h2 : 2 ≤ rel' lsd.p0 (lsd.emb lsd.a) :=
        hraw _ _ _ (lsd.p0_lt_emb_iff.mpr le_rfl) (by decide) .p0_a
      have h3 := hresp (lsd.emb x) lsd.p0 (lsd.emb lsd.a)
        (lsd.emb_lt_p0_iff.mpr hxa).le (lsd.p0_lt_emb_iff.mpr le_rfl).le
      have h4 : 3 ≤ rel' lsd.p0 lsd.dl :=
        hraw _ _ _ lsd.p0_lt_dl le_rfl .p0_dl
      have h5 := ht (lsd.emb x) lsd.p0 lsd.dl (lsd.emb_lt_p0_iff.mpr hxa).le lsd.p0_lt_dl.le
      have h6 := S.le_N x lsd.a
      omega
    · have hax := le_of_not_gt hxa
      rw [lsd.lsrRel_emb_dl_ge hax hxu]
      have h1 : S.rel x lsd.u ≤ rel' (lsd.emb x) (lsd.emb lsd.u) :=
        hraw _ _ _ (lsd.emb_strictMono hxu) (S.le_N _ _) (.old x lsd.u _ le_rfl)
      have h2 := hresp (lsd.emb x) lsd.dl (lsd.emb lsd.u) hpr.le (lsd.dl_lt_emb_iff.mpr le_rfl).le
      omega
  · have hay := lsd.p0_lt_emb_iff.mp hpr
    rw [lsd.lsrRel_p0_emb hay]
    have h1 : 2 ≤ rel' lsd.p0 (lsd.emb lsd.a) :=
      hraw _ _ _ (lsd.p0_lt_emb_iff.mpr le_rfl) (by decide) .p0_a
    rcases hay.eq_or_lt with rfl | hlt
    · rw [S.refl]; omega
    · have h2 : S.rel lsd.a y ≤ rel' (lsd.emb lsd.a) (lsd.emb y) :=
        hraw _ _ _ (lsd.emb_strictMono hlt) (S.le_N _ _) (.old lsd.a y _ le_rfl)
      have h3 := ht lsd.p0 (lsd.emb lsd.a) (lsd.emb y) (lsd.p0_lt_emb_iff.mpr le_rfl).le
        (lsd.emb_mono hlt.le)
      omega
  · exact absurd hpr (lt_irrefl _)
  · rw [lsd.lsrRel_p0_dl]
    exact hraw _ _ _ hpr le_rfl .p0_dl
  · rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hpr)]; exact Nat.zero_le _
  · exact absurd (hpr.trans lsd.p0_lt_dl) (lt_irrefl _)
  · exact absurd hpr (lt_irrefl _)

end LSRData

/-- One application of a rule in `(D, W, R, T, T⁺, LSR₁)` on `Pat 3`. -/
inductive RuleLSR : Pat 3 → Pat 3 → Prop
  | D {S Q : Pat 3} (e : Fin Q.size → Fin S.size) (he : StrictMono e) (hsize : Q.size + 1 = S.size)
      (h : ∀ i j, i < j → Q.rel i j = S.rel (e i) (e j)) : RuleLSR S Q
  | W {S Q : Pat 3} (hsize : Q.size = S.size)
      (h : ∀ i j, i < j → Q.rel i j ≤ S.rel (Fin.cast hsize i) (Fin.cast hsize j)) : RuleLSR S Q
  | R {S Q : Pat 3} (sd : StepData S) (hd : sd.d = sd.a) (hsize : Q.size = S.size + sd.q)
      (h : IsClosure Q fun p r => RawR sd (Fin.cast hsize p) (Fin.cast hsize r)) : RuleLSR S Q
  | T {S Q : Pat 3} (sd : StepData S) (hd : sd.a < sd.d) (hsize : Q.size = S.size + sd.q)
      (h : IsClosure Q fun p r => RawT sd (Fin.cast hsize p) (Fin.cast hsize r)) : RuleLSR S Q
  | TPlus {S Q : Pat 3} (sd : StepData S) (hd : sd.a < sd.d) (hsize : Q.size = S.size + sd.q)
      (h : IsClosure Q fun p r => RawTPlus sd (Fin.cast hsize p) (Fin.cast hsize r)) : RuleLSR S Q
  | LSR1 {S Q : Pat 3} (lsd : LSRData S) (hsize : Q.size = S.size + 2)
      (h : IsClosure Q fun p r => LSRData.RawLSR1 lsd (Fin.cast hsize p) (Fin.cast hsize r)) :
      RuleLSR S Q

/-- `P ⊢_{LSR₁} Q`: any finite sequence of rules from `(D, W, R, T, T⁺, LSR₁)` in any order. -/
def DerivesLSR (P Q : Pat 3) : Prop := Relation.ReflTransGen RuleLSR P Q

/-- Stages built solely by `R`, `T⁺`, and `LSR₁` (without `D` or `W`). -/
inductive StageLSR : Pat 3 → Pat 3 → Prop
  | refl (P : Pat 3) : StageLSR P P
  | step {P S : Pat 3} (h : StageLSR P S) (sd : StepData S) : StageLSR P sd.apply
  | lsr {P S : Pat 3} (h : StageLSR P S) (lsd : LSRData S) : StageLSR P lsd.apply

/-- An `LSR₁` step in a covered pattern lifts to the covering pattern. -/
lemma covered_apply_LSR {Q S : Pat 3} (hc : Covered Q S) (lsd : LSRData Q) :
    ∃ lsd' : LSRData S, Covered lsd.apply lsd'.apply := by
  obtain ⟨f, hf, hrel⟩ := hc
  have hm : StrictMono f := fun _ _ h => hf h
  have hrel' : ∀ {i j}, i ≤ j → Q.rel i j ≤ S.rel (f i) (f j) := by
    intro i j h
    rcases h.eq_or_lt with rfl | h
    · rw [Q.refl, S.refl]
    · exact hrel h
  let lsd' : LSRData S :=
    { a := f lsd.a, c := f lsd.c, d := f lsd.d, u := f lsd.u
      hac := hf lsd.hac, hcd := hf lsd.hcd, hau := hm.monotone lsd.hau
      h3 := le_antisymm (S.le_N _ _) (by have := hrel lsd.hac; rw [lsd.h3] at this; exact this)
      h1 := lsd.h1.trans (hrel lsd.hcd)
      h2 := lsd.h2.trans (hrel' lsd.hau) }
  let g : Fin (Q.size + 2) → Fin (S.size + 2) := fun p =>
    match lsd.classify p with
    | .old x => lsd'.emb (f x)
    | .isP0 => lsd'.p0
    | .isDl => lsd'.dl
  have ge : ∀ x, g (lsd.emb x) = lsd'.emb (f x) := fun x => by simp only [g, lsd.classify_emb]
  have gp : g lsd.p0 = lsd'.p0 := by simp only [g, lsd.classify_p0]
  have gd : g lsd.dl = lsd'.dl := by simp only [g, lsd.classify_dl]
  refine ⟨lsd', g, ?_, ?_⟩
  · intro p r hpr
    change g p < g r
    rcases lsd.classify_spec p with ⟨x, rfl⟩ | rfl | rfl <;>
    rcases lsd.classify_spec r with ⟨y, rfl⟩ | rfl | rfl
    · rw [ge, ge]; exact lsd'.emb_strictMono (hf (lsd.emb_lt_emb_iff.mp hpr))
    · rw [ge, gp]; exact lsd'.emb_lt_p0_iff.mpr (hf (lsd.emb_lt_p0_iff.mp hpr))
    · rw [ge, gd]; exact lsd'.emb_lt_dl_iff.mpr (hf (lsd.emb_lt_dl_iff.mp hpr))
    · rw [gp, ge]; exact lsd'.p0_lt_emb_iff.mpr (hm.monotone (lsd.p0_lt_emb_iff.mp hpr))
    · exact absurd hpr (lt_irrefl _)
    · rw [gp, gd]; exact lsd'.p0_lt_dl
    · rw [gd, ge]; exact lsd'.dl_lt_emb_iff.mpr (hm.monotone (lsd.dl_lt_emb_iff.mp hpr))
    · exact absurd (hpr.trans lsd.p0_lt_dl) (lt_irrefl _)
    · exact absurd hpr (lt_irrefl _)
  · intro p r hpr
    change lsd.lsrRel p r ≤ lsd'.lsrRel (g p) (g r)
    rcases lsd.classify_spec p with ⟨x, rfl⟩ | rfl | rfl <;>
    rcases lsd.classify_spec r with ⟨y, rfl⟩ | rfl | rfl
    · have hxy := lsd.emb_lt_emb_iff.mp hpr
      rw [ge, ge, lsd.lsrRel_emb_emb hxy.le, lsd'.lsrRel_emb_emb (hf hxy).le]
      exact hrel hxy
    · have hxa := lsd.emb_lt_p0_iff.mp hpr
      rw [ge, gp, lsd.lsrRel_emb_p0 hxa, lsd'.lsrRel_emb_p0 (hf hxa)]
      exact hrel hxa
    · have hxu := lsd.emb_lt_dl_iff.mp hpr
      rw [ge, gd]
      by_cases hxa : x < lsd.a
      · rw [lsd.lsrRel_emb_dl_lt hxa, lsd'.lsrRel_emb_dl_lt (hf hxa)]
        exact hrel hxa
      · have hax := le_of_not_gt hxa
        rw [lsd.lsrRel_emb_dl_ge hax hxu, lsd'.lsrRel_emb_dl_ge (hm.monotone hax) (hf hxu)]
        have := hrel hxu; change min (Q.rel x lsd.u) 1 ≤ min (S.rel (f x) (f lsd.u)) 1; omega
    · have hay := lsd.p0_lt_emb_iff.mp hpr
      rw [gp, ge, lsd.lsrRel_p0_emb hay, lsd'.lsrRel_p0_emb (hm.monotone hay)]
      have := hrel' hay; change min 2 (Q.rel lsd.a y) ≤ min 2 (S.rel (f lsd.a) (f y)); omega
    · exact absurd hpr (lt_irrefl _)
    · rw [gp, gd, lsd.lsrRel_p0_dl, lsd'.lsrRel_p0_dl]
    · rw [gd, ge, lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hpr)]; exact Nat.zero_le _
    · exact absurd (hpr.trans lsd.p0_lt_dl) (lt_irrefl _)
    · exact absurd hpr (lt_irrefl _)

lemma covered_of_closure_LSR1 {S Q : Pat 3} (lsd : LSRData S) (hsize : Q.size = S.size + 2)
    (h : IsClosure Q fun p r => LSRData.RawLSR1 lsd (Fin.cast hsize p) (Fin.cast hsize r)) :
    Covered Q lsd.apply := by
  refine ⟨Fin.cast hsize, fun h => h, fun {i j} hij => ?_⟩
  refine h.2 (fun p r => lsd.lsrRel (Fin.cast hsize p) (Fin.cast hsize r))
    (fun _ _ => lsd.lsrRel_le_3 _ _) (fun _ => lsd.lsrRel_refl _)
    (fun _ _ _ h1 h2 => lsd.lsrRel_trans h1 h2) (fun _ _ _ h1 h2 => lsd.lsrRel_respect h1 h2)
    (fun p r m hpr _ hm => lsd.rawLSR1_le hpr hm) i j hij

lemma ruleLSR_covered {S Q : Pat 3} (h : RuleLSR S Q) :
    Covered Q S ∨ (∃ sd : StepData S, Covered Q sd.apply) ∨ (∃ lsd : LSRData S, Covered Q lsd.apply) := by
  cases h with
  | D e he _ h => exact .inl ⟨e, fun h => he h, fun hij => (h _ _ hij).le⟩
  | W hs h => exact .inl ⟨Fin.cast hs, fun h => h, fun hij => h _ _ hij⟩
  | R sd hd hs h => exact .inr (.inl ⟨sd, covered_of_closure sd hs (fun _ _ _ h => rawR_le sd hd h) h⟩)
  | T sd hd hs h => exact .inr (.inl ⟨sd, covered_of_closure sd hs (fun _ _ _ h => rawT_le sd hd h) h⟩)
  | TPlus sd hd hs h => exact .inr (.inl ⟨sd, covered_of_closure sd hs (fun _ _ _ h => rawTPlus_le sd hd h) h⟩)
  | LSR1 lsd hs h => exact .inr (.inr ⟨lsd, covered_of_closure_LSR1 lsd hs h⟩)

lemma derivesLSR_of_rule {S Q : Pat 3} (h : Rule S Q) : RuleLSR S Q := by
  cases h with
  | D e he hs h => exact .D e he hs h
  | W hs h => exact .W hs h
  | R sd hd hs h => exact .R sd hd hs h
  | T sd hd hs h => exact .T sd hd hs h
  | TPlus sd hd hs h => exact .TPlus sd hd hs h

lemma derivesLSR_of_derives {P Q : Pat 3} (h : Derives P Q) : DerivesLSR P Q := by
  induction h with
  | refl => exact .refl
  | tail _ hr ih => exact ih.tail (derivesLSR_of_rule hr)

lemma derivesLSR_of_stageLSR {P S : Pat 3} (h : StageLSR P S) : DerivesLSR P S := by
  induction h with
  | refl => exact .refl
  | step _ sd ih => exact ih.tail (derivesLSR_of_rule (rule_apply sd))
  | lsr _ lsd ih => exact ih.tail (.LSR1 lsd rfl (lsd.isClosure_LSR1))

/-- **D and W can be done last** for derivations by `(D, W, R, T, T⁺, LSR₁)`. -/
theorem derivesLSR_iff_covered {P Q : Pat 3} :
    DerivesLSR P Q ↔ ∃ S, StageLSR P S ∧ Covered Q S := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨P, .refl P, covered_refl P⟩
    | tail _ hr ih =>
      obtain ⟨S, hS, hc⟩ := ih
      rcases ruleLSR_covered hr with h | ⟨sd, h⟩ | ⟨lsd, h⟩
      · exact ⟨S, hS, covered_trans h hc⟩
      · obtain ⟨sd', h'⟩ := covered_apply hc sd
        exact ⟨sd'.apply, hS.step sd', covered_trans h h'⟩
      · obtain ⟨lsd', h'⟩ := covered_apply_LSR hc lsd
        exact ⟨lsd'.apply, hS.lsr lsd', covered_trans h h'⟩
  · rintro ⟨S, hS, hc⟩
    exact (derivesLSR_of_stageLSR hS).trans
      (derivesLSR_of_derives (derives_iff_covered.mpr ⟨S, .refl S, hc⟩))

theorem derivesLSR_plus_iff {P Q : Pat 3} :
    DerivesLSR P (plus Q) ↔ ∃ S, StageLSR P S ∧ StrictCovered Q S := by
  simp only [derivesLSR_iff_covered, covered_plus]

lemma derivesLSR_of_plus {P Q : Pat 3} (h : DerivesLSR P (plus Q)) : DerivesLSR P Q := by
  rw [derivesLSR_plus_iff] at h
  obtain ⟨S, hS, f, hf, -, hrel⟩ := h
  exact derivesLSR_iff_covered.mpr ⟨S, hS, f, hf, hrel⟩

/-- Completeness ("at least one") of `(D, W, R, T, T⁺, LSR₁)` at order 3. -/
def DecidesLSR : Prop :=
  ∀ P Q : Pat 3, DerivesLSR P (plus Q) ∨ DerivesLSR Q (plus P) ∨ (DerivesLSR P Q ∧ DerivesLSR Q P)

/-- Full trichotomy `C₃` for `(D, W, R, T, T⁺, LSR₁)`. -/
def CN_LSR : Prop :=
  ∀ P Q : Pat 3,
    (DerivesLSR P (plus Q) ∧ ¬ DerivesLSR Q (plus P) ∧ ¬ (DerivesLSR P Q ∧ DerivesLSR Q P)) ∨
    (¬ DerivesLSR P (plus Q) ∧ DerivesLSR Q (plus P) ∧ ¬ (DerivesLSR P Q ∧ DerivesLSR Q P)) ∨
    (¬ DerivesLSR P (plus Q) ∧ ¬ DerivesLSR Q (plus P) ∧ (DerivesLSR P Q ∧ DerivesLSR Q P))

/-! ### Part 3: Soundness of `(D, W, R, T, T⁺, LSR₁)` in Every Presentation -/

/-- A realization (covering) of a `Pat 3` in `R` with top ordinal `γ`. -/
def HasPatCoverTop (R : Rows) (P : Pat 3) (γ : O) : Prop :=
  ∃ f : Fin P.size → O, StrictMono f ∧ f P.top = γ ∧
    ∀ i j : Fin P.size, i < j → 1 ≤ P.rel i j → R (P.rel i j) (f i) (f j)

/-- A realization of a `Pat 3` in `R` with top ordinal `≤ γ`. -/
def HasPatCoverLe (R : Rows) (P : Pat 3) (γ : O) : Prop :=
  ∃ f : Fin P.size → O, StrictMono f ∧ f P.top ≤ γ ∧
    ∀ i j : Fin P.size, i < j → 1 ≤ P.rel i j → R (P.rel i j) (f i) (f j)

private lemma row_one_between {R : Rows} {A : ℕ → Prop} {bb : Bool}
    (hR : presents A bb R) (hA1 : A 1) {x δ u : O}
    (hxδ : x < δ) (hδu : δ < u) (hR1 : R 1 x u) : R 1 x δ := by
  refine (hR.2 1 (by decide) hA1 x δ).mpr ⟨hxδ.le, fun blocks hlen n p hs v hv => ?_⟩
  rcases blocks with _ | ⟨k₁, bs⟩
  · simp [sigma]
  · have hbs : bs = [] := by cases bs with | nil => rfl | cons _ _ => simp at hlen
    subst hbs
    constructor
    · rintro ⟨w, hw, hnot⟩
      exact ⟨w, fun j => (hw j).trans hxδ, hnot⟩
    · rintro ⟨w, hw, hnot⟩
      exact (((hR.2 1 (by decide) hA1 x u).1 hR1).2 [k₁] (by simp) n p hs v hv).2
        ⟨w, fun j => (hw j).trans hδu, hnot⟩

private lemma row_source_pos {R : Rows} {A : ℕ → Prop} {bb : Bool}
    (hR : presents A bb R) (hA1 : A 1) {x y : O} (hxy : x < y) (hR1 : R 1 x y) : 0 < x := by
  by_contra h0
  have hx0 : x = 0 := le_antisymm (le_of_not_gt h0) (OrderBot.bot_le x)
  subst hx0
  have hEy : sigma R A bb y (.neg (.le 0 0)) [1] (fun _ => 0) :=
    ⟨fun _ => 0, fun _ => hxy, by simp [sigma, OriginalProblems.Patterns.Matrix.eval]⟩
  have hEx := (((hR.2 1 (by decide) hA1 0 y).1 hR1).2 [1] (by simp) 0 (.neg (.le 0 0))
    (by simp [OriginalProblems.Patterns.Matrix.inScope]) (fun _ => 0) (fun _ h => by omega)).2 hEy
  rcases hEx with ⟨w, hw, _⟩
  exact not_lt_zero (hw 0)

private lemma row_respect_local {R : Rows} {A : ℕ → Prop} {bb : Bool}
    (hR : presents A bb R) (hA : ∀ r, 1 ≤ r → r ≤ 3 → A r)
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) {x p a : O}
    (hxp : x < p) (hpa : p < a) (hRxa : R k x a) (hRpa : R 2 p a) : R k x p := by
  have hAk : A k := hA k hk1 hk3
  have hA2 : A 2 := hA 2 (by decide) (by decide)
  have hA1 : A 1 := hA 1 le_rfl (by decide)
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
  · exact row_one_between hR hA1 hxp hpa hRxa
  · refine (hR.2 k hk1 hAk x p).mpr ⟨hxp.le, fun blocks hlen n p' hs v hv => ?_⟩
    rcases blocks with _ | ⟨k₁, rest⟩
    · simp [sigma]
    · have hrest_le : rest.length ≤ 2 := by simp at hlen; omega
      have hs1 : p'.inScope (rest.sum + (k₁ + n)) := by
        have : rest.sum + (k₁ + n) = (k₁ :: rest).sum + n := by simp; omega
        rwa [this]
      constructor
      · rintro ⟨w, hw, hnot⟩
        refine ⟨w, fun j => (hw j).trans hxp, fun hp' => ?_⟩
        have hpw : ∀ i < k₁ + n, push k₁ w v i < p := fun i hi => by
          unfold push; split_ifs with h
          · exact (hw _).trans hxp
          · exact (hv _ (by omega)).trans hxp
        have ha' : sigma R A bb a p' rest (push k₁ w v) :=
          (((hR.2 2 (by decide) hA2 p a).1 hRpa).2 rest hrest_le (k₁ + n) p' hs1
            (push k₁ w v) hpw).1 hp'
        have hx' : sigma R A bb x p' (k₁ :: rest) v := ⟨w, hw, hnot⟩
        have ha_all := (((hR.2 k hk1 hAk x a).1 hRxa).2 (k₁ :: rest) hlen n p' hs v hv).1 hx'
        -- wait: we need `hnot` directly via `R k x a` on `rest`!
        have hpwx : ∀ i < k₁ + n, push k₁ w v i < x := fun i hi => by
          unfold push; split_ifs with h
          · exact hw _
          · exact hv _ (by omega)
        have hrest_k : rest.length ≤ k := by omega
        exact hnot ((((hR.2 k hk1 hAk x a).1 hRxa).2 rest hrest_k (k₁ + n) p' hs1
          (push k₁ w v) hpwx).2 ha')
      · rintro ⟨w, hw, hnot⟩
        have hpw : ∀ i < k₁ + n, push k₁ w v i < p := fun i hi => by
          unfold push; split_ifs with h
          · exact hw _
          · exact (hv _ (by omega)).trans hxp
        have hnot_a : ¬ sigma R A bb a p' rest (push k₁ w v) := fun ha' =>
          hnot ((((hR.2 2 (by decide) hA2 p a).1 hRpa).2 rest hrest_le (k₁ + n) p' hs1
            (push k₁ w v) hpw).2 ha')
        exact (((hR.2 k hk1 hAk x a).1 hRxa).2 (k₁ :: rest) hlen n p' hs v hv).2
          ⟨w, fun j => (hw j).trans hpa, hnot_a⟩

private lemma stepData_sound {R : Rows} {A : ℕ → Prop} {bb : Bool}
    (hR : presents A bb R) (hA : ∀ r, 1 ≤ r → r ≤ 3 → A r)
    {S : Pat 3} (sd : StepData S) {γ : O} (hc : HasPatCoverTop R S γ) :
    HasPatCoverTop R sd.apply γ := by
  obtain ⟨f, hmono, htop, hrel⟩ := hc
  have hrel_le : ∀ {i j : Fin S.size} {m : ℕ}, i ≤ j → 1 ≤ m → m ≤ S.rel i j → R m (f i) (f j) := by
    intro i j m hij hm1 hmle
    have hm3 : m ≤ 3 := hmle.trans (S.le_N i j)
    rcases hij.eq_or_lt with rfl | hlt
    · exact row_refl' hR hm1 (hA m hm1 hm3) _
    · exact row_le_of_row hR hm1 hmle (hA m hm1 hm3) (hA _ (by omega) (S.le_N i j))
        (hrel i j hlt (by omega))
  -- Split into R (`sd.d = sd.a`) and T⁺ (`sd.a < sd.d`)
  rcases sd.had.eq_or_lt with hda | had
  · -- Rule R (`sd.d = sd.a`): use `RoadPatMatRefl.reflect`
    have hda' : sd.d = sd.a := hda.symm
    let x : Fin sd.a.val → O := fun i => f ⟨i.val, by omega⟩
    let y : Fin sd.q → O := fun j => f (sd.Y j)
    have hx : ∀ i, x i < f sd.a := fun i => hmono (by simp [Fin.lt_def])
    have hy : ∀ j, f sd.a ≤ y j := fun j => hmono.monotone (sd.hY_lo j)
    have hyc : ∀ j, y j < f sd.c := fun j => hmono (sd.hY_hi j)
    have hk1 : 1 ≤ S.rel sd.a sd.c := sd.hk
    have hRac : R (S.rel sd.a sd.c) (f sd.a) (f sd.c) := hrel sd.a sd.c sd.hac hk1
    obtain ⟨y', hy'_lt, hxy', hy'_ord, hRxy', hRy'y', hRy'a⟩ :=
      reflect hR hk1 (fun r hr1 hr2 => hA r hr1 (hr2.trans (S.le_N _ _)))
        (hmono sd.hac) hRac (K := 3) hA x y hx hy hyc
    let g : Fin (S.size + sd.q) → O := fun p =>
      match sd.classify p with
      | .inl z => f z
      | .inr j => y' j
    have ge : ∀ z, g (sd.emb z) = f z := fun z => by simp only [g, sd.classify_emb]
    have gi : ∀ j, g (sd.ins j) = y' j := fun j => by simp only [g, sd.classify_ins]
    refine ⟨g, ?_, ?_, ?_⟩
    · intro p r hpr
      rcases sd.classify_spec p with ⟨z, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases sd.classify_spec r with ⟨w, rfl⟩ | ⟨j, rfl⟩
      · rw [ge, ge]; exact hmono (sd.emb_lt_emb_iff.mp hpr)
      · rw [ge, gi]
        have hza : z < sd.a := hda' ▸ sd.emb_lt_ins_iff.mp hpr
        exact hxy' ⟨z.val, hza⟩ j
      · rw [gi, ge]
        have haw : sd.a ≤ w := hda' ▸ sd.ins_lt_emb_iff.mp hpr
        exact (hy'_lt i).trans_le (hmono.monotone haw)
      · rw [gi, gi]
        exact hy'_ord i j (hmono (sd.hY_mono (sd.ins_lt_ins_iff.mp hpr)))
    · rw [sd.apply_top, ge, htop]
    · intro p r hpr hm1
      change 1 ≤ sd.stepRel p r at hm1
      change R (sd.stepRel p r) (g p) (g r)
      rcases sd.classify_spec p with ⟨z, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases sd.classify_spec r with ⟨w, rfl⟩ | ⟨j, rfl⟩
      · rw [sd.stepRel_emb_emb] at hm1 ⊢; rw [ge, ge]
        exact hrel z w (sd.emb_lt_emb_iff.mp hpr) hm1
      · have hza : z < sd.a := hda' ▸ sd.emb_lt_ins_iff.mp hpr
        rw [sd.stepRel_emb_ins_lt hza] at hm1 ⊢; rw [ge, gi]
        exact hRxy' (S.rel z (sd.Y j)) hm1 (S.le_N _ _) ⟨z.val, hza⟩ j
          (hrel z (sd.Y j) (lt_of_lt_of_le hza (sd.hY_lo j)) hm1)
      · have hdw : sd.d ≤ w := sd.ins_lt_emb_iff.mp hpr
        have haw : sd.a ≤ w := hda' ▸ hdw
        rw [sd.stepRel_ins_emb hdw] at hm1 ⊢; rw [gi, ge]
        set m := min sd.topVal (min (S.rel (sd.Y i) sd.c) (S.rel sd.d w))
        have hm_top : m < S.rel sd.a sd.c := by
          have := sd.topVal_le_k_sub; omega
        have hm_Yc : m ≤ S.rel (sd.Y i) sd.c := by omega
        have hm_aw : m ≤ S.rel sd.a w := by rw [← hda']; omega
        have hm3 : m ≤ 3 := hm_top.le.trans (S.le_N _ _)
        have h1 : R m (y' i) (f sd.a) :=
          hRy'a m hm1 hm_top i (hrel_le (sd.hY_hi i).le hm1 hm_Yc)
        have h2 : R m (f sd.a) (f w) := hrel_le haw hm1 hm_aw
        exact row_trans' hR hm1 (hA m hm1 hm3) h1 h2
      · rw [sd.stepRel_ins_ins] at hm1 ⊢; rw [gi, gi]
        exact hRy'y' (S.rel (sd.Y i) (sd.Y j)) hm1 (S.le_N _ _) i j
          (hrel (sd.Y i) (sd.Y j) (sd.hY_mono (sd.ins_lt_ins_iff.mp hpr)) hm1)
  · -- Rule T⁺ (`sd.a < sd.d`): use `RoadPatOrdTrans.transfer_up`
    have hh2 : 2 ≤ S.rel sd.a sd.d := sd.hh had
    have hk1 : 1 ≤ S.rel sd.a sd.c := sd.hk
    let x : Fin sd.a.val → O := fun i => f ⟨i.val, by omega⟩
    let y : Fin sd.q → O := fun j => f (sd.Y j)
    let w : ℕ := sd.d.val - sd.a.val
    have hw_pos : 0 < w := by have : sd.a.val < sd.d.val := had; omega
    let zPt : Fin w → Fin S.size := fun i => ⟨sd.a.val + i.val, by omega⟩
    let z : Fin w → O := fun i => f (zPt i)
    let μ : Fin w → ℕ := fun i => min (S.rel sd.a sd.d - 1) (S.rel (zPt i) sd.d)
    have hzd : ∀ i, 1 ≤ μ i → R (μ i) (z i) (f sd.d) := fun i hμ1 =>
      hrel_le (by simp [zPt, Fin.le_def]; omega) hμ1 (min_le_right _ _)
    obtain ⟨y', hy'_lt, hzy', hxy', hy'_ord, hRxy', hRy'y', hRy'd, hRzy'⟩ :=
      transfer_up hR hh2 hk1 (fun r hr1 hr2 => hA r hr1 (hr2.trans (S.le_N _ _)))
        (fun r hr1 hr2 => hA r hr1 (hr2.trans (S.le_N _ _)))
        (hmono had) (hrel sd.a sd.d had (by omega))
        (hmono sd.hac) (hrel sd.a sd.c sd.hac hk1)
        hw_pos hA x y (fun i => hmono (by simp [Fin.lt_def]))
        (fun j => hmono.monotone (sd.hY_lo j)) (fun j => hmono (sd.hY_hi j))
        z μ (fun i => hmono (by simp [zPt, Fin.lt_def]; omega))
        (fun i => by dsimp [μ]; omega) hzd
    let g : Fin (S.size + sd.q) → O := fun p =>
      match sd.classify p with
      | .inl q => f q
      | .inr j => y' j
    have ge : ∀ q, g (sd.emb q) = f q := fun q => by simp only [g, sd.classify_emb]
    have gi : ∀ j, g (sd.ins j) = y' j := fun j => by simp only [g, sd.classify_ins]
    refine ⟨g, ?_, ?_, ?_⟩
    · intro p r hpr
      rcases sd.classify_spec p with ⟨q, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases sd.classify_spec r with ⟨v, rfl⟩ | ⟨j, rfl⟩
      · rw [ge, ge]; exact hmono (sd.emb_lt_emb_iff.mp hpr)
      · rw [ge, gi]
        have hqd : q < sd.d := sd.emb_lt_ins_iff.mp hpr
        by_cases hqa : q < sd.a
        · exact hxy' ⟨q.val, hqa⟩ j
        · have haq : sd.a.val ≤ q.val := not_lt.mp hqa
          have hqd' : q.val < sd.d.val := hqd
          have hqeq : zPt ⟨q.val - sd.a.val, by omega⟩ = q := by ext; simp [zPt]; omega
          have := hzy' ⟨q.val - sd.a.val, by omega⟩ j
          simpa [z, hqeq] using this
      · rw [gi, ge]
        exact (hy'_lt i).trans_le (hmono.monotone (sd.ins_lt_emb_iff.mp hpr))
      · rw [gi, gi]
        exact hy'_ord i j (hmono (sd.hY_mono (sd.ins_lt_ins_iff.mp hpr)))
    · rw [sd.apply_top, ge, htop]
    · intro p r hpr hm1
      change 1 ≤ sd.stepRel p r at hm1
      change R (sd.stepRel p r) (g p) (g r)
      rcases sd.classify_spec p with ⟨q, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases sd.classify_spec r with ⟨v, rfl⟩ | ⟨j, rfl⟩
      · rw [sd.stepRel_emb_emb] at hm1 ⊢; rw [ge, ge]
        exact hrel q v (sd.emb_lt_emb_iff.mp hpr) hm1
      · have hqd : q < sd.d := sd.emb_lt_ins_iff.mp hpr
        rw [ge, gi]
        by_cases hqa : q < sd.a
        · rw [sd.stepRel_emb_ins_lt hqa] at hm1 ⊢
          exact hRxy' (S.rel q (sd.Y j)) hm1 (S.le_N _ _) ⟨q.val, hqa⟩ j
            (hrel q (sd.Y j) (lt_of_lt_of_le hqa (sd.hY_lo j)) hm1)
        · have haq : sd.a ≤ q := le_of_not_gt hqa
          rw [sd.stepRel_emb_ins_ge haq hqd] at hm1 ⊢
          set m := min (S.rel sd.a sd.d - 1) (min (S.rel sd.a (sd.Y j)) (S.rel q sd.d))
          have haq' : sd.a.val ≤ q.val := haq
          have hqd' : q.val < sd.d.val := hqd
          let idx : Fin w := ⟨q.val - sd.a.val, by omega⟩
          have hqeq : zPt idx = q := by ext; simp [zPt, idx]; omega
          have hm3 : m ≤ 3 := by have := S.le_N sd.a sd.d; omega
          have hmμ : m ≤ μ idx := by dsimp [μ]; rw [hqeq]; omega
          have hmay : R m (f sd.a) (y j) := hrel_le (sd.hY_lo j) hm1 (by omega)
          have := hRzy' m hm1 hm3 idx j hmμ hmay
          simpa [z, hqeq] using this
      · have hdv : sd.d ≤ v := sd.ins_lt_emb_iff.mp hpr
        rw [sd.stepRel_ins_emb hdv] at hm1 ⊢; rw [gi, ge]
        set m := min sd.topVal (min (S.rel (sd.Y i) sd.c) (S.rel sd.d v))
        have hmk : m < S.rel sd.a sd.c := by have := sd.topVal_le_k_sub; omega
        have hmh : m + 2 ≤ S.rel sd.a sd.d := by have := sd.topVal_le_h_sub had; omega
        have hm3 : m ≤ 3 := hmk.le.trans (S.le_N _ _)
        have h1 : R m (y' i) (f sd.d) :=
          hRy'd m hm1 hmk hmh i (hrel_le (sd.hY_hi i).le hm1 (by omega))
        have h2 : R m (f sd.d) (f v) := hrel_le hdv hm1 (by omega)
        exact row_trans' hR hm1 (hA m hm1 hm3) h1 h2
      · rw [sd.stepRel_ins_ins] at hm1 ⊢; rw [gi, gi]
        exact hRy'y' (S.rel (sd.Y i) (sd.Y j)) hm1 (S.le_N _ _) i j
          (hrel (sd.Y i) (sd.Y j) (sd.hY_mono (sd.ins_lt_ins_iff.mp hpr)) hm1)

private lemma lsrData_sound {R : Rows} {A : ℕ → Prop} {bb : Bool}
    (hR : presents A bb R) (hA : ∀ r, 1 ≤ r → r ≤ 3 → A r)
    {S : Pat 3} (lsd : LSRData S) {γ : O} (hc : HasPatCoverTop R S γ) :
    HasPatCoverTop R lsd.apply γ := by
  obtain ⟨f, hmono, htop, hrel⟩ := hc
  have hA1 : A 1 := hA 1 le_rfl (by decide)
  have hA2 : A 2 := hA 2 (by decide) (by decide)
  have hA3 : A 3 := hA 3 (by decide) le_rfl
  have hrel_le : ∀ {i j : Fin S.size} {m : ℕ}, i ≤ j → 1 ≤ m → m ≤ S.rel i j → R m (f i) (f j) := by
    intro i j m hij hm1 hmle
    have hm3 : m ≤ 3 := hmle.trans (S.le_N i j)
    rcases hij.eq_or_lt with rfl | hlt
    · exact row_refl' hR hm1 (hA m hm1 hm3) _
    · exact row_le_of_row hR hm1 hmle (hA m hm1 hm3) (hA _ (by omega) (S.le_N i j))
        (hrel i j hlt (by omega))
  have hR3ac : R 3 (f lsd.a) (f lsd.c) := hrel_le lsd.hac.le (by decide) (by rw [lsd.h3])
  have hR1cd : R 1 (f lsd.c) (f lsd.d) := hrel_le lsd.hcd.le le_rfl lsd.h1
  have hR2au : R 2 (f lsd.a) (f lsd.u) := hrel_le lsd.hau (by decide) lsd.h2
  have ha_pos : 0 < f lsd.a :=
    row_source_pos hR hA1 (hmono lsd.hac) (row_le_of_row hR le_rfl (by decide) hA1 hA3 hR3ac)
  obtain ⟨bnd, hbnd_lt, hbnd_ge⟩ := exists_bound_lt ha_pos
    (fun i : Fin lsd.a.val => f ⟨i.val, by omega⟩) (fun i => hmono (by simp [Fin.lt_def]))
  obtain ⟨p₀, _, hbnd_p0, hp0_lt, _, _, hR2_p0a, _, hCof⟩ :=
    limit_source_reflection_param hR (m := 3) le_rfl hA (k := 0) hbnd_lt (hmono lsd.hac)
      (hmono lsd.hcd) hR3ac hR1cd Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  have hu_pos : 0 < f lsd.u := ha_pos.trans_le (hmono.monotone lsd.hau)
  obtain ⟨q₀, hq0_lt, hq0_ge⟩ := exists_bound_lt hu_pos
    (fun i : Fin lsd.u.val => f ⟨i.val, by omega⟩) (fun i => hmono (by simp [Fin.lt_def]))
  have hp0_u : p₀ < f lsd.u := hp0_lt.trans_le (hmono.monotone lsd.hau)
  obtain ⟨δ, hδ_lt, hq_δ, hR3_p0δ, _⟩ :=
    hCof (f lsd.u) (hmono.monotone lsd.hau) hR2au (max p₀ q₀) (max_lt hp0_u hq0_lt)
  have hp0_δ : p₀ < δ := (le_max_left p₀ q₀).trans_lt hq_δ
  let g : Fin (S.size + 2) → O := fun p =>
    match lsd.classify p with
    | .old x => f x
    | .isP0 => p₀
    | .isDl => δ
  have ge : ∀ x, g (lsd.emb x) = f x := fun x => by simp only [g, lsd.classify_emb]
  have gp : g lsd.p0 = p₀ := by simp only [g, lsd.classify_p0]
  have gd : g lsd.dl = δ := by simp only [g, lsd.classify_dl]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro p r hpr
    rcases lsd.classify_spec p with ⟨x, rfl⟩ | rfl | rfl <;>
    rcases lsd.classify_spec r with ⟨y, rfl⟩ | rfl | rfl
    · rw [ge, ge]; exact hmono (lsd.emb_lt_emb_iff.mp hpr)
    · rw [ge, gp]
      have hxa : x < lsd.a := lsd.emb_lt_p0_iff.mp hpr
      exact (hbnd_ge ⟨x.val, hxa⟩).trans_lt hbnd_p0
    · rw [ge, gd]
      have hxu : x < lsd.u := lsd.emb_lt_dl_iff.mp hpr
      exact ((hq0_ge ⟨x.val, hxu⟩).trans (le_max_right p₀ q₀)).trans_lt hq_δ
    · rw [gp, ge]
      exact hp0_lt.trans_le (hmono.monotone (lsd.p0_lt_emb_iff.mp hpr))
    · exact absurd hpr (lt_irrefl _)
    · rw [gp, gd]; exact hp0_δ
    · rw [gd, ge]
      exact hδ_lt.trans_le (hmono.monotone (lsd.dl_lt_emb_iff.mp hpr))
    · exact absurd (hpr.trans lsd.p0_lt_dl) (lt_irrefl _)
    · exact absurd hpr (lt_irrefl _)
  · rw [lsd.apply_top, ge, htop]
  · intro p r hpr hm1
    change 1 ≤ lsd.lsrRel p r at hm1
    change R (lsd.lsrRel p r) (g p) (g r)
    rcases lsd.classify_spec p with ⟨x, rfl⟩ | rfl | rfl <;>
    rcases lsd.classify_spec r with ⟨y, rfl⟩ | rfl | rfl
    · have hxy := lsd.emb_lt_emb_iff.mp hpr
      rw [lsd.lsrRel_emb_emb hxy.le] at hm1 ⊢; rw [ge, ge]
      exact hrel x y hxy hm1
    · have hxa := lsd.emb_lt_p0_iff.mp hpr
      rw [lsd.lsrRel_emb_p0 hxa] at hm1 ⊢; rw [ge, gp]
      exact row_respect_local hR hA hm1 (S.le_N x lsd.a)
        ((hbnd_ge ⟨x.val, hxa⟩).trans_lt hbnd_p0) hp0_lt (hrel x lsd.a hxa hm1) hR2_p0a
    · have hxu := lsd.emb_lt_dl_iff.mp hpr
      rw [ge, gd]
      by_cases hxa : x < lsd.a
      · rw [lsd.lsrRel_emb_dl_lt hxa] at hm1 ⊢
        have h1 : R (S.rel x lsd.a) (f x) p₀ :=
          row_respect_local hR hA hm1 (S.le_N x lsd.a)
            ((hbnd_ge ⟨x.val, hxa⟩).trans_lt hbnd_p0) hp0_lt (hrel x lsd.a hxa hm1) hR2_p0a
        have h2 : R (S.rel x lsd.a) p₀ δ :=
          row_le_of_row hR hm1 (S.le_N x lsd.a) (hA _ hm1 (S.le_N x lsd.a)) hA3 hR3_p0δ
        exact row_trans' hR hm1 (hA _ hm1 (S.le_N x lsd.a)) h1 h2
      · have hax := le_of_not_gt hxa
        rw [lsd.lsrRel_emb_dl_ge hax hxu] at hm1 ⊢
        have hmeq : min (S.rel x lsd.u) 1 = 1 := by omega
        rw [hmeq]
        exact row_one_between hR hA1 (((hq0_ge ⟨x.val, hxu⟩).trans (le_max_right p₀ q₀)).trans_lt hq_δ)
          hδ_lt (hrel_le hxu.le le_rfl (by omega))
    · have hay := lsd.p0_lt_emb_iff.mp hpr
      rw [lsd.lsrRel_p0_emb hay] at hm1 ⊢; rw [gp, ge]
      set m := min 2 (S.rel lsd.a y)
      have hm2 : m ≤ 2 := min_le_left _ _
      have hm3 : m ≤ 3 := by omega
      have h1 : R m p₀ (f lsd.a) := row_le_of_row hR hm1 hm2 (hA m hm1 hm3) hA2 hR2_p0a
      have h2 : R m (f lsd.a) (f y) := hrel_le hay hm1 (min_le_right _ _)
      exact row_trans' hR hm1 (hA m hm1 hm3) h1 h2
    · exact absurd hpr (lt_irrefl _)
    · rw [gp, gd, lsd.lsrRel_p0_dl]; exact hR3_p0δ
    · rw [lsd.lsrRel_dl_emb (lsd.dl_lt_emb_iff.mp hpr)] at hm1; omega
    · exact absurd (hpr.trans lsd.p0_lt_dl) (lt_irrefl _)
    · exact absurd hpr (lt_irrefl _)

private lemma stageLSR_sound {R : Rows} {A : ℕ → Prop} {bb : Bool}
    (hR : presents A bb R) (hA : ∀ r, 1 ≤ r → r ≤ 3 → A r)
    {P S : Pat 3} (hS : StageLSR P S) {γ : O} (hc : HasPatCoverTop R P γ) :
    HasPatCoverTop R S γ := by
  induction hS with
  | refl => exact hc
  | step _ sd ih => exact stepData_sound hR hA sd ih
  | lsr _ lsd ih => exact lsrData_sound hR hA lsd ih

/-- **Soundness of `(D, W, R, T, T⁺, LSR₁)`**: every derivation preserves `HasPatCoverLe R · γ`
in every pure or additive presentation `presents A bb R` with `A 1, A 2, A 3`. -/
theorem derivesLSR_sound {R : Rows} {A : ℕ → Prop} {bb : Bool}
    (hR : presents A bb R) (hA : ∀ r, 1 ≤ r → r ≤ 3 → A r)
    {P Q : Pat 3} (hd : DerivesLSR P Q) {γ : O} (hc : HasPatCoverLe R P γ) :
    HasPatCoverLe R Q γ := by
  obtain ⟨S, hS, e, he_mono, he_rel⟩ := derivesLSR_iff_covered.mp hd
  obtain ⟨f, hf_mono, hf_le, hf_rel⟩ := hc
  obtain ⟨g, hg_mono, hg_top, hg_rel⟩ := stageLSR_sound hR hA hS ⟨f, hf_mono, rfl, hf_rel⟩
  refine ⟨fun i => g (e i), fun _ _ hij => hg_mono (he_mono hij), ?_, ?_⟩
  · exact (hg_mono.monotone (S.le_top (e Q.top))).trans (hg_top.le.trans hf_le)
  · intro i j hij hm1
    have hle := he_rel hij
    have hm3 : Q.rel i j ≤ 3 := Q.le_N i j
    exact row_le_of_row hR hm1 hle (hA _ hm1 hm3) (hA _ (by omega) (S.le_N _ _))
      (hg_rel (e i) (e j) (he_mono hij) (by omega))

/-! ### Part 4: The Order-3 Candidate Pair `(PStar, BStar)` and Semantic Equivalence -/

/-- Relation matrix of `B*` (4 points `0 < 1 < 2 < 3`: `0 ≤₃ 1, 0 ≤₃ 2, 1 ≤₂ 2, 0 ≤₂ 3, 1 ≤₁ 3, 2 ≤₁ 3`). -/
def valBStar (i j : ℕ) : ℕ :=
  if i = j then 3
  else if i = 0 ∧ j = 1 then 3
  else if i = 0 ∧ j = 2 then 3
  else if i = 0 ∧ j = 3 then 2
  else if i = 1 ∧ j = 2 then 2
  else if i = 1 ∧ j = 3 then 1
  else if i = 2 ∧ j = 3 then 1
  else 0

/-- The 4-point order-3 base pattern `B*`. -/
def BStar : Pat 3 where
  size := 4
  pos := by decide
  rel i j := valBStar i.val j.val
  le_N i j := by fin_cases i <;> fin_cases j <;> decide
  refl i := by fin_cases i <;> decide
  trans {i j k} hij hjk := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [valBStar]
  respect {i j k} hij hjk := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [valBStar]

/-- Relation matrix of `P*` (7 points `p₀ < b' < a₀ < b < a₁ < δ < a₂`), the 1-parameter LSR
extension of `B*`. -/
def valPStar (i j : ℕ) : ℕ :=
  if i = j then 3
  else if i = 0 ∧ j = 1 then 3
  else if i = 0 ∧ j = 2 then 2
  else if i = 0 ∧ j = 3 then 2
  else if i = 0 ∧ j = 4 then 2
  else if i = 0 ∧ j = 5 then 3
  else if i = 0 ∧ j = 6 then 2
  else if i = 1 ∧ j = 2 then 2
  else if i = 1 ∧ j = 3 then 2
  else if i = 1 ∧ j = 4 then 2
  else if i = 1 ∧ j = 5 then 2
  else if i = 1 ∧ j = 6 then 2
  else if i = 2 ∧ j = 3 then 3
  else if i = 2 ∧ j = 4 then 3
  else if i = 2 ∧ j = 5 then 1
  else if i = 2 ∧ j = 6 then 2
  else if i = 3 ∧ j = 4 then 2
  else if i = 3 ∧ j = 5 then 1
  else if i = 3 ∧ j = 6 then 1
  else if i = 4 ∧ j = 5 then 1
  else if i = 4 ∧ j = 6 then 1
  else 0

/-- The 7-point order-3 pattern `P*`. -/
def PStar : Pat 3 where
  size := 7
  pos := by decide
  rel i j := valPStar i.val j.val
  le_N i j := by fin_cases i <;> fin_cases j <;> decide
  refl i := by fin_cases i <;> decide
  trans {i j k} hij hjk := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [valPStar]
  respect {i j k} hij hjk := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [valPStar]

/-- `P*` covers `B*` via `{2, 3, 4, 6}`. -/
theorem PStar_covers_BStar : Covered BStar PStar := by
  let e : Fin 4 → Fin 7 := fun i => match i with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6
  refine ⟨e, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [e]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [e, BStar, PStar, valBStar, valPStar]

theorem PStar_derivesLSR_BStar : DerivesLSR PStar BStar :=
  derivesLSR_iff_covered.mpr ⟨PStar, .refl PStar, PStar_covers_BStar⟩

/-- **Exact Semantic Equivalence of `P*` and `B*`**: in every pure or additive presentation
`presents A bb R` with `A 1, A 2, A 3`, `P*` and `B*` have the exact same realizing top ordinals. -/
theorem hasPatCoverTop_PStar_iff_BStar {R : Rows} {A : ℕ → Prop} {bb : Bool}
    (hR : presents A bb R) (hA : ∀ r, 1 ≤ r → r ≤ 3 → A r) (γ : O) :
    HasPatCoverTop R PStar γ ↔ HasPatCoverTop R BStar γ := by
  have hA1 : A 1 := hA 1 le_rfl (by decide)
  have hA2 : A 2 := hA 2 (by decide) (by decide)
  have hA3 : A 3 := hA 3 (by decide) le_rfl
  constructor
  · rintro ⟨f, hmono, htop, hrel⟩
    let e : Fin 4 → Fin 7 := fun i => match i with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 6
    refine ⟨fun i => f (e i), ?_, ?_, ?_⟩
    · intro i j hij; exact hmono (by fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide)
    · exact htop
    · intro i j hij hm1
      have hle : BStar.rel i j ≤ PStar.rel (e i) (e j) := by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
      have hlt : e i < e j := by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
      exact row_le_of_row hR hm1 hle (hA _ hm1 (BStar.le_N i j))
        (hA _ (by omega) (PStar.le_N _ _)) (hrel (e i) (e j) hlt (by omega))
  · rintro ⟨f, hmono, htop, hrel⟩
    let i0 : Fin BStar.size := ⟨0, by decide⟩
    let i1 : Fin BStar.size := ⟨1, by decide⟩
    let i2 : Fin BStar.size := ⟨2, by decide⟩
    let i3 : Fin BStar.size := ⟨3, by decide⟩
    have ha01 : f i0 < f i1 := hmono (by decide)
    have ha12 : f i1 < f i2 := hmono (by decide)
    have ha23 : f i2 < f i3 := hmono (by decide)
    have hR3_02 : R 3 (f i0) (f i2) := hrel i0 i2 (by decide) (by decide)
    have hR2_12 : R 2 (f i1) (f i2) := hrel i1 i2 (by decide) (by decide)
    have hR1_23 : R 1 (f i2) (f i3) := hrel i2 i3 (by decide) (by decide)
    have hR2_03 : R 2 (f i0) (f i3) := hrel i0 i3 (by decide) (by decide)
    have hR3_01 : R 3 (f i0) (f i1) := hrel i0 i1 (by decide) (by decide)
    have hR1_13 : R 1 (f i1) (f i3) := hrel i1 i3 (by decide) (by decide)
    have h0_pos : 0 < f i0 :=
      row_source_pos hR hA1 (ha01.trans ha12) (row_le_of_row hR le_rfl (by decide) hA1 hA3 hR3_02)
    obtain ⟨p₀, b', _, hp0_lt, hb'_btwn, _, hR2_p0a0, hR2_b'a0, hCof⟩ :=
      limit_source_reflection_param hR (m := 3) le_rfl hA (k := 1) h0_pos (ha01.trans ha12) ha23
        hR3_02 hR1_23 (fun _ => f i1) (fun _ => ha01) (fun _ => ha12) (fun _ => hR2_12)
    obtain ⟨δ, hδ_lt, ha1_δ, hR3_p0δ, hR2_b'δ⟩ :=
      hCof (f i3) ((ha01.trans ha12).trans ha23).le hR2_03 (f i2) ha23
    have hp0_b' : p₀ < b' 0 := (hb'_btwn 0).1
    have hb'_a0 : b' 0 < f i0 := (hb'_btwn 0).2
    have hR3_p0b' : R 3 p₀ (b' 0) :=
      row_respect_local hR hA (by decide) le_rfl hp0_b' ((hb'_a0.trans ha01).trans (ha12.trans ha1_δ))
        hR3_p0δ (hR2_b'δ 0)
    have hR2_p0a1 : R 2 p₀ (f i2) :=
      row_trans' hR (by decide) hA2 hR2_p0a0 (row_le_of_row hR (by decide) (by decide) hA2 hA3 hR3_02)
    have hR2_p0b : R 2 p₀ (f i1) :=
      row_trans' hR (by decide) hA2 hR2_p0a0 (row_le_of_row hR (by decide) (by decide) hA2 hA3 hR3_01)
    have hR2_p0a2 : R 2 p₀ (f i3) := row_trans' hR (by decide) hA2 hR2_p0a0 hR2_03
    have hR2_b'b : R 2 (b' 0) (f i1) :=
      row_trans' hR (by decide) hA2 (hR2_b'a0 0) (row_le_of_row hR (by decide) (by decide) hA2 hA3 hR3_01)
    have hR2_b'a1 : R 2 (b' 0) (f i2) :=
      row_trans' hR (by decide) hA2 (hR2_b'a0 0) (row_le_of_row hR (by decide) (by decide) hA2 hA3 hR3_02)
    have hR2_b'a2 : R 2 (b' 0) (f i3) := row_trans' hR (by decide) hA2 (hR2_b'a0 0) hR2_03
    have hR1_a0δ : R 1 (f i0) δ :=
      row_one_between hR hA1 ((ha01.trans ha12).trans ha1_δ) hδ_lt
        (row_le_of_row hR le_rfl (by decide) hA1 hA2 hR2_03)
    have hR1_bδ : R 1 (f i1) δ := row_one_between hR hA1 (ha12.trans ha1_δ) hδ_lt hR1_13
    have hR1_a1δ : R 1 (f i2) δ := row_one_between hR hA1 ha1_δ hδ_lt hR1_23
    let g : Fin 7 → O := fun i => match i with
      | 0 => p₀ | 1 => b' 0 | 2 => f i0 | 3 => f i1 | 4 => f i2 | 5 => δ | 6 => f i3
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [g] at hij ⊢
      all_goals first
        | exact absurd hij (by decide)
        | exact hp0_b' | exact hp0_lt | exact hb'_a0 | exact ha01 | exact ha12 | exact ha1_δ | exact hδ_lt
        | exact hp0_lt.trans ha01 | exact hp0_lt.trans (ha01.trans ha12)
        | exact hp0_lt.trans ((ha01.trans ha12).trans ha1_δ)
        | exact hp0_lt.trans ((ha01.trans ha12).trans ha23)
        | exact hb'_a0.trans ha01 | exact hb'_a0.trans (ha01.trans ha12)
        | exact hb'_a0.trans ((ha01.trans ha12).trans ha1_δ)
        | exact hb'_a0.trans ((ha01.trans ha12).trans ha23)
        | exact ha01.trans ha12 | exact (ha01.trans ha12).trans ha1_δ
        | exact (ha01.trans ha12).trans ha23 | exact ha12.trans ha1_δ | exact ha12.trans ha23
        | exact ha23
    · exact htop
    · intro i j hij hm1
      fin_cases i <;> fin_cases j <;> dsimp only [PStar, valPStar, g] at hij hm1 ⊢
      all_goals first
        | exact absurd hij (by decide)
        | exact absurd hm1 (by decide)
        | exact hR3_p0b' | exact hR2_p0a0 | exact hR2_p0b | exact hR2_p0a1 | exact hR3_p0δ | exact hR2_p0a2
        | exact hR2_b'a0 0 | exact hR2_b'b | exact hR2_b'a1 | exact hR2_b'δ 0 | exact hR2_b'a2
        | exact hR3_01 | exact hR3_02 | exact hR1_a0δ | exact hR2_03
        | exact hR2_12 | exact hR1_bδ | exact hR1_13 | exact hR1_a1δ | exact hR1_23

/-- `B*` is realizable in the canonical pure presentation `canon (fun _ => True) false`
(witnessed by `{0, 1, 3, 4}` inside `patternQ 4 4`). -/
theorem BStar_realizable :
    ∃ γ : O, HasPatCoverTop (canon (fun _ => True) false) BStar γ := by
  have hvalid := GeminiPatOrdRefuteAllCN.patternQ_valid (N := 4) (m := 4) (by decide) le_rfl
  obtain ⟨hcov_top, _⟩ := canonicalValue_spec hvalid
  obtain ⟨f, hcov, _⟩ := hcov_top
  have hmono : StrictMono f := hcov.1
  have hsz : size (GeminiPatOrdRefuteAllCN.patternQ 4 4) = 5 := by
    unfold GeminiPatOrdRefuteAllCN.patternQ GeminiPatOrdRefuteAllCN.sizeQ
      GeminiPatOrdRefuteAllCN.tailLen
    rw [size_encodeMatrix]
  let idxVal : Fin 4 → ℕ := fun i => match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4
  let idx : Fin 4 → Fin (size (GeminiPatOrdRefuteAllCN.patternQ 4 4)) := fun i =>
    ⟨idxVal i, by rw [hsz]; fin_cases i <;> decide⟩
  refine ⟨f (idx 3), fun i => f (idx i), ?_, rfl, ?_⟩
  · intro i j hij
    apply hmono
    exact Fin.mk_lt_mk.mpr (by fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide)
  · intro i j hij hm1
    have hrel_step : ∀ (a b k : ℕ) (ha : a < GeminiPatOrdRefuteAllCN.sizeQ 4)
        (hb : b < GeminiPatOrdRefuteAllCN.sizeQ 4),
        1 ≤ k → k ≤ 4 →
        k ≤ GeminiPatOrdRefuteAllCN.valQ 4 4 a b →
        canon (fun _ => True) false k
          (f ⟨a, by unfold GeminiPatOrdRefuteAllCN.patternQ; rw [size_encodeMatrix]; exact ha⟩)
          (f ⟨b, by unfold GeminiPatOrdRefuteAllCN.patternQ; rw [size_encodeMatrix]; exact hb⟩) := by
      intro a b k ha hb hk1 hk4 hle
      exact hcov.2 k hk4
        ⟨a, by unfold GeminiPatOrdRefuteAllCN.patternQ; rw [size_encodeMatrix]; exact ha⟩
        ⟨b, by unfold GeminiPatOrdRefuteAllCN.patternQ; rw [size_encodeMatrix]; exact hb⟩
        ((rel_encodeMatrix 4 (GeminiPatOrdRefuteAllCN.sizeQ 4) _ hk1 hk4 ha hb).2 (decide_eq_true hle))
    fin_cases i <;> fin_cases j <;> dsimp only [BStar, valBStar, idx, idxVal] at hij hm1 ⊢
    all_goals first
      | exact absurd hij (by decide)
      | exact hrel_step _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **`P* ⊬_{LSR₁} B* ⊕ •`**: immediate from soundness of `(D, W, R, T, T⁺, LSR₁)`,
semantic equivalence of `P*` and `B*`, and realizability of `B*`. -/
theorem PStar_not_derivesLSR_plus_BStar : ¬ DerivesLSR PStar (plus BStar) := by
  intro hd
  have hR := presents_canon (fun _ => True) false
  have hA : ∀ r, 1 ≤ r → r ≤ 3 → (fun _ => True) r := fun _ _ _ => trivial
  let S : Set O := {γ | HasPatCoverTop (canon (fun _ => True) false) BStar γ}
  have hne : S.Nonempty := BStar_realizable
  let γ₀ : O := sInf S
  have hγ₀_mem : HasPatCoverTop (canon (fun _ => True) false) BStar γ₀ := csInf_mem hne
  have hP_top : HasPatCoverTop (canon (fun _ => True) false) PStar γ₀ :=
    (hasPatCoverTop_PStar_iff_BStar hR hA γ₀).2 hγ₀_mem
  have hP_le : HasPatCoverLe (canon (fun _ => True) false) PStar γ₀ := by
    obtain ⟨f, hm, ht, hr⟩ := hP_top; exact ⟨f, hm, ht.le, hr⟩
  obtain ⟨g, hg_mono, hg_le, hg_rel⟩ := derivesLSR_sound hR hA hd hP_le
  have hB_lt : HasPatCoverTop (canon (fun _ => True) false) BStar (g (Fin.castSucc BStar.top)) := by
    refine ⟨fun i => g i.castSucc, fun _ _ h => hg_mono h, rfl, fun i j hij hm1 => ?_⟩
    have hrel' := hg_rel i.castSucc j.castSucc hij (by simpa [plus] using hm1)
    simpa [plus] using hrel'
  have hlt : g (Fin.castSucc BStar.top) < γ₀ :=
    (hg_mono (Fin.castSucc_lt_last BStar.top)).trans_le hg_le
  exact not_lt.mpr (csInf_le (OrderBot.bddBelow S) hB_lt) hlt

end LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete

#print axioms LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete.limit_source_reflection_param
#print axioms LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete.LSRData.isClosure_LSR1
#print axioms LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete.derivesLSR_iff_covered
#print axioms LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete.derivesLSR_sound
#print axioms LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete.hasPatCoverTop_PStar_iff_BStar
#print axioms LogicUnity.CrossRepo.GeminiPatOrdLSRIncomplete.PStar_not_derivesLSR_plus_BStar
