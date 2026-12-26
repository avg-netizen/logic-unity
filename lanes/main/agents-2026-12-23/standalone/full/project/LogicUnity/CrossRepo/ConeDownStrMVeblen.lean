-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeDownStrMVeblen; 112 of 1109 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.ConeBuchholzNCardinal
import LogicUnity.CrossRepo.O13Gain2Caps

/-! # ConeDownStrMVeblen

9 of the 40 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeDownStrMVeblen:
`phiStep`, `phiStep_gt`, `phiStep_one_eq_nfp_opow`, `phiStep_E`.
-/

namespace LogicUnity.CrossRepo.ConeDownStrMVeblen

open Ordinal

open Cardinal

open O6Gain2 (E ep plus pow big)

open O13Gain2 (bill)

open LogicUnity.CrossRepo.ConeBuchholzNCardinal

section StrMFixedPointAlgebra

/-- Iterated next-fixed-point hierarchy on ordinals:
`phiStep 0 α = bill α α = α + ω ^ α`,
`phiStep (n + 1) α = Ordinal.nfp (phiStep n) (α + 1)`.
Thus `phiStep 1 α = ε_{α + 1}`, `phiStep 2 α = ε_{α + ω}`, ..., `phiStep (n + 1) α = ε_{α + ω^n}`
for `α ≥ ω`. -/
noncomputable def phiStep : ℕ → O → O
  | 0, α => bill α α
  | n + 1, α => Ordinal.nfp (phiStep n) (α + 1)

private theorem iterate_le_nfp_aux (f : O → O) (a : O) (n : ℕ) :
    f^[n] a ≤ Ordinal.nfp f a :=
  Ordinal.nfp_le_iff.mp le_rfl n

private theorem lt_nfp_exists_aux {f : O → O} {a x : O} (hx : x < Ordinal.nfp f a) :
    ∃ n : ℕ, x < f^[n] a := by
  by_contra! h
  exact hx.not_ge (Ordinal.nfp_le h)

private theorem isSuccLimit_nfp_aux {f : O → O} {a : O} (hf_gt : ∀ x, x < f x) :
    Order.IsSuccLimit (Ordinal.nfp f a) := by
  have hpos : (0 : O) < Ordinal.nfp f a :=
    (zero_le (a := a)).trans_lt ((hf_gt a).trans_le (iterate_le_nfp_aux f a 1))
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_of_lt hpos, fun b hb => ?_⟩
  obtain ⟨m, hm⟩ := lt_nfp_exists_aux hb.lt
  have hlt : f^[m] a < f^[m + 1] a := by
    rw [Function.iterate_succ_apply']
    exact hf_gt _
  exact hb.2 hm (hlt.trans_le (iterate_le_nfp_aux f a (m + 1)))

theorem phiStep_gt (n : ℕ) (α : O) : α < phiStep n α := by
  induction n generalizing α with
  | zero =>
    exact lt_add_of_pos_right α (opow_pos α omega0_pos)
  | succ n _ =>
    exact (lt_add_one α).trans_le (iterate_le_nfp_aux (phiStep n) (α + 1) 0)

private theorem succ_lt_opow_succ (b : O) : b + 1 < ω ^ (b + 1) := by
  have h1 : b + 1 ≤ ω ^ b + ω ^ b :=
    add_le_add (right_le_opow b one_lt_omega0) (Order.one_le_iff_pos.mpr (opow_pos b omega0_pos))
  have h2 : ω ^ b + ω ^ b = ω ^ b * (2 : O) := by
    rw [← mul_one (ω ^ b), ← mul_add, one_add_one_eq_two]
    simp
  have h3 : ω ^ b * (2 : O) < ω ^ b * ω :=
    (isNormal_mul_right (opow_pos b omega0_pos)).strictMono (Ordinal.natCast_lt_omega0 2)
  rw [opow_add_one]
  exact h1.trans_lt (h2 ▸ h3)

private theorem E_nfp_opow (α : O) : E (Ordinal.nfp (fun x : O => ω ^ x) (α + 1)) := by
  have hlim : Order.IsSuccLimit (Ordinal.nfp (fun x : O => ω ^ x) (α + 1)) := by
    have hpos : (0 : O) < Ordinal.nfp (fun x : O => ω ^ x) (α + 1) :=
      (zero_lt_one.trans_le le_add_self).trans_le (iterate_le_nfp_aux (fun x : O => ω ^ x) (α + 1) 0)
    rw [Order.isSuccLimit_iff]
    refine ⟨not_isMin_of_lt hpos, fun b hb => ?_⟩
    obtain ⟨m, hm⟩ := lt_nfp_exists_aux hb.lt
    have h1 : b + 1 ≤ (fun x : O => ω ^ x)^[m] (α + 1) := Order.add_one_le_of_lt hm
    have h2 : ω ^ (b + 1) ≤ (fun x : O => ω ^ x)^[m + 1] (α + 1) := by
      rw [Function.iterate_succ_apply']
      exact (isNormal_opow one_lt_omega0).monotone h1
    exact hb.2 (lt_add_one b) (((succ_lt_opow_succ b).trans_le h2).trans_le
      (iterate_le_nfp_aux (fun x : O => ω ^ x) (α + 1) (m + 1)))
  rw [O6Gain2.E]
  apply le_antisymm
  · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
    apply Ordinal.iSup_le
    intro ⟨x, hx⟩
    obtain ⟨m, hm⟩ := lt_nfp_exists_aux hx
    have hpow : ω ^ x ≤ (fun y : O => ω ^ y)^[m + 1] (α + 1) := by
      rw [Function.iterate_succ_apply']
      exact (isNormal_opow one_lt_omega0).monotone hm.le
    exact hpow.trans (iterate_le_nfp_aux (fun y : O => ω ^ y) (α + 1) (m + 1))
  · exact right_le_opow _ one_lt_omega0

theorem phiStep_one_eq_nfp_opow (α : O) :
    phiStep 1 α = Ordinal.nfp (fun x : O => ω ^ x) (α + 1) := by
  apply le_antisymm
  · apply Ordinal.nfp_le
    intro j
    have he : E (Ordinal.nfp (fun x : O => ω ^ x) (α + 1)) := E_nfp_opow α
    have hlt : ∀ m : ℕ, (phiStep 0)^[m] (α + 1) < Ordinal.nfp (fun x : O => ω ^ x) (α + 1) := by
      intro m
      induction m with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        exact (succ_lt_opow_succ α).trans_le (iterate_le_nfp_aux (fun x : O => ω ^ x) (α + 1) 1)
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        exact plus he ihm (pow he ihm)
    exact (hlt j).le
  · apply Ordinal.nfp_le
    intro j
    have hle : (fun x : O => ω ^ x)^[j] (α + 1) ≤ (phiStep 0)^[j] (α + 1) := by
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ((isNormal_opow one_lt_omega0).monotone ih).trans le_add_self
    exact hle.trans (iterate_le_nfp_aux (phiStep 0) (α + 1) j)

theorem phiStep_E (n : ℕ) (α : O) : E (phiStep (n + 1) α) := by
  induction n generalizing α with
  | zero =>
    rw [phiStep_one_eq_nfp_opow]
    exact E_nfp_opow α
  | succ n ih =>
    have hlim : Order.IsSuccLimit (phiStep (n + 2) α) :=
      isSuccLimit_nfp_aux (phiStep_gt (n + 1))
    rw [O6Gain2.E]
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
      apply Ordinal.iSup_le
      intro ⟨x, hx⟩
      obtain ⟨m, hm⟩ := lt_nfp_exists_aux (f := phiStep (n + 1)) (a := α + 1) hx
      have hm1 : E ((phiStep (n + 1))^[m + 1] (α + 1)) := by
        rw [Function.iterate_succ_apply']
        exact ih _
      have hxm1 : x < (phiStep (n + 1))^[m + 1] (α + 1) :=
        hm.trans (by rw [Function.iterate_succ_apply']; exact phiStep_gt (n + 1) _)
      exact (pow hm1 hxm1).le.trans (iterate_le_nfp_aux (phiStep (n + 1)) (α + 1) (m + 1))
    · exact right_le_opow _ one_lt_omega0

end StrMFixedPointAlgebra

end LogicUnity.CrossRepo.ConeDownStrMVeblen
