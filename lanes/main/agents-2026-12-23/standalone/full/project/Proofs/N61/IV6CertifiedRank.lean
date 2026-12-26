-- Origin: logic-lineages, module Proofs.N61.IV6CertifiedRank; 52 of 122 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.EpsilonCertificates
import Proofs.N61.RespectContinuity

/-! # IV6CertifiedRank

5 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`veblenPower_epsilon`, `certificate_cofinal`, `level_epsilon`, `level_has_certificate`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

theorem veblenPower_epsilon {a : Ord} (h : a ∈ Set.range (veblen PureCut)) :
    ω^a=a := by
  have hP : 0 < PureCut := opow_pos _ omega0_pos
  simpa only [veblen_zero_apply] using (mem_range_veblen hP.ne').mp h 0 hP

theorem certificate_reflect_start {R : Rows} (hR : presents (· ≤ 1) true R)
    {n : ℕ} {a b p : Ord} {f : ℕ → Ord} (hp : p<a) (hR₁ : R 1 a b)
    (h : EpsilonCertificate R n b f) (hf : p<f 0) :
    ∃ g, p<g 0 ∧ EpsilonCertificate R n a g := by
  have hs := (certificate_sigma (R := R) (A := (· ≤ 1)) le_rfl n b p).mpr ⟨f,hf,h⟩
  have hRep := presented_row_formula hR le_rfl hR₁ [n+2] (by simp) 1 (.neg (epsilonMatrix n))
    (epsilonMatrix_scope n) (fun _ => p) (fun _ _ => hp)
  exact (certificate_sigma (A := (· ≤ 1)) le_rfl n a p).mp (hRep.mpr hs)

theorem certificate_cofinal {R : Rows} (hR : presents (· ≤ 1) true R) :
    ∀ n {b : Ord} {f : ℕ → Ord}, EpsilonCertificate R (n+1) b f →
      ∀ p < f 0, ∃ g : ℕ → Ord, p<g 0 ∧ EpsilonCertificate R n (f 0) g := by
  intro n
  induction n with
  | zero =>
    intro b f h p hp
    have hA := h.2.1 0 (by omega)
    have he := veblenPower_epsilon (certificate_start_veblen hR h)
    have hB := certificate_end_epsilon hR (by omega) h
    have hP : IsPrincipal (· + ·) (f 1) := hB ▸ isPrincipal_add_omega0_opow (f 1)
    obtain ⟨g,hg,hG⟩ := zero_certificate hR he (hP hA.1 hA.1)
    exact certificate_reflect_start hR hp hA.2 hG (hg.symm ▸ hp)
  | succ n ih =>
    intro b f h p hp
    have hA := h.2.1 0 (by omega)
    obtain ⟨f',hf',hF⟩ := ih (certificate_tail h) (f 0) hA.1
    have hY : f' 0 < f 1 := certificate_start_lt hF
    have hr := rowOne_between hR le_rfl hf'.le hY.le hA.2
    have hCert := certificate_prepend hA.1 hf' hr hF
    exact certificate_reflect_start hR hp hA.2 hCert hp

theorem level_epsilon {R : Rows} : ∀ n {a : Ord}, a ∈ level R n → ω^a=a
  | 0, _, h => h
  | n+1, _, h => level_epsilon n h.1

theorem level_has_certificate {R : Rows} (hR : presents (· ≤ 1) true R) :
    ∀ n {a : Ord}, a ∈ level R n → ∃ b f, f 0=a ∧ EpsilonCertificate R n b f := by
  intro n
  induction n with
  | zero =>
    intro a h
    obtain ⟨f,h0,hF⟩ := zero_certificate hR (level_epsilon 0 h) (Order.lt_succ (a+a))
    exact ⟨_,f,h0,hF⟩
  | succ n ih =>
    intro a h
    obtain ⟨_,d,hD,hR'⟩ := h
    obtain ⟨b,f,hf,hF⟩ := ih hD.1.1
    have hd : a < d := hD.1.2
    have hL : a < f 0 := hf.symm ▸ hd
    exact ⟨b,prependPoint a f,rfl,certificate_prepend
      (hL.trans (certificate_start_lt hF)) hL (hf.symm ▸ hR') hF⟩

end Proofs.N61
