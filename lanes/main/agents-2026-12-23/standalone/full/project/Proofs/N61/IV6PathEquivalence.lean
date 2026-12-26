-- Origin: logic-lineages, module Proofs.N61.IV6PathEquivalence; 37 of 66 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.IV6CertifiedRank

/-! # IV6PathEquivalence

2 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`certificate_in_level`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

theorem certificate_truncate {R : Rows} (hR : presents (· ≤ 1) true R)
    {n : ℕ} {b : Ord} {f : ℕ → Ord} (h : EpsilonCertificate R (n+1) b f) :
    ∃ g, g 0=f 0 ∧ EpsilonCertificate R n b g := by
  let g (i : ℕ) := if i=n+1 then f n + f n else f i
  have endE := certificate_end_epsilon hR (by omega) h
  have hLast := h.2.1 n (by omega)
  have hE := veblenPower_epsilon (rowOne_to_epsilon_veblen_power hR le_rfl hLast.1 endE hLast.2)
  have hP : IsPrincipal (· + ·) (f (n+1)) := endE ▸ isPrincipal_add_omega0_opow _
  have hD := (hP hLast.1 hLast.1).trans (h.1 (n+1) (by omega))
  have hEq (i : ℕ) (hi : i≤n) : g i=f i := if_neg (by omega)
  refine ⟨g,hEq 0 (by omega),fun i hi => ?_,fun i hi => ?_,?_,?_⟩
  · by_cases he : i=n+1
    · subst i; simpa only [g,if_pos rfl] using hD
    · simpa only [g,if_neg he] using h.1 i (by omega)
  · rw [hEq i hi.le,hEq (i+1) (by omega)]
    exact h.2.1 i (by omega)
  · rw [hEq n le_rfl,show g (n+1)=f n+f n from if_pos rfl]
  · rw [hEq n le_rfl, show g (n+1)=f n+f n from if_pos rfl]
    exact (rowOne_double_iff hR (epsilon_pos hE)).mpr hE

theorem certificate_in_level {R : Rows} (hR : presents (· ≤ 1) true R) :
    ∀ n {b : Ord} {f : ℕ → Ord}, 0<f 0 → EpsilonCertificate R n b f → f 0∈level R n := by
  intro n
  induction n with
  | zero =>
    intro b f h0 hF
    exact (rowOne_double_iff hR h0).mp (hF.2.2.1.symm ▸ hF.2.2.2)
  | succ n ih =>
    intro b f h0 hF
    obtain ⟨g,hG,hCert⟩ := certificate_truncate hR hF
    have ha : f 0∈level R n := hG ▸ ih (hG.symm ▸ h0) hCert
    have hFirst := hF.2.1 0 (by omega)
    have hTail := ih (h0.trans hFirst.1) (certificate_tail hF)
    let X := level R n ∩ Set.Ioi (f 0)
    have hX : X.Nonempty := ⟨f 1,hTail,hFirst.1⟩
    obtain ⟨e,he,hm⟩ := wellFounded_lt.has_min X hX
    have hMin : IsLeast X e := ⟨he,fun y hy => not_lt.mp (hm y hy)⟩
    exact ⟨ha,e,hMin,rowOne_between hR le_rfl he.2.le (hMin.2 ⟨hTail,hFirst.1⟩) hFirst.2⟩

end Proofs.N61
