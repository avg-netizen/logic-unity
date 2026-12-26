-- Origin: logic-lineages-papers, module R1Calculator.SemanticBasics; 34 of 159 lines, cut by cut.py.
-- Author: no record of the author.
import R1Calculator.Semantics

/-! # SemanticBasics

8 of the 17 declarations of the library file are kept. Used by other files, or end theorems, in the namespace R1Calculator.PureR1:
`R1_le`, `R1_refl`, `R1_trans`, `R1_between`.
-/

noncomputable section

namespace R1Calculator.PureR1

theorem sigma1Truth_mono {R : Ordinal.{0} → Ordinal.{0} → Prop}
    {α β : Ordinal.{0}} (hαβ : α ≤ β)
    {p m : Nat} {φ : Matrix (p + m)} {v : Fin p → Ordinal.{0}} :
    sigma1Truth R α p m φ v → sigma1Truth R β p m φ v := by
  rintro ⟨w, hw, hφ⟩
  exact ⟨w, tupleBelow_mono hαβ hw, hφ⟩

theorem sigma1Elementary_trans {R : Ordinal.{0} → Ordinal.{0} → Prop}
    {α β γ : Ordinal.{0}} (hαβ : α ≤ β)
    (hab : Sigma1Elementary R α β) (hbc : Sigma1Elementary R β γ) :
    Sigma1Elementary R α γ := by
  intro p m φ v hv
  exact (hab p m φ v hv).trans (hbc p m φ v (tupleBelow_mono hαβ hv))

theorem sigma1Elementary_between {R : Ordinal.{0} → Ordinal.{0} → Prop}
    {α β γ : Ordinal.{0}} (hab : Sigma1Elementary R α β)
    (hac : α ≤ γ) (hcb : γ ≤ β) : Sigma1Elementary R α γ := by
  intro p m φ v hv
  constructor
  · exact sigma1Truth_mono hac
  · intro hγ
    exact (hab p m φ v hv).mpr (sigma1Truth_mono hcb hγ)

theorem R1_le {α β : Ordinal.{0}} (h : R1 α β) : α ≤ β :=
  ((R1_iff_global α β).mp h).1

theorem R1_elementary {α β : Ordinal.{0}} (h : R1 α β) :
    Sigma1Elementary R1 α β := ((R1_iff_global α β).mp h).2

theorem R1_refl (α : Ordinal.{0}) : R1 α α :=
  (R1_iff_global α α).mpr ⟨le_rfl, sigma1Elementary_refl R1 α⟩

theorem R1_trans {α β γ : Ordinal.{0}} (hab : R1 α β) (hbc : R1 β γ) : R1 α γ :=
  (R1_iff_global α γ).mpr ⟨le_trans (R1_le hab) (R1_le hbc),
    sigma1Elementary_trans (R1_le hab) (R1_elementary hab) (R1_elementary hbc)⟩

/-- Initial segments of an R1 interval are R1 intervals (Carlson Lemma 2.1(2)). -/
theorem R1_between {α β γ : Ordinal.{0}} (hab : R1 α β)
    (hac : α ≤ γ) (hcb : γ ≤ β) : R1 α γ :=
  (R1_iff_global α γ).mpr ⟨hac,
    sigma1Elementary_between (R1_elementary hab) hac hcb⟩

end R1Calculator.PureR1

end
