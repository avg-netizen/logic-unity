-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021MuNormal; 8 of 127 lines, cut by cut.py.
-- Author: Astra 6.3 medium (note A-R1116, which presents the file).
import LogicUnity.CrossRepo.Wilken2021Chi
import LogicUnity.CrossRepo.Wilken2021Iota
import LogicUnity.CrossRepo.Wilken2021Upsilon

/-! # Wilken2021MuNormal

3 of the 16 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`muOp`, `muBase`, `muOp_eq`.
-/

open Ordinal

namespace LogicUnity.CrossRepo.Wilken2021

noncomputable section

variable {Ω A : ℕ → Ordinal.{0}} {α x y : Ordinal.{0}}

noncomputable def muOp (Ω A : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} :=
  let q := argD Ω α / Ω 1
  let x := iotaT Ω A (limPart q)
  ω ^ (x + ↑(chi A x) + q % ω)

def muBase (τ α : Ordinal.{0}) := muOp (baseΩ τ) (baseΩ α) α

variable (L : Ladder Ω) (M : Ladder A)

include L in
theorem muOp_eq {k : ℕ} (hx : ω ∣ x) (h : argD Ω α = Ω 1 * (x + ↑k)) :
    muOp Ω A α = ω ^ (iotaT Ω A x + ↑(chi A (iotaT Ω A x)) + ↑k) := by
  simp only [muOp,h,Ordinal.mul_div_cancel _ (L.pos 1).ne',(split_lim_nat k hx).1,(split_lim_nat k hx).2]

end

end LogicUnity.CrossRepo.Wilken2021
