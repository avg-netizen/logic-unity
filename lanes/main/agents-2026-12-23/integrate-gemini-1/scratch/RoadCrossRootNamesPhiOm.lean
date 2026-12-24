import LogicUnity.CrossRepo.GeminiCrossRootEpsLevel
import LogicUnity.CrossRepo.RoadCrossRootNamesCtoAWide

/-!
# CROSS-ROOT: the table below φ(ω,0) and the class `OrdA`

Rests on `GeminiCrossRootEpsLevel` (by Gemini; statements read by us, N:integrate-gemini-1) and on our `namesA_of_namesC`.
* **`namesA_of_phiOm_gap`**: `NamesA` from a computable table with allowed entries for the epsilon numbers from φ(ω,0) on and below C.
  This is a hypothesis; no such table is known here.
* `zetaOm_lt_phiOm`: ζ_ω < φ(ω,0), so this asks for less than `namesA_of_zetaOm_gap`. `phiOm_mem_gap`: φ(ω,0) is itself an epsilon number
  below C, so the gap that is left is not empty.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.CtoA
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Open
open Alexander313.Carlson (coreBound)
open GeminiCrossRootFreeBaseVeblen (fVeb fVeb_fix fVeb_normal)
open scoped Ordinal
local notation "εF" => (fun a : Ordinal.{0} => ε_ a)
local notation "Vph" => GeminiCrossRootFreeBaseVeblen.phiOmega

theorem zetaOm_lt_phiOm : deriv εF ω < Vph := by
  have h : fVeb 1 ω < fVeb 2 0 := by
    rw [← fVeb_fix 1 0]
    refine (fVeb_normal 1).strictMono ?_
    obtain ⟨b,e⟩ := GeminiCrossRootFreeBaseVeblen.fVeb_is_eps 2 0
    rw [e]; exact omega0_lt_epsilon b
  exact h.trans_le (Ordinal.le_iSup (fun k => fVeb k 0) 2)

theorem phiOm_mem_gap : (∃ a, Vph = ε_ a) ∧ Vph < coreBound := by
  refine ⟨⟨Vph,le_antisymm (fVeb_normal 0).strictMono.le_apply ?_⟩,GeminiCrossRootFreeBaseVeblen.phi_omega_lt_coreBound⟩
  change fVeb 0 (⨆ k, fVeb k 0) ≤ _
  rw [(fVeb_normal 0).map_iSup (Ordinal.bddAbove_of_small)]
  refine Ordinal.iSup_le fun k => ((fVeb_normal 0).strictMono.monotone (GeminiCrossRootFreeBaseVeblen.fVeb_zero_lt_succ k).le).trans ?_
  exact (GeminiCrossRootFreeBaseVeblen.fVeb_eps_fix k 0).trans_le (Ordinal.le_iSup (fun k => fVeb k 0) (k+1))

theorem namesA_of_phiOm_gap (h : ∃ B : ℕ → Pat, Computable B ∧ Compose.AtomsOk epsStep B ∧
    ∀ a, Vph ≤ ε_ a → ε_ a < coreBound → ∃ k, Block (B k) (ε_ a)) : NamesA :=
  namesA_of_namesC (GeminiCrossRootEpsLevel.namesC_of_phiOm_gap h)

end LogicUnity.CrossRepo.RoadCrossRoot.CtoA

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.CtoA.zetaOm_lt_phiOm
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.CtoA.phiOm_mem_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.CtoA.namesA_of_phiOm_gap
