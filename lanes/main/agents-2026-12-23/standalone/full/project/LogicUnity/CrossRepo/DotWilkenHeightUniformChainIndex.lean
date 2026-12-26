-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightUniformChainIndex; 19 of 107 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallChart
import LogicUnity.CrossRepo.HeightChainReachUpsilon
import LogicUnity.CrossRepo.Wilken2021EndExt
import LogicUnity.CrossRepo.Wilken2021R2Bridge

/-! # DotWilkenHeightUniformChainIndex

6 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`towerID`, `nativeChainIndex`, `towerID_eq_thetaSup`, `iSup_towerID`, `nativeChainIndex_lt_A`,
`iSup_nativeChainIndex`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns Wilken2021

open scoped Ordinal

open DotAnswerCoreWall (O A)

open RnKappaRecursion RnCanonicalValueLimit RnChainVeblenCube

open Alexander313.Carlson (coreBound)

noncomputable def towerID (n : ℕ) : O := bigTheta stdΩ (n+2) 1 0

noncomputable def nativeChainIndex (n : ℕ) : O :=
  valueIndex (chainCanon (N := n+2) (by omega))

theorem towerID_eq_thetaSup (n : ℕ) : towerID n=thetaSup stdΩ (n+1) 0 := by
  exact bigTheta_one_eq stdLadder 0 (by omega)

theorem iSup_towerID : (⨆ n, towerID n)=oneInf stdΩ := by
  unfold oneInf
  simp only [towerID_eq_thetaSup]

theorem nativeChainIndex_lt_A (n : ℕ) : nativeChainIndex n<A := valueIndex_lt_answer _

theorem iSup_nativeChainIndex : (⨆ n, nativeChainIndex n)=A := by
  apply le_antisymm (Ordinal.iSup_le fun n=>(nativeChainIndex_lt_A n).le)
  apply le_of_forall_lt
  intro x ax
  obtain ⟨v,E⟩ := valueIndex_surjective_below ax
  have h := RnKappaIndex.canonical_lt_coreBound v
  rw [HeightChainReachUpsilon.coreBound_eq_iSup_chainValue] at h
  obtain ⟨n,N⟩ := Ordinal.lt_iSup_iff.1 h
  have I := (valueIndex_lt_iff v (chainCanon (N:=n+2) (by omega))).2 N
  exact (E.symm.trans_lt I).trans_le (Ordinal.le_iSup nativeChainIndex n)

end LogicUnity.CrossRepo.DotWilkenHeight
