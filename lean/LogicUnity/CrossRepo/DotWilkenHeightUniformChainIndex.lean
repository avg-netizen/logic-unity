import LogicUnity.CrossRepo.HeightChainReachUpsilon
import LogicUnity.CrossRepo.HeightCoreThetaDichotomy
import LogicUnity.CrossRepo.DotWilkenHeightChainGrid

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

theorem towerID_lt_W (n : ℕ) : towerID n<oneInf stdΩ :=
  (towerID_eq_thetaSup n).trans_lt (HeightCoreThetaDichotomy.thetaSup_lt_oneInf n)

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

theorem iSup_nativeChainRoots {R : Rows} (hR : presents (·≤2) false R) :
    (⨆ n, kappaVal R (nativeChainIndex n))=coreBound := by
  apply le_antisymm (Ordinal.iSup_le fun n=>(kappaVal_lt_coreBound hR (nativeChainIndex_lt_A n)).le)
  rw [HeightChainReachUpsilon.coreBound_eq_iSup_chainValue]
  apply Ordinal.iSup_le
  intro n
  have I : nativeChainIndex n<nativeChainIndex (n+1) := by
    apply (valueIndex_lt_iff _ _).2
    exact HeightChainReachUpsilon.chainValue_lt_succ n
  have L := lhVal_lt_kappaVal_of_lt hR I (nativeChainIndex_lt_A (n+1))
  have E : lhVal (nativeChainIndex n)=chainValue (n+2) := lhVal_valueIndex _
  exact ((E.symm.trans_lt L).trans_le (Ordinal.le_iSup (fun n=>kappaVal R (nativeChainIndex n)) (n+1))).le

/-- Two cofinal inequalities on the *same* canonical finite-chain family
are necessary and sufficient for both roadmap height equalities. They do
not require computing any intermediate tracking chain. -/
theorem height_and_answer_iff_two_chain_comparisons :
    (coreBound=oneInf stdΩ ∧ A=coreBound) ↔
      (∀ n, ∃ m, towerID n≤nativeChainIndex m) ∧
      (∀ n, ∃ m, chainValue (n+2)<towerID m) := by
  constructor
  · rintro ⟨CW,AC⟩
    constructor
    · intro n
      have H := towerID_lt_W n
      rw [←CW,←AC,←iSup_nativeChainIndex] at H
      obtain ⟨m,mH⟩ := Ordinal.lt_iSup_iff.1 H
      exact ⟨m,mH.le⟩
    · intro n
      have H := RnKappaIndex.canonical_lt_coreBound (chainCanon (N:=n+2) (by omega))
      rw [CW,←iSup_towerID] at H
      exact Ordinal.lt_iSup_iff.1 H
  · rintro ⟨D,U⟩
    have WA : oneInf stdΩ≤A := by
      rw [←iSup_towerID]
      apply Ordinal.iSup_le
      intro n
      obtain ⟨m,M⟩ := D n
      exact M.trans (nativeChainIndex_lt_A m).le
    have CW : coreBound≤oneInf stdΩ := by
      rw [HeightChainReachUpsilon.coreBound_eq_iSup_chainValue]
      apply Ordinal.iSup_le
      intro n
      obtain ⟨m,M⟩ := U n
      exact M.le.trans (towerID_lt_W m).le
    have AC := RnAnswerCoreReduction.answer_le_coreBound
    exact ⟨CW.antisymm (WA.trans AC),AC.antisymm (CW.trans WA)⟩

/-- The source's root calibration settles HEIGHT alone. The additional
native index calibration is what turns it into a proof of A=C. -/
theorem both_equalities_of_root_and_index_calibration {R : Rows}
    (hR : presents (·≤2) false R)
    (root : ∀ n, kappaVal R (nativeChainIndex n)=towerID n)
    (index : ∀ n, nativeChainIndex n=towerID n) :
    coreBound=oneInf stdΩ ∧ A=coreBound := by
  have H : coreBound=oneInf stdΩ := by
    rw [←iSup_nativeChainRoots hR,←iSup_towerID]
    simp only [root]
  have E : A=oneInf stdΩ := by
    rw [←iSup_nativeChainIndex,←iSup_towerID]
    simp only [index]
  exact ⟨H,E.trans H.symm⟩

#print axioms iSup_nativeChainIndex
#print axioms iSup_nativeChainRoots
#print axioms height_and_answer_iff_two_chain_comparisons
#print axioms both_equalities_of_root_and_index_calibration
end LogicUnity.CrossRepo.DotWilkenHeight
