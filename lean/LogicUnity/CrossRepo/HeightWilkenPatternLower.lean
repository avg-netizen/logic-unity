import LogicUnity.CrossRepo.DotWilkenHeightUniformChainIndex
import LogicUnity.CrossRepo.HeightWilkenPatternRank

namespace LogicUnity.CrossRepo.HeightWilkenPattern

open Ordinal Wilken2021 ConeWilkenCompare
open DotBuchholzWilken (Principal sumL_lt_of head_le_sumL)
open scoped Ordinal

variable {F : Frame} {N i j k n m : ℕ} {x y b : O}
variable {t s r a z : Trace} {xs ys : List Letter}
open OriginalProblems.Patterns
open RnSigmaBackAndForth (FinIso)
variable {R : Rows} {A B : ℕ → O} {u v c d e : O}

open RnKappaIndex (root laws root_mem root_le canonical_lt_coreBound)
open RnIndexOmegaOmega (idxBelow idxBelow_mono idxBelow_eq_root idxBelow_le_val
  idxBelow_pos_of_pos idxBelow_lt_of_lt_root idxBelow_eq_valueIndex)
open Alexander313.Carlson (coreBound)
open RnChainVeblenCube (chainCanon chainValue)
open DotWilkenHeight (StrictTwoChain nativeChainFirst nativeChainLast nativeChainFirst_lt_last
  nativeChain_at_canonical_top nativeChainIndex towerID towerID_eq_thetaSup iSup_nativeChainIndex)

/-!
# Wilken's finite levels are bounded by the native chain indices

The source bound applies to every strict row-two chain with N+1
points. Applying the index bound at a canonical realization gives
the individual inequalities on the original tower and chain families.
-/

def extendChain (f : Fin (N+1) → O) (k : ℕ) : O :=
  if h : k < N+1 then f ⟨k,h⟩ else 0

theorem anchored_of_chain {f : Fin (N+1) → O} (hf : StrictTwoChain R f) :
    Anchored R (extendChain f) N := by
  intro j hj k kj
  have jn : j < N+1 := Nat.lt_succ_of_le hj
  have kn := kj.trans jn
  rw [extendChain, extendChain, dif_pos kn, dif_pos jn]
  have q : (⟨k,kn⟩ : Fin (N+1)) < ⟨j,jn⟩ := kj
  exact ⟨hf.1 q, hf.2 _ _ q.le⟩

theorem thetaSup_le_first (hR : presents (· ≤ 2) false R) (F : Frame)
    {f : Fin (n+2) → O} (hf : StrictTwoChain R f) :
    thetaSup F.Ω (n+1) 0 ≤ f nativeChainFirst :=
  (anchored_of_chain hf).lower hR F (Nat.zero_lt_succ n)

theorem thetaSup_le_first_idx (hR : presents (· ≤ 2) false R) (F : Frame)
    {f : Fin (n+2) → O} (hf : StrictTwoChain R f) (hc : f nativeChainFirst < coreBound) :
    thetaSup F.Ω (n+1) 0 ≤ idxBelow (f nativeChainFirst) :=
  (anchored_of_chain hf).lower_idx hR F (Nat.zero_lt_succ n) hc

theorem calibrated (F : Frame) (n : ℕ) :
    thetaSup F.Ω (n+1) 0 ≤ nativeChainIndex n ∧ thetaSup F.Ω (n+1) 0 < chainValue (n+2) := by
  obtain ⟨f, hf, last⟩ := nativeChain_at_canonical_top RnWilken313.presents_rows n
  have h := (hf.1 (nativeChainFirst_lt_last n)).trans_eq last
  have hc := h.trans (canonical_lt_coreBound (chainCanon (N := n+2) (by omega)))
  have idx := thetaSup_le_first_idx RnWilken313.presents_rows F hf hc
  refine ⟨?_, (thetaSup_le_first RnWilken313.presents_rows F hf).trans_lt h⟩
  rw [nativeChainIndex, ← idxBelow_eq_valueIndex]
  exact idx.trans (idxBelow_mono h.le)

theorem thetaSup_le_nativeChainIndex {Ω : ℕ → O} (L : Ladder Ω) (base : Ω 0 = 1) (n : ℕ) :
    thetaSup Ω (n+1) 0 ≤ nativeChainIndex n := (calibrated ⟨Ω, L, base⟩ n).1

theorem thetaSup_lt_chainValue {Ω : ℕ → O} (L : Ladder Ω) (base : Ω 0 = 1) (n : ℕ) :
    thetaSup Ω (n+1) 0 < chainValue (n+2) := (calibrated ⟨Ω, L, base⟩ n).2

theorem towerID_le_nativeChainIndex (n : ℕ) : towerID n ≤ nativeChainIndex n := by
  rw [towerID_eq_thetaSup]
  exact thetaSup_le_nativeChainIndex stdLadder stdΩ_zero n

theorem towerID_lt_chainValue (n : ℕ) : towerID n < chainValue (n+2) := by
  rw [towerID_eq_thetaSup]
  exact thetaSup_lt_chainValue stdLadder stdΩ_zero n

theorem oneInf_le_answer {Ω : ℕ → O} (L : Ladder Ω) (base : Ω 0 = 1) :
    oneInf Ω ≤ DotAnswerCoreWall.A := by
  rw [← iSup_nativeChainIndex]
  exact Ordinal.iSup_le fun n =>
    (thetaSup_le_nativeChainIndex L base n).trans (Ordinal.le_iSup _ n)

theorem oneInf_le_coreBound {Ω : ℕ → O} (L : Ladder Ω) (base : Ω 0 = 1) :
    oneInf Ω ≤ coreBound :=
  Ordinal.iSup_le fun n => (thetaSup_lt_chainValue L base n).le.trans
    (canonical_lt_coreBound (chainCanon (N := n+2) (by omega))).le

theorem W_le_A : oneInf stdΩ ≤ DotAnswerCoreWall.A :=
  oneInf_le_answer stdLadder stdΩ_zero

theorem W_le_C : oneInf stdΩ ≤ coreBound :=
  oneInf_le_coreBound stdLadder stdΩ_zero

end LogicUnity.CrossRepo.HeightWilkenPattern

#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.thetaSup_le_first
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.thetaSup_le_first_idx
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.calibrated
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.thetaSup_le_nativeChainIndex
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.thetaSup_lt_chainValue
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.towerID_le_nativeChainIndex
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.towerID_lt_chainValue
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.oneInf_le_answer
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.oneInf_le_coreBound
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.W_le_A
#print axioms LogicUnity.CrossRepo.HeightWilkenPattern.W_le_C

