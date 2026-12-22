import LogicUnity.CrossRepo.DotWilkenLeadingOuterNormalize

namespace LogicUnity.CrossRepo.DotWilkenLeadingInnerMode
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnCarlsonRow2Recurrence RnKappaRecursion
open AnswerCoreFirstChainThreshold
open DotWilkenMixedLeadingGeometry DotWilkenMixedLeadingWidth DotWilkenLeadingOuterBound
open DotWilkenBridgePowerCapBaseChange DotWilkenBridgeEpsilonHullOrdinalOps
noncomputable section
set_option maxHeartbeats 8500000

def innerLen (c : O) : ℕ := if c=0 then 1 else 0
def innerLog (k c : O) : O := logend (if c=0 then k else c)
def innerAdm (k c δ : O) : O := if innerLog k c=0 then 1+δ else δ
def leadingModeExp (a k c δ : O) : O := mixExp a k c+innerAdm k c δ
def leadingMode (a k c δ : O) : O := (ω:O)^leadingModeExp a k c δ
def leadingGridExp (a k c δ : O) : O := mixExp a k c+((innerLen c:O)+1)+δ
def leadingGrid (a k c δ : O) : O := a*leadingGridExp a k c δ
def leadingResid (k c δ : O) : O := widthResid (innerLog k c) (innerAdm k c δ)

theorem widthIndex_formula (p : O) (m : ℕ) (ρ r : O) :
    widthIndex p m ρ r=p+((m:O)+(if 0 < ρ then 1 else 0))+r := by
  rw [widthIndex]
  by_cases B : r < ω
  · rw [if_pos B]
  · rw [if_neg B,add_zero,add_assoc]
    have H : ((m:O)+(if 0 < ρ then 1 else 0)) < ω := by
      split
      · exact Ordinal.isSuccLimit_omega0.add_one_lt (natCast_lt_omega0 m)
      · rw [add_zero]; exact natCast_lt_omega0 m
    have W : ω ≤ r := le_of_not_gt B
    obtain ⟨d,D⟩ := exists_add_of_le W
    have J : ((m:O)+(if 0<ρ then 1 else 0))+(ω+d)=ω+d := by
      rw [←add_assoc,isPrincipal_add_omega0.add_eq_right H]
    rw [D,J]

theorem widthIndex_strict (p : O) (m : ℕ) (ρ : O) : StrictMono (widthIndex p m ρ) := by
  intro r s H
  rw [widthIndex_formula,widthIndex_formula]
  exact (add_lt_add_iff_left _).2 H

theorem grid_formula (a k c δ : O) :
    widthIndex (mixExp a k c) (innerLen c) (innerLog k c) (innerAdm k c δ)=leadingGridExp a k c δ := by
  rw [widthIndex_formula,innerAdm,leadingGridExp]
  rcases eq_zero_or_pos (innerLog k c) with Z|P
  · simp [Z,add_assoc]
  · rw [if_neg P.ne',if_pos P]

theorem innerAdm_lt {a k c δ : O} (E : IsEps a) (D : δ < a) : innerAdm k c δ < a := by
  unfold innerAdm
  split
  · exact (principal_of_eps E) (one_lt_of_eps E) D
  · exact D

theorem leadingResid_lt {a k c δ : O} (E : IsEps a) (K : k < a) (C : c < a) (D : δ < a) :
    leadingResid k c δ < a := by
  unfold leadingResid widthResid
  split
  · unfold innerLog
    split
    · exact (Wilken2021.logend_le_self _).trans_lt K
    · exact (Wilken2021.logend_le_self _).trans_lt C
  · exact (Wilken2021.logend_le_self _).trans_lt (innerAdm_lt E D)

theorem leadingMode_strict (a k c : O) : StrictMono (leadingMode a k c) := by
  intro δ ζ H
  apply (isNormal_opow one_lt_omega0).strictMono
  apply (add_lt_add_iff_left _).2
  unfold innerAdm
  split
  · exact (add_lt_add_iff_left _).2 H
  · exact H

theorem leadingMode_next {a k c : O} (E : IsEps a) {δ : O} (D : δ < a) :
    leadingMode a k c δ < (ω:O)^mixExp a k (c+1) := by
  apply (isNormal_opow one_lt_omega0).strictMono
  change mixExp a k c+innerAdm k c δ < mixExp a k (c+1)
  rw [mixExp,mixExp,mul_add_one,add_assoc]
  exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (innerAdm_lt E D))

theorem leading_width {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c δ : O} (AA : a < A) (E : IsEps a) (KP : 0 < k) (K : k < a) (C : c < a) (D : δ < a)
    (Q : leadingMode a k c δ < muVal R a) :
    powerCap R a (leadingModeExp a k c δ)=a*(leadingGridExp a k c δ+1) := by
  rw [←grid_formula]
  exact mixed_nonterminal hR AA E KP K C (innerAdm_lt E D) Q

theorem leading_bounds {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c δ : O} (AA : a < A) (E : IsEps a) (KP : 0 < k) (K : k < a) (C : c < a) (D : δ < a)
    (Q : leadingMode a k c δ=muVal R a) :
    leadingGrid a k c δ+leadingResid k c δ ≤ terminalCap R a (leadingModeExp a k c δ) ∧
      terminalCap R a (leadingModeExp a k c δ) < a*(leadingGridExp a k c δ+1) := by
  rw [leadingGrid,←grid_formula]
  exact mixed_terminal hR AA E KP K C (innerAdm_lt E D) Q

def LeadingHost (k c : O) (R : Rows) (δ a : O) : Prop :=
  2 ≤ k ∧ k < a ∧ c < a ∧ δ < a ∧ a ≤ nativeChainIndex 1 ∧ IsEps a ∧ leadingMode a k c δ ≤ muVal R a

def leadingCrest (k c : O) (R : Rows) (a δ : O) : O :=
  nuVal R a (leadingMode a k c δ)+leadingGrid a k c δ

def LeadingRoom (k c : O) (R : Rows) (a δ r : O) : Prop :=
  r < a ∧ leadingCrest k c R a δ+r ≤ lhVal a

#print axioms leading_width
#print axioms leading_bounds
end
end LogicUnity.CrossRepo.DotWilkenLeadingInnerMode
