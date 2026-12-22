import LogicUnity.CrossRepo.DotWilkenLeadOrderRoom

namespace LogicUnity.CrossRepo.DotWilkenLeadOrderClosed
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open AnswerCoreFirstChainThreshold
open DotWilkenHeight RnCarlsonRow2Recurrence
open DotWilkenLeadingInnerMode DotWilkenMixedLeadingGeometry
open DotWilkenBridgeRelativeWallAdd
open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)
noncomputable section
set_option maxHeartbeats 8000000

def LeadingOuterHost (k c : O) (R : Rows) (a : O) : Prop :=
  2 ≤ k ∧ k < a ∧ c < a ∧ a ≤ nativeChainIndex 1 ∧ IsEps a ∧ (ω:O)^mixExp a k c ≤ muVal R a

theorem leading_mode_next_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k c δ : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) :
    leadingMode a k c (δ+1) ≤ muVal R a ↔ leadingMode a k c δ < muVal R a := by
  refine ⟨((leadingMode_strict a k c) (lt_add_one δ)).trans_le,?_⟩
  intro S
  obtain ⟨e,_,M⟩ := muVal_exists_opow hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have X : leadingModeExp a k c δ < e := F.lt_iff_lt.1 (S.trans_eq M)
  have Y : innerAdm k c (δ+1)=innerAdm k c δ+1 := by
    unfold innerAdm
    split
    · rw [add_assoc]
    · rfl
  rw [leadingMode,leadingModeExp,Y,←add_assoc,M]
  exact F.monotone (add_one_le_of_lt X)

theorem leading_base_iff {R : Rows} (hR : presents (· ≤ 2) false R) {a k c : O} :
    LeadingHost k c R 0 a ↔ LeadingOuterHost k c R a := by
  constructor
  · rintro ⟨K2,KA,CA,_,AH,E,Q⟩
    exact ⟨K2,KA,CA,AH,E,((isNormal_opow one_lt_omega0).monotone le_self_add).trans Q⟩
  · rintro ⟨K2,KA,CA,AH,E,Q⟩
    refine ⟨K2,KA,CA,(one_lt_of_eps E).pos,AH,E,?_⟩
    rcases eq_zero_or_pos (innerLog k c) with Z|Z
    · have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
      have KP : 0 < k := (by norm_num : (0:O) < 2).trans_le K2
      obtain ⟨L,T,W⟩ := head_or_mixed_wall E KP KA CA
      have J : ∃ j,relativeWallIndex a (a*mixExp a k c)=a*(j+1) := by
        refine ⟨mixExp a k c+(innerLen c:O),?_⟩
        change relativeWallIndex a (a*mixExp a k c)=a*(mixExp a k c+↑(innerLen c)+1)
        have W0 : relativeWallIndex a (a*mixExp a k c)=a*(mixExp a k c+↑(innerLen c+1))+innerLog k c := W
        rw [W0,Z,add_zero,Nat.cast_succ,add_assoc]
      have Lt : (ω:O)^mixExp a k c < muVal R a := Q.lt_of_ne fun Eq=>
        (terminal_limit_no_successor_grid hR AA E L Eq) J
      obtain ⟨e,_,M⟩ := muVal_exists_opow hR AA E
      let F := (isNormal_opow one_lt_omega0).strictMono
      rw [leadingMode,leadingModeExp,innerAdm,if_pos Z,add_zero,M]
      exact F.monotone (add_one_le_of_lt (F.lt_iff_lt.1 (Lt.trans_eq M)))
    · simpa only [leadingMode,leadingModeExp,innerAdm,if_neg Z.ne',add_zero] using Q

#print axioms leading_base_iff
end
end LogicUnity.CrossRepo.DotWilkenLeadOrderClosed
