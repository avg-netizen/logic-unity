import LogicUnity.CrossRepo.DotWilkenListPrefixFirstCell
import LogicUnity.CrossRepo.DotWilkenLeadingWordRead

namespace LogicUnity.CrossRepo.DotWilkenListPrefixFirstRealize
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord
open DotWilkenCompositeCoefficientWord DotWilkenSuccessorOuterWide
open DotWilkenBridgeNativeCellFold (bar_bounds)
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open DotWilkenMixedLeadingGeometry DotWilkenMixedLeadingCell
open DotWilkenLeadingWordPattern
open DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeSeededTailNormalize
noncomputable section
set_option maxHeartbeats 8000000


open DotWilkenShiftedDegreeRaw DotWilkenShiftedDegreeCell DotWilkenShiftedDegreeWord
open DotWilkenListPrefixFirstCell
theorem initial_word_realize {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k ξ : O} {d : ℕ} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (DP : 0 < d) (KA : k < a)
    (Q : ξ ≤ muVal R a) (B : shiftCellTop R a ξ 0 d k∈blockJBar R a ξ)
    {u : Tag} {w : List Tag} {p s : O} (T : p+wordValue (u::w)=k)
    (S : s < shiftCellStart R a ξ 0 d (p+(ω:O)^u.1))
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0 < y ∧ y ≤ lhVal t.1) :
    ShiftRead R d (nuVal R a ξ) (u::w) s
      (shiftCellLast R a ξ 0 d k) (shiftCellTop R a ξ 0 d k) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  have DV : a∣v := (congrArg (fun k=>k∣v) K).mp (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  induction w generalizing u p s with
  | nil =>
    have T0 : p+(ω:O)^u.1=k := by simpa only [wordValue,add_zero] using T
    have KP : 0 < k := T0 ▸ (opow_pos _ omega0_pos).trans_le le_add_self
    have L : logend k=u.1 := by rw [←T0,logend_add_tail (opow_pos _ omega0_pos),mu_log_pow]
    have Ra : u.1 < a := L ▸ (Wilken2021.logend_le_self k).trans_lt KA
    obtain ⟨Fan,UE,RP,RE⟩ := initial_cell_realize hR AH E DP Q KP KA B
    let t := shiftCellLast R a ξ 0 d k
    have Rl := (lhVal_lt_kappaVal_of_lt hR Ra AA).trans_eq K
    have Dt : a∣t := dvd_add DV (dvd_mul_right _ _)
    rw [T0] at S
    refine ⟨_,t,_,S,RP,Fan,UE,le_rfl,RE,⟨(t+·),?_,?_⟩,Or.inl ⟨rfl,rfl⟩⟩
    · exact shift_positive_seed_at_grid hR AA E K Dt
        (fun y J=>⟨(Seeds u List.mem_cons_self y J).1,(Seeds u List.mem_cons_self y J).2.trans_lt Rl⟩)
    · intro y J
      exact ⟨lt_add_of_pos_right _ (Seeds u List.mem_cons_self y J).1,
        (add_le_add_iff_left _).2 (by rw [L]; exact (Seeds u List.mem_cons_self y J).2)⟩
  | cons u' w IH =>
    let β := p+(ω:O)^u.1
    have F : β+wordValue (u'::w)=k := by simpa only [β,wordValue,add_assoc] using T
    have BC : β < k := (lt_add_of_pos_right _ (word_value_nonzero (List.cons_ne_nil _ _))).trans_eq F
    have BP : 0 < β := (opow_pos _ omega0_pos).trans_le le_add_self
    have L : logend β=u.1 := by change logend (p+(ω:O)^u.1)=u.1; rw [logend_add_tail (opow_pos _ omega0_pos),mu_log_pow]
    have Ra : u.1 < a := L ▸ (Wilken2021.logend_le_self β).trans_lt (BC.trans KA)
    let t := shiftCellLast R a ξ 0 d β
    let e := shiftCellTop R a ξ 0 d β
    have Rl := (lhVal_lt_kappaVal_of_lt hR Ra AA).trans_eq K
    have Dt : a∣t := dvd_add DV (dvd_mul_right _ _)
    have EQ : e ≤ shiftCellTop R a ξ 0 d k :=
      (shift_cell_below_later hR AH E DP BC KA).le.trans
        (show shiftCellStart R a ξ 0 d k ≤ shiftCellTop R a ξ 0 d k from
          (((add_le_add_iff_left _).2 (mul_le_mul_right le_self_add _))).trans le_self_add)
    have EB : e∈blockJBar R a ξ :=
      bar_bounds B (le_self_add.trans le_self_add) EQ
    have Up : e < shiftCellStart R a ξ 0 d (β+(ω:O)^u'.1) :=
      shift_cell_below_later hR AH E DP (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
        ((le_self_add : β+(ω:O)^u'.1 ≤ β+(ω:O)^u'.1+wordValue w).trans_lt
          ((by simpa only [wordValue,add_assoc] using F : β+(ω:O)^u'.1+wordValue w=k).trans_lt KA))
    obtain ⟨Fan,UE,RP,RE⟩ := initial_cell_realize hR AH E DP Q BP (BC.trans KA) EB
    refine ⟨_,t,e,S,RP,Fan,UE,EQ,RE,⟨(t+·),?_,?_⟩,
      Or.inr ⟨List.cons_ne_nil _ _,IH F Up
        (fun t J=>Seeds t (List.mem_cons_of_mem _ J))⟩⟩
    · exact shift_positive_seed_at_grid hR AA E K Dt
        (fun y J=>⟨(Seeds u List.mem_cons_self y J).1,(Seeds u List.mem_cons_self y J).2.trans_lt Rl⟩)
    · intro y J
      exact ⟨lt_add_of_pos_right _ (Seeds u List.mem_cons_self y J).1,
        (add_le_add_iff_left _).2 (by rw [L]; exact (Seeds u List.mem_cons_self y J).2)⟩

#print axioms initial_word_realize
end
end LogicUnity.CrossRepo.DotWilkenListPrefixFirstRealize
