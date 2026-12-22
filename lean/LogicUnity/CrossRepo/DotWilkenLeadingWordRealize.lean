import LogicUnity.CrossRepo.DotWilkenLeadingWordRead

namespace LogicUnity.CrossRepo.DotWilkenLeadingWordRealize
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

theorem leading_read_realize {R : Rows} (hR : presents (· ≤ 2) false R)
    {a k ξ : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (KA : k < a)
    (Q : ξ ≤ muVal R a) (B : leadCellTop R a ξ k∈blockJBar R a ξ)
    {u : Tag} {w : List Tag} {p s : O} (T : p+wordValue (u::w)=k)
    (S : s < leadCellStart R a ξ (p+(ω:O)^u.1))
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0 < y ∧ y ≤ lhVal t.1) :
    LeadingRead R (nuVal R a ξ) (u::w) s
      (leadCellLast R a ξ k) (leadCellTop R a ξ k) := by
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
    obtain ⟨PT,TU,UE,RP,RT,RU,RE⟩ := lead_cell_realize hR AH E Q KP KA B
    let t := leadCellLast R a ξ k
    have Rl := (lhVal_lt_kappaVal_of_lt hR Ra AA).trans_eq K
    have Dt : a∣t := dvd_add DV (dvd_mul_right _ _)
    rw [T0] at S
    refine ⟨_,_,t,_,S,PT,TU,UE,le_rfl,RP,RT,RU,RE,⟨(t+·),?_,?_⟩,Or.inl ⟨rfl,rfl⟩⟩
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
    let t := leadCellLast R a ξ β
    let e := leadCellTop R a ξ β
    have Rl := (lhVal_lt_kappaVal_of_lt hR Ra AA).trans_eq K
    have Dt : a∣t := dvd_add DV (dvd_mul_right _ _)
    have EQ : e ≤ leadCellTop R a ξ k :=
      (lead_cell_below_later hR AH E BC KA).le.trans
        (show leadCellStart R a ξ k ≤ leadCellTop R a ξ k from
          (((add_le_add_iff_left _).2 (mul_le_mul_right le_self_add _))).trans le_self_add)
    have EB : e∈blockJBar R a ξ :=
      bar_bounds B (le_self_add.trans le_self_add) EQ
    have Up : e < leadCellStart R a ξ (β+(ω:O)^u'.1) :=
      lead_cell_below_later hR AH E (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
        ((le_self_add : β+(ω:O)^u'.1 ≤ β+(ω:O)^u'.1+wordValue w).trans_lt
          ((by simpa only [wordValue,add_assoc] using F : β+(ω:O)^u'.1+wordValue w=k).trans_lt KA))
    obtain ⟨PT,TU,UE,RP,RT,RU,RE⟩ := lead_cell_realize hR AH E Q BP (BC.trans KA) EB
    refine ⟨_,_,t,e,S,PT,TU,UE,EQ,RP,RT,RU,RE,⟨(t+·),?_,?_⟩,
      Or.inr ⟨List.cons_ne_nil _ _,IH F Up
        (fun t J=>Seeds t (List.mem_cons_of_mem _ J))⟩⟩
    · exact shift_positive_seed_at_grid hR AA E K Dt
        (fun y J=>⟨(Seeds u List.mem_cons_self y J).1,(Seeds u List.mem_cons_self y J).2.trans_lt Rl⟩)
    · intro y J
      exact ⟨lt_add_of_pos_right _ (Seeds u List.mem_cons_self y J).1,
        (add_le_add_iff_left _).2 (by rw [L]; exact (Seeds u List.mem_cons_self y J).2)⟩

#print axioms leading_read_realize
end
end LogicUnity.CrossRepo.DotWilkenLeadingWordRealize
