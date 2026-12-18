import LogicUnity.CrossRepo.DotSecondEpsilonLinkedPairBarrier

namespace LogicUnity.CrossRepo.DotSecondEpsilonTailBound
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel1_refl rel1_spec rel1_laws rel2_le_rel1 proper_rel1_dvd)
open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeMinShift RelativeRowTwoMSL
open RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeRowTwoSkeleton
open DotRelativeSecondEpsilonTriple DotSecondEpsilonLong DotSecondEpsilonGrid DotSecondEpsilonRail DotSecondEpsilonPair
open DotRelativePartialReach DotSecondEpsilonLinkedPairBarrier

/-- The first proper pair at the first epsilon bounds the residue
after the exact terminal second-row endpoint of the second epsilon.
Only the initial pair's actual finite shape is used. -/
theorem secondEps_row_one_bound_sharp_tail {ρ d e : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) :
    ∀ y,rel1 ρ e y → y≤e*(ω+1)+d*(ω+1) := by
  let S := e*ω
  let T := e*(ω+1)
  let U := d*ω
  let V := d*(ω+1)
  have p := hρ.pos
  have e0 := p.trans (H.1.trans J.1)
  have d0 := p.trans H.1
  have D := secondEps_divisible hρ H J
  have Sd : e∣S := dvd_mul_right _ _
  have Td : e∣T := dvd_mul_right _ _
  have Small := secondEps_smallIntervals hρ H J
  have P := secondEps_omega_pair hρ H J
  have NS := no_cross_after_secondEps_first_pair hρ H J
  have E := (DotRelativeFirstPairResolved.firstPair_nextEps hρ H).1
  have u0 : 0<U := mul_pos d0 omega0_pos
  have P' := (na_shift p (D.trans Td) NS V U u0).2.2 E.2
  have PV := proper_rel1_dvd p ((add_lt_add_iff_left T).2 E.1) (rel2_le_rel1 P')
  have eS : e≤S := by
    change e≤e*ω
    nth_rw 1 [←mul_one e]
    exact mul_le_mul_right one_lt_omega0.le _
  have STT : S≤T+V := P.1.le.trans le_self_add
  intro y reach
  by_contra! yy
  have left := reach_up_to_any_endpoint p D reach (eS.trans_lt (STT.trans_lt yy)) Small eS
    (STT.trans yy.le) Sd (omega_grid_min2 hρ H J)
  have linked := relative_first_between STT yy.le left
  let Y : Finset O := {S,T,T+U,T+V}
  have YB (z : O) (zm : z∈Y) : e≤z ∧ z<y := by
    rcases (show z=S ∨ z=T ∨ z=T+U ∨ z=T+V by simpa [Y] using zm) with rfl|rfl|rfl|rfl
    · exact ⟨eS,STT.trans_lt yy⟩
    · exact ⟨eS.trans P.1.le,le_self_add.trans_lt yy⟩
    · exact ⟨eS.trans (P.1.le.trans le_self_add),((add_lt_add_iff_left T).2 E.1).trans yy⟩
    · exact ⟨eS.trans STT,yy⟩
  have YC : IsRhoClosed ρ (↑((∅:Finset O)∪Y):Set O) := by
    rw [Finset.empty_union]
    apply (lemma_2_2_3_f0 p).2
    intro z zm
    have zd : ρ∣z := by
      rcases (show z=S ∨ z=T ∨ z=T+U ∨ z=T+V by simpa [Y] using zm) with rfl|rfl|rfl|rfl
      · exact D.trans Sd
      · exact D.trans Td
      · exact PV
      · exact strict_rel2_target_dvd p ((add_lt_add_iff_left T).2 E.1) P'
    rwa [(fOp_zero_eq_self_iff_dvd p).2 zd]
  obtain ⟨f,F,_,bnd,_⟩ := (rel1_spec.1 reach).2 ∅ Y (by simp) YB YC
  have sY : S∈(∅:Finset O)∪Y := by simp [Y]
  have tY : T∈(∅:Finset O)∪Y := by simp [Y]
  have cY : T+U∈(∅:Finset O)∪Y := by simp [Y]
  have dY : T+V∈(∅:Finset O)∪Y := by simp [Y]
  have Z : LinkedPairs ρ (f S) (f T) (f (T+U)) (f (T+V)) :=
    ⟨F.1.2.1.1 sY tY P.1,F.1.2.1.1 tY cY (lt_add_of_pos_right _ u0),
      F.1.2.1.1 cY dY ((add_lt_add_iff_left T).2 E.1),
      (F.1.2.2 _ sY _ tY).2 P.2,(F.1.2.2 _ cY _ dY).2 P',
      (F.1.2.2 _ sY _ dY).1 linked⟩
  exact (bnd _ (by simp [Y])).not_ge (no_linked_pairs_below_second hρ H J Z)

#print axioms secondEps_row_one_bound_sharp_tail
end LogicUnity.CrossRepo.DotSecondEpsilonTailBound
