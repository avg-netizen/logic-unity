import LogicUnity.CrossRepo.DotWilkenBridgePowerPlateau

namespace LogicUnity.CrossRepo.DotWilkenBridgeIndexedPlateau
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RnKappaIndex (laws)
open RnCarlsonRecurrence (smallInterval_recurrence)
open DotWilkenBridgePowerTerminal DotWilkenBridgePowerCopy DotWilkenBridgeFirstBandTails
open HeightCoreThetaDichotomy (coreBound_isSuccLimit)

theorem enlarge_indexed_terminal_remainder {R : Rows} (hR : presents (·≤2) false R)
    {α η j : O} (aA : α<A) (ep : (ω:O)^α=α) (ja : j<α)
    (reach : powerTail R α η (kappaVal R j)≤lhVal α) :
    powerTail R α η (lhVal j)≤lhVal α := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have jA := ja.trans aA
  rcases eq_zero_or_pos j with rfl|jp
  · simpa only [kappaVal_zero hR,lhVal_zero] using reach
  · have hk := (le_kappaVal hR jA : j≤kappaVal R j)
    have kr := jp.trans_le hk
    have le := kappaVal_le_lhVal hR jA
    have bounds := lhVal_lt_kappaVal_of_lt hR ja aA
    let q : O := (ω:O)^η+η
    have B : 0<q := (opow_pos _ omega0_pos).trans_le le_self_add
    have root_to_mid : R 1 (kappaVal R α) (powerTail R α η (kappaVal R j)) := by
      refine (laws hR).between (kappaVal_spec hR aA).2.1.1 ?_ reach
      exact (Ordinal.le_mul_left _ B).trans le_self_add
    have mid_to_top := (smallInterval_recurrence hR a1 aA ai q _ _ kr le bounds.le).1.2
      (kappaVal_spec hR jA).2.1.1
    exact (kappaVal_spec hR aA).2.1.2 ((laws hR).trans root_to_mid mid_to_top)

/-- Divisibility controls a terminal remainder measured by its
native κ-index. This works even at indices with κ strictly bigger
than their ordinal value. -/
theorem indexed_power_tail_of_veblen_plateau {R : Rows} (hR : presents (·≤2) false R)
    {η l u : O} (pη : 0<η)
    (plateau : ∀ t, l<t → t<u → veblen η t<A ∧
      muVal R (veblen η t)=(ω:O)^η ∧ (ω:O)^η<veblen η t) :
    ∀ j t : O, l<t → t<u → j<veblen η t → (ω:O)^j∣t →
      powerTail R (veblen η t) η (lhVal j)≤lhVal (veblen η t) := by
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro t lt tu _ _
    obtain ⟨aA,M,small⟩ := plateau t lt tu
    have E : (ω:O)^(veblen η t)=veblen η t :=
      (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt pη t)
    rw [lhVal_zero]
    exact (terminal_wall_power_bounds hR aA E pη M.symm (M.symm ▸ small)).1
  | add_one j ih =>
    intro t lt tu j1e D
    let e : O := veblen η t
    obtain ⟨aA,M,small⟩ := plateau t lt tu
    have E : (ω:O)^e=e :=
      (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt pη t)
    have je : j<e := (lt_add_one j).trans j1e
    have reach : powerTail R e η (lhVal j)≤lhVal e :=
      ih t lt tu je (dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) D)
    have tp : 0<t := zero_le.trans_lt lt
    have wle : (ω:O)^(j+1)≤t := by
      obtain ⟨q,Q⟩ := D
      have qp : 0<q := by
        by_contra! bad
        rw [nonpos_iff_eq_zero.1 bad,mul_zero] at Q
        exact tp.ne' Q
      exact Q ▸ Ordinal.le_mul_left _ qp
    have jt : j<t := (lt_add_one j).trans_le ((right_le_opow _ one_lt_omega0).trans wle)
    have tLim : Order.IsSuccLimit t := by
      refine Ordinal.isSuccLimit_iff.2 ⟨tp.ne',?_⟩
      intro x h
      obtain ⟨γ,xγ,γt,_⟩ := cofinal_opow_dvd tp D x h.lt
      exact h.2 xγ γt
    have cof (z : O) (ze : z<e) :
        ∃ β, z<β ∧ β<e ∧ (ω:O)^β=β ∧ muVal R β=(ω:O)^η ∧
          powerTail R β η (lhVal j)≤lhVal β := by
      obtain ⟨δ,δt,zd⟩ := ((isNormal_veblen η).lt_iff_exists_lt tLim).1 ze
      obtain ⟨γ,g,gt,G⟩ := cofinal_opow_dvd tp D (max j (max l δ)) (max_lt jt (max_lt lt δt))
      have gld := (le_max_right _ _).trans_lt g
      have lg := (le_max_left _ _).trans_lt gld
      have jlβ : j<veblen η γ := ((le_max_left _ _).trans_lt g).trans_le (right_le_veblen _ _)
      exact ⟨veblen η γ,zd.trans ((veblen_right_strictMono η) ((le_max_right _ _).trans_lt gld)),
        (veblen_right_strictMono η) gt,(veblen_zero_apply _).symm.trans (veblen_veblen_of_lt pη γ),
        (plateau γ lg (gt.trans tu)).2.1, ih γ lg (gt.trans tu) jlβ G⟩
    have bc := coreBound_isSuccLimit.add_one_lt (reach.trans_lt (lhVal_lt_coreBound aA))
    have R1 := power_tail_succ_of_cofinal_copy hR aA E pη M small
      (lhVal_lt_kappaVal_of_lt hR je aA) reach cof bc
    have H : R 1 (kappaVal R e) (powerTail R e η (kappaVal R (j+1))) := by
      rw [kappaVal_succ hR (j1e.trans aA)]
      simpa only [powerTail,add_assoc] using R1
    exact enlarge_indexed_terminal_remainder hR aA E j1e ((kappaVal_spec hR aA).2.1.2 H)
  | limit j L ih =>
    intro t lt tu je D
    let e : O := veblen η t
    let B : O := powerTail R e η 0
    obtain ⟨aA,M,small⟩ := plateau t lt tu
    have E : (ω:O)^e=e :=
      (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt pη t)
    have bL : B≤lhVal e := (terminal_wall_power_bounds hR aA E pη M.symm (M.symm ▸ small)).1
    have le : B+kappaVal R j≤lhVal e := by
      by_contra! gt
      let r := lhVal e-B
      have eq : B+r=lhVal e := Ordinal.add_sub_cancel_of_le bL
      have ltj : r<kappaVal R j := (add_lt_add_iff_left B).1 (eq.symm ▸ gt)
      rw [kappaVal_limit hR L (je.trans aA)] at ltj
      obtain ⟨i,ri⟩ := Ordinal.lt_iSup_iff.1 ltj
      have C := ih i.1 i.2 t lt tu (i.2.trans je) (dvd_trans (opow_dvd_opow_of_le i.2.le) D)
      have U : B + kappaVal R i.1 ≤ lhVal e := by
        have h : B+kappaVal R i.1≤B+lhVal i.1 :=
          add_le_add_right (kappaVal_le_lhVal hR (i.2.trans (je.trans aA))) _
        exact h.trans (by simpa only [B,powerTail,add_zero] using C)
      exact (eq ▸ (add_lt_add_iff_left B).2 ri : lhVal e<B+kappaVal R i.1).not_ge U
    apply enlarge_indexed_terminal_remainder hR aA E je
    simpa only [B,powerTail,add_zero] using le

#print axioms enlarge_indexed_terminal_remainder
#print axioms indexed_power_tail_of_veblen_plateau
end LogicUnity.CrossRepo.DotWilkenBridgeIndexedPlateau
