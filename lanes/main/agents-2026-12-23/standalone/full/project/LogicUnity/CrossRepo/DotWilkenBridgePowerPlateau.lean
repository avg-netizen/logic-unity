-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenBridgePowerPlateau; 57 of 72 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails
import LogicUnity.CrossRepo.DotWilkenBridgePowerCopy

/-! # DotWilkenBridgePowerPlateau

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenBridgePowerPlateau:
`power_tail_of_veblen_plateau`.
-/

namespace LogicUnity.CrossRepo.DotWilkenBridgePowerPlateau

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open Alexander313.Carlson (coreBound)

open DotAnswerCoreWall (O A)

open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight

open DotWilkenBridgePowerTerminal DotWilkenBridgePowerCopy DotWilkenBridgeFirstBandTails

open HeightCoreThetaDichotomy (coreBound_isSuccLimit)

theorem power_tail_of_veblen_plateau {R : Rows} (hR : presents (·≤2) false R)
    {η l u : O} (pη : 0<η)
    (plateau : ∀ t, l<t → t<u → veblen η t<A ∧
      muVal R (veblen η t)=(ω:O)^η ∧ (ω:O)^η<veblen η t) :
    ∀ j t : O, l<t → t<u → (ω:O)^j∣t →
      powerTail R (veblen η t) η j≤lhVal (veblen η t) := by
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro t lt tu _
    obtain ⟨aA,M,small⟩ := plateau t lt tu
    have E : (ω:O)^(veblen η t)=veblen η t :=
      (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt pη t)
    exact (terminal_wall_power_bounds hR aA E pη M.symm (M.symm ▸ small)).1
  | add_one j ih =>
    intro t lt tu D
    let e : O := veblen η t
    obtain ⟨aA,M,small⟩ := plateau t lt tu
    have E : (ω:O)^e=e :=
      (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt pη t)
    have reach : powerTail R e η j≤lhVal e :=
      ih t lt tu (dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) D)
    have tp : 0<t := zero_le.trans_lt lt
    have wle : (ω:O)^(j+1)≤t := by
      obtain ⟨q,Q⟩ := D
      have qp : 0<q := by
        by_contra! bad
        rw [nonpos_iff_eq_zero.1 bad,mul_zero] at Q
        exact tp.ne' Q
      exact Q ▸ Ordinal.le_mul_left _ qp
    have jk : j<kappaVal R e :=
      (lt_add_one j).trans_le ((right_le_opow _ one_lt_omega0).trans
        (wle.trans ((right_le_veblen η t).trans (le_kappaVal hR aA))))
    have tLim : Order.IsSuccLimit t := by
      refine Ordinal.isSuccLimit_iff.2 ⟨tp.ne',?_⟩
      intro x h
      obtain ⟨γ,xγ,γt,_⟩ := cofinal_opow_dvd tp D x h.lt
      exact h.2 xγ γt
    have cof (z : O) (ze : z<e) :
        ∃ β, z<β ∧ β<e ∧ (ω:O)^β=β ∧ muVal R β=(ω:O)^η ∧
          powerTail R β η j≤lhVal β := by
      obtain ⟨δ,δt,zd⟩ := ((isNormal_veblen η).lt_iff_exists_lt tLim).1 ze
      obtain ⟨γ,g,gt,G⟩ := cofinal_opow_dvd tp D (max l δ) (max_lt lt δt)
      have lg := (le_max_left _ _).trans_lt g
      exact ⟨veblen η γ,zd.trans ((veblen_right_strictMono η) ((le_max_right _ _).trans_lt g)),
        (veblen_right_strictMono η) gt,(veblen_zero_apply _).symm.trans (veblen_veblen_of_lt pη γ),
        (plateau γ lg (gt.trans tu)).2.1, ih γ lg (gt.trans tu) G⟩
    have bc := coreBound_isSuccLimit.add_one_lt (reach.trans_lt (lhVal_lt_coreBound aA))
    have R1 := power_tail_succ_of_cofinal_copy hR aA E pη M small jk reach cof bc
    have H : R 1 (kappaVal R e) (powerTail R e η (j+1)) := by
      simpa only [powerTail,add_assoc] using R1
    exact (kappaVal_spec hR aA).2.1.2 H
  | limit j L ih =>
    intro t lt tu D
    change kappaVal R (veblen η t)*((ω:O)^η+η)+j≤lhVal (veblen η t)
    rw [(isNormal_add_right _).apply_of_isSuccLimit L]
    exact Ordinal.iSup_le fun s=>ih s.1 s.2 t lt tu (dvd_trans (opow_dvd_opow_of_le s.2.le) D)

end LogicUnity.CrossRepo.DotWilkenBridgePowerPlateau
