import LogicUnity.Lanes.AstraA8.HistoryProfileExternalFailure

/-! Apply the archived test result to one actual bad moving M caller.
If its old prefix admits the predecessor archive, completion and all
internal continuation can be discharged before an exact external read
obligation is exposed. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
open LogicUnity.Lanes.AstraA8.Wide
variable {W : Pat} {r : R}

/-- Under an aligned predecessor archive, an unranked transient is
not explained by the completion sweep or an internal read. A reachable
trial with a ranked prefix has an external M or external limit child. -/
theorem archived_transient_boundary (v : Valid (W++[r])) (stable : Stable (W++[r]))
    (pre : Ranked W) (caseM : Raw.case (W++[r])=.M) (fail : ¬Ranked (W++[r]))
    (high : 3≤hd r) (fit : Fits r (spanRows W r))
    (old : ArchiveMap (W.take (cutLo r-1)) W (act r) (Dom r)) :
    ∃ X D q Y, M (W++[r])=some X ∧
      ReflTransGen (TestStep W) (W++D++[q]) X ∧
      Valid (W++D++[q]) ∧ Stable (W++D++[q]) ∧ A (W++D) ∧
      ¬A (W++D++[q]) ∧ StepR rawStep Y (W++D++[q]) ∧ ¬A Y ∧
      ((Raw.case (W++D++[q])=.M ∧ cutLo q≤W.length) ∨
       (Raw.case (W++D++[q])=.limit ∧ src q≤W.length)) := by
  let H := W.take (cutLo r-1)
  let B := spanRows W r
  have row := rowAt_last v
  have bounds := cuts row
  have h : 3≤cutLo r := high.trans (head_le_cut row.increasing row.step_fits)
  have len : H.length=cutLo r-1 := by unfold H;rw [List.length_take];omega
  have head : base<+:H := List.prefix_of_prefix_length_le v.starts ((List.take_prefix ..).trans (List.prefix_append W _))
    (by change 2≤H.length;omega)
  have preW : base<+:W := head.trans (List.take_prefix ..)
  have vw := v.prefix preW (List.prefix_append ..)
  have stW := RawStableFrontier.stable_prefix v stable (List.prefix_append ..)
  have stH : Stable H := RawStableFrontier.stable_prefix vw stW (List.take_prefix (cutLo r-1) W)
  have readPre : H++B<+:W := by
    unfold H B spanRows
    rw [←List.take_add]
    exact List.take_prefix ..
  have vb := vw.prefix (head.trans (List.prefix_append ..)) readPre
  have sb := RawStableFrontier.stable_prefix vw stW readPre
  have rb : Ranked (H++B) := by
    rcases readPre.length_le.eq_or_lt with e|lt
    · have same := readPre.eq_of_length_le e.ge
      rwa [same]
    have descend := RawStablePrefixAccess.complete_proper_prefix_strict vw stW pre
      ((head.trans (List.prefix_append ..)).length_le) lt
    have eq := (List.prefix_iff_eq_take.mp readPre).symm
    rw [eq] at descend
    exact (ranked_iff_acc vb).mpr (acc_transGen_iff.mp
      ((acc_transGen_iff.mpr ((ranked_iff_acc vw).mp pre)).inv descend))
  have F : Ren H.length W.length (Dom r) (act r) := by rw [len];exact act_ren row high
  have cp := copied_of_fits v high fit
  have vc := copied_valid v cp
  have aligned := (archive_completed_append old F vb vc stH stW fit.dom).1
  rw [finish_stable vb sb,List.drop_left] at aligned
  have run := (finish_copy v cp).1.trans (congrArg some aligned)
  have bad : ¬A (W++B.map (mapRow (act r))) := by
    intro good
    apply fail
    apply (ranked_iff_acc v).mpr
    refine Acc.intro _ ?_
    rintro X ⟨j,e⟩
    rw [step_M caseM run e]
    exact good
  have ext := external_failure F old vb vc sb stH stW ((ranked_iff_acc vw).mp pre)
    fit.dom rb bad
  obtain ⟨D,q,Y,a,b,c,d,e,g,j⟩ := ext
  exact ⟨_,D,q,Y,run,a,b,c,d,e,g,j⟩

#print axioms archived_transient_boundary
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
