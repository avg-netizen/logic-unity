import LogicUnity.Lanes.AstraA8.HistoryClippedReframe
import LogicUnity.Lanes.AstraA8.HistoryMixedBandExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.DemandedExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide SeamExample

theorem extended_clipped_old_context :
    ClippedArchive (left++[t,q]) (right++[t,q]) id 3 := by
  have v : Valid (left++[t,q]) := valid_iff_syntax.mpr (by decide)
  have sameLen : left.length=right.length := by decide
  have shift : ∀ x,left.length<x → id x=x+(right.length-left.length) := by
    intro x _
    change x=x+(right.length-left.length)
    omega
  have F : Ren left.length right.length (fun _=>True) id :=
    ⟨by decide,by decide,fun _ _=>trivial,fun _ _=>rfl,fun _ _=>trivial,shift,fun _ _ h=>h⟩
  have idmap : mapRow id=id := by funext r; simp [mapRow]
  simpa only [idmap,List.map_id] using
    clipped_old_context.1.append_suffix F v (fun _ _ _ _=>trivial) trivial (fun _ _=>trivial)

/-- The two successive raw calls may actually use different working
cuts. The second one protects the entire first replication. -/
theorem actual_cut_switch :
    ReframedTest right afterE mixedStart ∧ ReframedTest right afterEM afterE ∧
    TestStep (right++[t,q]) afterEM afterE := by
  have next : TestStep (right++[t,q]) afterEM afterE :=
    .inl ⟨[([0,3,4,7,8],2)],([7,8,9],1),rfl,⟨0,by decide⟩,
      .inr (.inl ⟨by decide,by decide⟩)⟩
  exact ⟨⟨right,List.prefix_rfl,live_mixed_run.2.2.2.1⟩,
    ⟨right++[t,q],List.prefix_append ..,next⟩,next⟩

#print axioms extended_clipped_old_context
#print axioms actual_cut_switch
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.DemandedExample
