import LogicUnity.Lanes.AstraA6.BORestartGapThree

/-! The exact old owner in the restarted empty template is the
preceding link, not the adjacent anchor. The two sites share
their entire literal prefix, but not their owner address. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

theorem WidthAnchorRun.after_succ_last_zero_roll {d n : ℕ} (C : WidthAnchorRun d n) (j : ℕ) :
    ∃ D : WidthAnchorRun d n, C.StemBaseOrbit D ∧ C.after (j+1)=D.advance 0 := by
  induction j generalizing C with
  | zero=>exact ⟨C,.refl,rfl⟩
  | succ j ih=>
    obtain ⟨D,orb,e⟩ := ih (C.advance (j+1))
    have step : C.StemBaseShift (C.advance (j+1)) := ⟨rfl,C.cut+(j+1),le_self_add,rfl,rfl⟩
    exact ⟨D,(Relation.ReflTransGen.single step).trans orb,e⟩

theorem WidthAnchorRun.empty_chart_restart_owner {d n : ℕ} (C : WidthAnchorRun d n)
    (empty : C.tail=[]) (j : ℕ) :
    ∃ D : WidthAnchorRun d n, C.StemBaseOrbit D ∧ D.tail=[] ∧
      let s := (C.after (j+1)).site
      let t := D.site.advance [none] 0
      s.pre=t.pre ∧ s.v=t.v ∧ s.h=D.site.v ∧ t.h=s.h+1 := by
  obtain ⟨D,orb,e⟩ := C.after_succ_last_zero_roll j
  have len := orb.tail_length
  rw [empty,List.length_nil] at len
  have en := List.length_eq_zero_iff.mp len
  refine ⟨D,orb,en,?_⟩
  rw [e]
  refine ⟨?_,?_,rfl,?_⟩
  · change D.input 0=(D.site.advance [none] 0).pre
    simp [WidthAnchorRun.input,WidthAnchorRun.body,WidthAnchorRun.anchors,templateBlocks,
      EscapeSite.widthAnchorBody,EscapeSite.advance,escapePrefix,en,List.append_assoc]
  · change D.cut+0=D.site.v+3
    simp [WidthAnchorRun.cut,en]
  · change D.site.v+1+3*0=D.site.v+1
    omega

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.empty_chart_restart_owner
