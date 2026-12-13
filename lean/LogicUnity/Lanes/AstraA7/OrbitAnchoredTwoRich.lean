import LogicUnity.Lanes.AstraA7.OrbitAnchoredTwoSteps
import LogicUnity.Lanes.AstraA7.OrbitAxes

/-! Interpret a two-pair opening over a moved anchor
of arbitrary width. The last opening's W9 read is
specific, so no universal W9 action is assumed. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7)
variable {i : ℕ} {l : Site} {S : Pat}

private theorem two_end_rich (q : AnchorRich l S) (ad : l.c+S.length=i) :
    AnchorRich l (S++twoBefore l i++twoWrite i) := by
  let x : Mark := ⟨l,i,by have := q.pos;omega⟩
  have seed : levels 0 l [] S := ⟨rfl,q⟩
  have pair0 := Anchored.pair l 0 [] i
  have mid := Anchored.read_cap l 1 i (i+2) []
  have last := two_ribbon_block x (i+2) (i+4)
  have combined := (Anchored.mark_child mid last rfl).join pair0 rfl
  have result := (combined.more ad seed).rich
  simpa only [twoBefore,twoWrite,twoRibbon,List.append_assoc,List.cons_append,List.nil_append] using result

theorem two_pairs_sound (q : AnchorRich l S) (ad : l.c+S.length=i) :
    AnchorSound l (S++Stages.block [l.h,l.b] l.c i 0 2) := by
  have h := q.get
  have pos := q.pos
  obtain ⟨hb,bc,small⟩ := l.ord
  have pat : Stages.block [l.h,l.b] l.c i 0 2 =
      [rowRoot l i,Stages.pair l.c i (i+1),Stages.pair l.c i (i+2)] := rfl
  refine ⟨h.anchor.append _,?_,?_,?_⟩
  · intro r mr
    rcases List.mem_append.mp mr with old|new
    · exact h.safe _ old
    rw [pat] at new
    simp only [List.mem_cons,List.not_mem_nil,or_false] at new
    rcases new with rfl|rfl|rfl <;> simp [rowRoot,translated,row,Stages.pair,suitable,gapHi] <;> omega
  · intro r mr su
    rcases List.mem_append.mp mr with old|new
    · exact h.high _ old su
    rw [pat] at new
    simp only [List.mem_cons,List.not_mem_nil,or_false] at new
    rcases new with rfl|rfl|rfl <;> simp [rowRoot,translated,row,Stages.pair,suitable,gapHi] at su ⊢
  apply ready_step
  intro V _ pin v s
  rw [← List.append_assoc] at v s
  have a : (V++S).length+1=i := by simp only [List.length_append];omega
  have br := two_start_branch a (by omega : l.c < i) v s
  exact ⟨_,by simpa only [List.append_assoc] using br,
    fun _=>⟨_,by simp only [List.append_assoc],two_end_rich q ad⟩⟩

/-- All admissible histories and exchanges of the
old world are covered, not just the actual spine.
This is the protected two-pair action required by
the width-ten face in the three-pair testbed. -/
theorem two_pairs_rich (q : AnchorRich l S) (ad : l.c+S.length=i) :
    AnchorRich l (S++Stages.block [l.h,l.b] l.c i 0 2) := by
  intro o f a t
  rw [tr_add,stage_map _ (t.after (by omega)) 0 2]
  have translated : o.c+(tr f S).length=f i := by rw [tr_len,←a.c,←t.add,ad]
  simpa only [List.map_cons,List.map_nil,a.h,a.b,a.c] using
    two_pairs_sound (q.map a t) translated

#print axioms two_pairs_sound
#print axioms two_pairs_rich
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
