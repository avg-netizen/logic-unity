import LogicUnity.Lanes.AstraA8.RootLayer
import LogicUnity.Lanes.AstraA7.RepeatPointer

/-! The last W5 absorbs the redirected receiver, including the intervening
blocks arising in a limit call. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableFrontier RawCallOrder
open RawMacroLeaves RawTransientClosure RawRelativeClosure RawUnderExact
open LogicUnity.Lanes.AstraA (Named.bo)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA7.Resumption (rt pt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames (action)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation (root_copy)
open Two
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 frame)
variable {h b c d e i j k n m : ℕ} {P U V W D S T E X Z : Pat} {f g : ℕ → ℕ}

theorem root_layer (ad : V.length+1=b) (c i) : RootLayer V h b c i [w5 h b c i] := by
  refine ⟨by simp,fun f a x y=>?_⟩
  have hh := a.pos
  have hb := a.lt
  have bc := a.bc
  have ci := a.ci
  rw [x] at hh hb
  rw [y] at hb bc
  rw [show tr f [w5 h b c i]=[w5 h b (f c) (f i)] by simp [tr,w5,mapRow,x,y,a.add]]
  constructor
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    left
    simp [Tall,w5];omega
  intro D S sz len z rd s u
  have g := AstraA9.under_floor _ u
  have gd := AstraA9.under_floor _ (floor_pre u
    ((List.prefix_append ..).trans (List.prefix_append ..)) (by simp;omega : 2≤(V++D).length))
  have k := enclosed_good hh hb ad z gd.valid gd.stable rd
  have br := root_copy (j:=f i) (Z:=V++D++S) (k.get hh hb).1 hh hb ad sz
    (List.prefix_append ..) g.valid g.stable
  exact br.iff_rank.mpr fun m=>local_action s hh hb ad sz z rd len (sub u (under_call (br.call m)))

theorem RootLayer.action_rank (a : RootLayer V h b c i T)
    (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (sz : b+D.length=c) (z : Enclosed h b D) (rd : Ranked (V++D))
    (s : Local V h b c S) (eq : c+S.length=i) (len : i+T.length=j)
    (u : Under Floor.F (V++D++S++T++tr (action h b j i) D)) :
    Ranked (V++D++S++T++tr (action h b j i) D) := by
  have g := AstraA9.under_floor _ (floor_pre u
    (((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..))
    (by simp;omega : 2≤(V++D).length))
  have y := enclosed_ind AfterRoot after_done after_step hh hb ad z g.valid g.stable rd
  have ij : i<j := by have := a.1;omega
  let f := action h b j i
  have up (x) (q : b≤x) : f x=x+(j-b) := by unfold f action;split_ifs <;> omega
  have lo : f h=i := by simp [f,action,hb]
  have hi : f b=j := by rw [up _ le_rfl];omega
  have k : At h b f := ⟨⟨fun _ _=>if_pos (by omega),by omega,by rw [hi];exact up⟩,
    by omega,by omega⟩
  have t := (y.2 f k).2.2
  rw [lo,hi] at t
  exact t _ _ _ _ _ _ _ hh hb ad sz eq len z rd s a u

theorem PairStage.read_under (s : PairStage P h j D c) :
    Under Floor.F (readFrame P h D c j) := by
  let i := c+(3+2*j)
  let S := body h (h+1) c (Floor.bare (j+1))++[w5 h (h+1) c i]
  have eq : newFrame P h D c j =
      host P h++D++S++[pointRow h (h+1) c i (i+1)] := by
    unfold newFrame frameAt frame runAt
    rw [show c+(1+2*(j+1))=i by unfold i;omega,List.append_assoc (host P h++D)]
    rfl
  have u := s.frame_under
  rw [eq] at u
  have br := six_branch (S:=S) s.high s.address s.size s.inside s.receiver u
  have path := sub u (under_call (br.call 0))
  simp only [S,←List.append_assoc] at path
  exact path

theorem PairStage.read_rank (s : PairStage P h j D c) :
    Ranked (readFrame P h D c j) := by
  have ad : (host P h).length+1=h+1 := by simp [host,s.address]
  have a := (s.earlier j le_rfl).localize s.high (by omega) s.bounds.1
    (bare_under _).2.1 (long_bare _)
  exact (root_layer ad c (c+(3+2*j))).action_rank s.high (by omega) ad
    s.size s.inside s.receiver a (by have l := run_length h c (j+1);unfold body at l;omega) rfl s.read_under

theorem PairStage.frame_rank (s : PairStage P h j D c) :
    Ranked (newFrame P h D c j) := s.frame_read.mpr s.read_rank

theorem long_frame : LongFrame := fun _ _ _ _ _ s _=>s.read_rank

theorem bo_over_frame : Ranked Named.bo ↔ OverFrame :=
  bo_frame_tests.trans (and_iff_right long_frame)

#print axioms root_layer
#print axioms RootLayer.action_rank
#print axioms PairStage.read_under
#print axioms PairStage.read_rank
#print axioms PairStage.frame_rank
#print axioms long_frame
#print axioms bo_over_frame
end LogicUnity.Lanes.AstraA8.Transform
