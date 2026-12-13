import LogicUnity.Lanes.AstraA7.ParamInterior
import LogicUnity.Lanes.AstraA8.FrameTests
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {H X : Pat}
theorem bare_carries (n : ℕ) (hh : 3<h) (ad : P.length+1=h) (r : Ranked P) :
    Carries (host P h) h (h+1) (Floor.bare n) := by
  intro D c eq z rd u
  have g := AstraA9.under_floor _ u
  have v := AstraA9.under_floor _ (floor_pre u (List.prefix_append ..) (by simp [host];omega))
  have y := enclosed_good hh (by omega) (by simp [host];omega) z v.valid v.stable rd
  exact acting_rank (bare_all n) hh ad (strong_root hh) rfl y eq g.valid g.stable r


theorem Interior.action_rank (a : Interior H j B) (hj : 3<j) (ad : H.length+1=j)
    (p : 0<B.length) (rh : Ranked H) (hh : 3<h) (hb : h<b) (bj : b≤j)
    (sz : V.length+1=b) (z : Enclosed h b D) (v : Valid (V++D)) (s : Stable (V++D))
    (r : Ranked (V++D)) (eq : j+B.length=i)
    (e : X=H++B++tr (action h b i j) D) (w : Valid X) (l : Stable X) : Ranked X := by
  have y := enclosed_ind OnReuse reuse_done reuse_step hh hb sz z v s r
  let f := action h b i j
  have up (x) (q : b≤x) : f x=x+(i-b) := by unfold f action;split_ifs <;> omega
  have lo : f h=j := by simp [f,action,hb]
  have top : f b=i := by rw [up _ le_rfl];omega
  have k : At h b f := ⟨⟨fun _ _=>if_pos (by omega),by omega,by rw [top];exact up⟩,
    by omega,by omega⟩
  have t := (y.2 f k).2.2
  rw [lo,top] at t
  have m : Reuse X H j B j B := by
    refine ⟨p,fun d=>⟨.seed d rfl,?_⟩⟩
    intro G g len rg u
    obtain rfl : G.length=d := by omega
    exact a G g rg (post w l u).1 (post w l u).2
  have out := t X H [] B B j w l hj ad .nil rfl eq (by simpa using rh) m
  rw [List.append_nil] at out
  rw [e] at out ⊢
  exact out .self

open Transform (PairStage pairHead pairHead_size newFrame frameAt runAt readFrame run_length)
open AstraA9 (w5)

theorem read_frame (a : PairStage P h j D c) : Ranked (readFrame P h D c j) := by
  let i := c+(3+2*j)
  let H := pairHead P h D c j
  let T := [w5 h (h+1) c i]
  let S := body h (h+1) c (Floor.bare (j+1))++T
  have eq : newFrame P h D c j =
      host P h++D++S++[pointRow h (h+1) c i (i+1)] := by
    unfold newFrame frameAt AstraA9.frame runAt
    rw [show c+(1+2*(j+1))=i by unfold i;omega,List.append_assoc (host P h++D)]
    rfl
  have u := a.frame_under
  rw [eq] at u
  have br := six_branch (S:=S) a.high a.address a.size a.inside a.receiver u
  have ux := sub u (under_call (br.call 0))
  rw [show host P h++D++S=H++T by unfold S;exact (List.append_assoc ..).symm] at ux
  have g := AstraA9.under_floor _ ux
  have hh := a.high
  have ad := a.address
  have bc := a.bounds.1
  have hi : h+1≤ i := by unfold i;omega
  have len : H.length+1=i := pairHead_size a.address a.size
  have uh : Under Floor.F H := floor_pre ux
    ((List.prefix_append ..).trans (List.prefix_append ..)) (by omega)
  have rh := a.earlier j le_rfl D c a.size a.inside a.receiver uh
  have gd := AstraA9.under_floor _ (floor_pre uh (List.prefix_append ..) (by simp [host];omega))
  have k : Interior H i T := root_interior (j+1) hh ad a.size a.inside
    (by rw [run_length];unfold i;omega)
  exact k.action_rank (by omega) len (by simp [T]) rh hh (by omega) hi
    (by simp [host];omega) a.inside gd.valid gd.stable a.receiver (i:=i+1) rfl rfl g.valid g.stable

theorem long_frame : Transform.LongFrame :=
  fun _ _ _ _ _ a _=>read_frame a

theorem over_frame : Transform.OverFrame := by
  intro n j _ D c a _ _ _
  exact a.lift.2.mp (bare_carries (j+1+1) a.high a.address a.start D c
    a.size a.inside a.receiver a.actual)

theorem insertions (n : ℕ) : Insertions (Floor.bare (n+1)) (5+2*n) :=
  floor_insertions.mp bo_ranked n (AstraA9.ranked_under floor_ranked (bare_under _).1)

#print axioms bare_carries
#print axioms Interior.action_rank
#print axioms read_frame
#print axioms long_frame
#print axioms over_frame
#print axioms insertions
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param

