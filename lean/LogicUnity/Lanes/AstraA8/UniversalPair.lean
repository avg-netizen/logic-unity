import LogicUnity.Lanes.AstraA8.UniversalCall

/-! Use an enclosed receiver at the old level and a W6 at the new
one. The number of pairs at the two levels can be chosen separately. -/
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
open Param (World Persistent Level Block)
open RawAffineTransient
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch)
variable {w : World} {l : Level w} {t : R}

def AtWorld (w : World) : Test :=
  fun h b E=>∀ x,w.top x<h → Param.Red w x h b E

theorem in_world (a : Mobile (AtWorld w) h b D) (x : w.Ctx) :
    Block w x h b D := by
  refine ⟨a.1,fun y f m=>?_⟩
  have hh := (w.high _).trans_lt m.pos
  have g := (a.2 _ (show At h b f from ⟨m.toMove,hh,m.lt⟩))
  refine ⟨?_,g.2 _ m.pos⟩
  intro r hr
  exact ⟨fun v hv=>by have := (g.1 r hr).1 v hv;omega,(g.1 r hr).2⟩

theorem world_closed (w : World) : AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Closed (AtWorld w) := by
  constructor
  · exact fun h b x _ A r=>r.1 _ _ _
  intro h b E e x _
  apply Param.Red.step
  intro U _ ad v s
  obtain ⟨q,br,t⟩ := e U ad v s
  refine ⟨q,br,fun m=>?_⟩
  obtain ⟨F,n,eq,k⟩ := t m
  exact ⟨F,n,eq,in_world k x⟩

theorem good_block (a : Good h b D) (w : World) (x : w.Ctx) :
    Block w x h b D :=
  in_world ⟨a.1,fun _ m=>⟨(a.2 _ m).1,(a.2 _ m).2 _ (world_closed w)⟩⟩ x

theorem relative_root (hi : 3< i) (P : Pat) : Relative P i [rt i] := by
  have a := strong_root hi
  refine ⟨a.1,fun d W _ ad r u=>?_⟩
  have g := AstraA9.under_floor _ u
  exact a.2 d W ad g.valid g.stable r

def twinBody (h b c k n : ℕ) :=
  let i := c+(1+2*k)
  body h b c (Floor.bare k)++([w5 h b c i]++
    ([w6 h b c i (i+1)]++body i (i+1) (i+2) (Floor.bare n)))

theorem twin_stem (per : Persistent w) (l : Level w) (k n) :
    Param.Stem w l.prev l.h l.b l.c (twinBody l.h l.b l.c k n) := by
  let i := l.c+(1+2*k)
  have s := Param.bare_acts k w per l.prev l.h l.b l.c
  have t := Param.bare_acts n w.push (Param.push_persistent w) l i (i+1) (i+2)
  have y := (Param.root per l i).child ((t.get (Param.node per l i (i+1)) rfl)) rfl
  apply y.get s
  have eq := body_len (bare_under k).2.1 l.h l.b l.c
  have len := body_len (bare_under k).2.1 l.h (l.h+1) l.c
  rw [run_length] at len
  unfold i
  omega

theorem Relative.twin (a : Relative P h T) (hi : max 3 P.length<h)
    (ad : h+T.length=b) (sz : b+D.length=c) (d : Block (archive P) () h b D) (k n) :
    Relative P h (T++(D++twinBody h b c k n)) := by
  let l : Level (archive P) :=
    ⟨(),h,b,c,hi,by have := a.1;omega,by have := d.1;omega⟩
  exact a.block hi ad ((twin_stem (archive_per P) l k n).get d sz)

theorem twin_rank (hh : 3<h) (ad : P.length+1=h) (sz : h+1+D.length=c)
    (d : Good h (h+1) D) (r : Ranked P) (k n)
    (u : Under Floor.F (host P h++D++twinBody h (h+1) c k n)) :
    Ranked (host P h++D++twinBody h (h+1) c k n) := by
  unfold host at u ⊢
  rw [List.append_assoc,List.append_assoc] at u ⊢
  exact ((relative_root hh P).twin (by omega) rfl sz (good_block d _ _) k n).apply
    (List.prefix_refl _) ad r u

#print axioms in_world
#print axioms world_closed
#print axioms good_block
#print axioms relative_root
#print axioms twin_stem
#print axioms Relative.twin
#print axioms twin_rank
end LogicUnity.Lanes.AstraA8.Transform
