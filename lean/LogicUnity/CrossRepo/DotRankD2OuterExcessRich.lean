import LogicUnity.CrossRepo.DotRankD2OuterExcessReady
import LogicUnity.CrossRepo.DotRankD2OuterNativeEdges

/-! The dependent native excess stage is portable under every Across
move at the original receiver. It now supplies a genuine mobile
AnchorRich certificate for use by earlier single-call branches. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
variable {K:DotMacroClass} {x:DotRootLoc} {h k b:ℕ} {S R W T:Pat}

theorem dot_excess0_sound (base:x.loc.base=x.loc.d.c)
    (hh:x.root < h) (hb:h < b) (rs:rooted 0 (.up x.loc.d) [] S)
    (atI:x.loc.d.c+S.length=x.root) (root:DotFlexRoot K (.up x.loc.d) [] x.root R)
    (atK:k=x.root+R.length) (atH:k+W.length=h) (atB:h+T.length=b)
    (gw:DotFlexGood K x.loc x.root k W) (upper:DotFlexRep K x.loc x.root h T) :
    AnchorSound (.up x.loc.d) (S++(R++W++T)++proposedStage (.up x.loc.d) [h,x.root] b 0) := by
  have ik:x.root < k:=by have :=root.pos;omega
  have q:DotFlexGood K x.loc x.root k (W++T):=upper.here x.above ik atH gw
  have cert:=((rooted_usable _).rich ((rooted_usable _).close (q.here (L:=[]) base x.above root atK).2 atI rs)).get
  have eq:S++(R++W++T)=S++(R++(W++T)):=by simp only [List.append_assoc]
  rw [←eq] at cert
  have ready:=dot_excess0_ready base hh hb rs atI root atK atH atB gw upper
  have stage:proposedStage (.up x.loc.d) [h,x.root] b 0=
      [([x.loc.d.h,x.loc.d.b,x.loc.d.c,h,b,b+1],3),
       ([x.loc.d.h,x.loc.d.b,x.loc.d.c,x.root,h,b,b+1,b+2],4),
       ([x.loc.d.h,x.loc.d.b,x.loc.d.c,x.root,h,b,b+1,b+2,b+3],4)]:=rfl
  refine ⟨cert.anchor.append _,?_,?_,ready⟩
  · intro t ht
    rcases List.mem_append.mp ht with old|new
    · exact cert.safe t old
    rw [stage] at new
    simp only [List.mem_cons,List.not_mem_nil,or_false] at new
    have :=x.loc.ord
    have :=x.above
    rcases new with rfl|rfl|rfl
    all_goals constructor
    all_goals first
      | (intro u mu; simp only [List.mem_cons,List.not_mem_nil,or_false] at mu;
          rcases mu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
      | (simp [suitable,gapLo,gapHi,Site.h,Site.b,fromEnd] <;> omega)
  · intro t ht su
    rcases List.mem_append.mp ht with old|new
    · exact cert.high t old su
    rw [stage] at new
    simp only [List.mem_cons,List.not_mem_nil,or_false] at new
    have :=x.loc.ord
    have :=x.above
    rcases new with rfl|rfl|rfl <;> simp [suitable,gapHi,fromEnd,Site.c] at su ⊢ <;> omega

theorem dot_excess0_rich (base:x.loc.base=x.loc.d.c)
    (hh:x.root < h) (hb:h < b) (rs:rooted 0 (.up x.loc.d) [] S)
    (atI:x.loc.d.c+S.length=x.root) (root:DotFlexRoot K (.up x.loc.d) [] x.root R)
    (atK:k=x.root+R.length) (atH:k+W.length=h) (atB:h+T.length=b)
    (gw:DotFlexGood K x.loc x.root k W) (upper:DotFlexRep K x.loc x.root h T) :
    AnchorRich (.up x.loc.d) (S++(R++W++T)++proposedStage (.up x.loc.d) [h,x.root] b 0) := by
  intro o f ac t
  cases o with
  | start=>exact False.elim ac.prev
  | up d=>
    have ir:x.loc.d.c < x.root:=by have :=x.above;omega
    have fc:f x.loc.d.c=d.c:=ac.c
    change Tail x.loc.d.c f at t
    have bot:d.c < f x.root:=by rw [←fc];have :=t.up _ ir.le;have :=t.le;omega
    let y:DotRootLoc:=⟨⟨d,d.c,le_rfl⟩,f x.root,bot⟩
    have m:Loc.Mor x.loc y.loc f:=by
      refine ⟨ac.prev,ac.h,ac.b,?_,fun u=>False.elim (by omega)⟩
      change f x.loc.base=d.c
      rw [base];exact ac.c
    have iK:x.root≤k:=by omega
    have iH:x.root≤h:=hh.le
    have kH:k≤h:=by omega
    have iB:x.root≤b:=by omega
    have tk:Tail k f:=t.after (ir.le.trans iK)
    have ti:Tail x.root f:=t.after ir.le
    have th:Tail h f:=ti.after iH
    have tb:Tail b f:=ti.after iB
    have adI:d.c+(tr f S).length=f x.root:=by rw [tr_len,←fc,←t.add,atI]
    have adK:f k=y.root+(tr f R).length:=by rw [tr_len,atK,ti.add]
    have adH:f k+(tr f W).length=f h:=by rw [tr_len,←tk.add,atH]
    have adB:f h+(tr f T).length=f b:=by rw [tr_len,←th.add,atB]
    have hH:y.root < f h:=by change f x.root < f h;rw [←show x.root+(h-x.root)=h by omega,ti.add];omega
    have hB:f h < f b:=by rw [←show h+(b-h)=b by omega,th.add];omega
    have sr:rooted 0 (.up d) [] (tr f S):=by simpa using rooted_map rs ac t
    have rr:DotFlexRoot K (.up d) [] y.root (tr f R):=by simpa using root.map ac ti
    rw [tr_add,tr_add,tr_add,tr_add,proposedStage_map ac tb]
    change AnchorSound (.up d) ((tr f S)++(tr f R++tr f W++tr f T)++proposedStage (.up d) [f h,y.root] (f b) 0)
    exact dot_excess0_sound (x:=y) rfl hH hB sr adI rr adK adH adB (gw.map m tk) (upper.map m th)

#print axioms dot_excess0_sound
#print axioms dot_excess0_rich
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
