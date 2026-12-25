import LogicUnity.CrossRepo.DotRankD2OuterFaceAnchor
import LogicUnity.CrossRepo.DotRankRelativeMacroRootUnits

/-! The zero-prepared-column excess return for a dependent upper pair.
Instead of treating the second aim as independently rooted, sample the
relative root and retain the actual source proof only for the lower
interval that is really copied. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
variable {x:DotRootLoc} {h b:ℕ} {D:Pat} {g:ℕ→ℕ}

theorem dot_excess0_block (hh:x.root < h) (hb:h < b)
    (q:Allows (rooted 0) (.up x.loc.d) [] x.root D)
    (fixed:∀ u,u < x.loc.d.h → g u=u)
    (fh:g x.loc.d.h=h) (fb:g x.loc.d.b=b) (fc:g x.loc.d.c=b+1)
    (fi:g x.root=b+2) (t:Tail x.root g) :
    Block dotRootWorld x h b
      ([node x.loc h b]++([dotRelativeFace x.loc x.root h b (b+1)]++tr g D)) := by
  let start := [dotRelativeFace x.loc x.root h b (b+1)]
  have body : Stem dotRootWorld x h b (b+1) (start++tr g D) := by
    refine ⟨by simp [start],fun y f mv Read cut base=>?_⟩
    change DotRootLoc at y
    have rel:DotRootLoc.Mor x y f:=mv.rel
    let cc:=f (b+1)
    let d':Deck:=⟨sample dot_root_per y,[],f h,f b,cc,mv.pos,mv.lt,mv.bc⟩
    let e:=Site.up d'
    have seed:AnchorRich e [dotRelativeFace y.loc y.root (f h) (f b) cc]:=
      dot_root_face_anchor y mv.pos mv.lt mv.bc
    have t':Tail (g x.root) f:=mv.toTail.after (by omega)
    have tail:=t.comp t'
    have pr:Prior (.up x.loc.d) e (f∘g):=by
      obtain ⟨u,s,r⟩:=prior_comp (prior_fix x.loc.d (f:=g) fixed) rel.loc.prior
      exact ⟨u,s,r.trans ((dot_root_prior y).trans (visit_view dot_root_per y []))⟩
    have move:Across (.up x.loc.d) e (f∘g):=
      ⟨pr,by change f (g x.loc.d.h)=f h;rw [fh],
        by change f (g x.loc.d.b)=f b;rw [fb],
        by change f (g x.loc.d.c)=cc;rw [fc]⟩
    have froot:(f∘g) x.root=e.c+1:=by
      change f (g x.root)=f (b+1)+1
      rw [fi,show b+2=(b+1)+1 by omega,mv.toTail.add]
    have snd:=q.2 e (f∘g) move tail (by rw [froot];omega) (by simp)
      [dotRelativeFace y.loc y.root (f h) (f b) cc] (by rw [froot];simp)
      ⟨rfl,seed⟩
    rw [tr_add,tr_comp]
    rw [show tr f start=[dotRelativeFace y.loc y.root (f h) (f b) cc] by
      rw [show start=[dotRelativeFace x.loc x.root h b (b+1)] from rfl,
        dot_relative_face_map rel.loc mv.toTail,rel.root]]
    have ok : Clear (f h) (f b) (Read++([dotRelativeFace y.loc y.root (f h) (f b) cc]++tr (f∘g) D)) :=
      fun r hr=> (List.mem_append.mp hr).elim ((base.get mv.pos mv.lt).1 r) (snd.safe r)
    have ret:=reflect_red dot_root_per y (snd.ready Read cut ((visit_view dot_root_per y []).block base))
    exact ⟨ok,ret⟩
  exact body.get (dot_root_node x h b) rfl

#print axioms dot_excess0_block
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
