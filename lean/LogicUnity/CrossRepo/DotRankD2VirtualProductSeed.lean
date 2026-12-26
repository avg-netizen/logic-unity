import LogicUnity.CrossRepo.DotRankD2VirtualReplacement
import LogicUnity.CrossRepo.DotRankD2OuterFaceAnchor

/-! The dependent relative-face seed remains portable when the
new deck also remembers additional donor rows. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

theorem root_face_anchor_in {w:World} {z:w.Ctx} {x:DotRootLoc}
    (per:Persistent w) (view:View dotRootWorld x w z) {i j k:ℕ}
    (hi:w.top z < i) (ij:i < j) (jk:j < k) :
    let e : Deck := ⟨sample per z,[],i,j,k,hi,ij,jk⟩
    AnchorRich (.up e) [dotRelativeFace x.loc x.root i j k] := by
  intro e o f a t
  cases o with
  | start => exact False.elim a.prev
  | up d =>
    obtain ⟨p,prev,proj⟩:=a.prev
    have mv:w.mor z (visit w z p) f:=prev
    obtain ⟨y,rel,projection⟩:=view.back mv
    change DotRootLoc.Mor x y f at rel
    have translated:tr f [dotRelativeFace x.loc x.root i j k]=
        [dotRelativeFace y.loc y.root d.h d.b d.c]:=by
      rw [dot_relative_face_map rel.loc (show Tail k f from t),rel.root,
        show f i=d.h from a.h,show f j=d.b from a.b,show f k=d.c from a.c]
    have view':View dotRootWorld y d.M.world d.x:=
      projection.trans ((visit_view per z p).trans proj)
    rw [translated]
    refine ⟨⟨_,[],rfl,rfl⟩,?_,?_,?_⟩
    · intro r mr
      obtain rfl:=List.mem_singleton.mp mr
      have top:y.root < d.h:=view'.size.trans_lt d.hh
      have :=y.loc.ord
      have :=y.loc.le
      have :=y.above
      have :=d.hb
      have :=d.bc
      constructor
      · change ∀ u∈[y.loc.d.h,y.loc.d.b,y.loc.base,y.root,d.h,d.b,d.c,d.c+1],u≤d.h∨d.b≤u
        intro u mu
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mu
        rcases mu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · simp [dotRelativeFace,suitable]
    · intro r mr su
      obtain rfl:=List.mem_singleton.mp mr
      simp [dotRelativeFace,suitable] at su
    · intro D cut block
      exact ((dot_root_face_extend_in (w:=d.M.world) (z:=d.x) d.M.per view' block cut).get d.hh d.hb).2

#print axioms root_face_anchor_in
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
