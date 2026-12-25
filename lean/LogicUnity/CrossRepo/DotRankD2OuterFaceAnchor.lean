import LogicUnity.CrossRepo.DotRankD2OuterFaceExtend

/-! A relative face can serve as an actual saved receiver's seed, even
when the enclosing source root is a dependent rather than an independently
rooted role. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

theorem dot_root_face_anchor (x:DotRootLoc) {i j k:ℕ}
    (hi:x.root < i) (ij:i < j) (jk:j < k) :
    let e : Deck := ⟨sample dot_root_per x,[],i,j,k,hi,ij,jk⟩
    AnchorRich (.up e) [dotRelativeFace x.loc x.root i j k] := by
  intro e o f a t
  cases o with
  | start => exact False.elim a.prev
  | up d =>
    obtain ⟨p,prev,proj⟩:=a.prev
    have mv:dotRootWorld.mor x (visit dotRootWorld x p) f:=prev
    let y:DotRootLoc:=visit dotRootWorld x p
    have rel:DotRootLoc.Mor x y f:=mv
    have translated:tr f [dotRelativeFace x.loc x.root i j k]=
        [dotRelativeFace y.loc y.root d.h d.b d.c]:=by
      rw [dot_relative_face_map rel.loc (show Tail k f from t),rel.root,
        show f i=d.h from a.h,show f j=d.b from a.b,show f k=d.c from a.c]
    have view:View dotRootWorld y d.M.world d.x:= (visit_view dot_root_per x p).trans proj
    rw [translated]
    refine ⟨⟨_,[],rfl,rfl⟩,?_,?_,?_⟩
    · intro r mr
      obtain rfl:=List.mem_singleton.mp mr
      have top:y.root < d.h:=view.size.trans_lt d.hh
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
      exact ((dot_root_face_extend_in (w:=d.M.world) (z:=d.x) d.M.per view block cut).get d.hh d.hb).2

#print axioms dot_root_face_anchor
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
