import LogicUnity.CrossRepo.DotRankRelativeMacroFaceDelete
import LogicUnity.CrossRepo.DotRankRelativeMacroFaceReplay
/-! A relative unit may be followed by the eight-column face.
Above a nonempty stack the face deletes by a missing old base.
At the empty stack, its true source is replayed through the relative
node world. Neither case requires the relative pair to be rooted. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RoadRank.LinkFrame (RowsFit)

variable {K:DotMacroClass} {x:Loc} {i a j n:ℕ} {T D:Pat}

theorem dot_flex_rep_face
    (q:DotFlexRep K x i a T) (u:Block locWorld x a j D)
    (ad:a+T.length=j) (pos:0<T.length) (cut:j+D.length=n) :
    DotFlexRep K x i a (T++D++[dotRelativeFace x i a j n]) := by
  intro y f m t lty k w ik e gw
  rw [tr_add,←List.append_assoc]
  apply dot_flex_good_intro
  intro z L g R b lt mz tk root at'
  have ga:g (f a)=g k+w.length:=by rw [←e,tk.add]
  have tz:Tail a (g ∘ f):=t.comp (tk.after (by omega))
  have tm:=m.comp mz
  let a':ℕ:=(g ∘ f) a
  let j':ℕ:=(g ∘ f) j
  let n':ℕ:=(g ∘ f) n
  let i':ℕ:=g (f i)
  let T':Pat:=tr (g ∘ f) T
  let D':Pat:=tr (g ∘ f) D
  let W':Pat:=tr g w
  have aa:a'=g k+W'.length:=by rw [tr_len];exact ga
  have jj:j'=a'+T'.length:=by rw [show j'= (g ∘ f) j from rfl,←ad,tz.add,tr_len]
  have nn:n'=j'+D'.length:=by
    rw [show n'=(g ∘ f) n from rfl,←cut,(tz.after (by omega : a≤j)).add,tr_len]
  have pp:0<T'.length:=by simpa [T'] using pos
  have dd:0<D'.length:=by simpa [D'] using u.1
  have rp:=root.pos
  have ij:i' < a':=by change g (f i)<_;omega
  have aj:a' < j':=by omega
  have jn:j' < n':=by omega
  have zn:z.base < a':=by change z.base < g (f i) at lt;omega
  have qt:DotFlexRep K z i' a' T':=q.map tm tz
  have uu:Block locWorld z a' j' D':=u.map (show Map locWorld x z a j (g ∘ f) from ⟨tz.after (by omega),tm,zn,aj⟩)
  have gw':DotFlexGood K z i' (g k) W':=gw.map mz tk
  have ki:i' < g k:=by omega
  have qd:=dot_flex_rep_block qt uu jj.symm pp
  have A:= (qd.here lt ki aa.symm gw').here b lt root at'
  simp only [tr_add,tr_comp]
  rw [dot_relative_face_map tm (tz.after (by omega : a≤n))]
  change RowsFit z.base i' (g k) ((W'++(T'++D'))++[dotRelativeFace z i' a' j' n']) ∧ _
  refine ⟨A.1.append ?_,fun S rs si=>?_⟩
  · intro row hrow
    obtain rfl:=List.mem_singleton.mp hrow
    refine ⟨fun v hv=>?_,fun su=>?_⟩
    · simp only [dotRelativeFace,List.mem_cons,List.mem_nil_iff,or_false] at hv
      have :=z.ord
      have :=z.le
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · simp [dotRelativeFace,suitable] at su
  let P0:=S++(R++(W'++(T'++D')))
  have rich:AnchorRich (.up z.d) P0:=((rooted_usable _).rich ((rooted_usable _).close A.2 si rs))
  have hs:=rich.get
  have ord:=z.ord
  have le:=z.le
  change AnchorSound (.up z.d) (S++(R++((W'++(T'++D'))++[dotRelativeFace z i' a' j' n'])))
  rw [show S++(R++((W'++(T'++D'))++[dotRelativeFace z i' a' j' n']))=
      P0++[dotRelativeFace z i' a' j' n'] by simp only [P0,List.append_assoc]]
  refine ⟨hs.anchor.append _,?_,?_,?_⟩
  · intro row mr
    rcases List.mem_append.mp mr with old|new
    · exact hs.safe _ old
    obtain rfl:=List.mem_singleton.mp new
    refine ⟨?_,fun su=>?_⟩
    · change ∀ v∈(dotRelativeFace z i' a' j' n').1,v≤z.d.h∨z.d.b≤v
      simp [dotRelativeFace];omega
    · simp [dotRelativeFace,suitable] at su
  · intro row mr su
    rcases List.mem_append.mp mr with old|new
    · exact hs.high _ old su
    obtain rfl:=List.mem_singleton.mp new
    simp [dotRelativeFace,suitable] at su
  apply ready_internal rich (by change 2≤z.base;omega)
  intro V vi v s ca
  change V.length+1=z.d.c at vi
  by_cases empty:L=[]
  · have base:z.base=z.d.c:=by rw [b,empty];rfl
    have shape:dotRelativeFace z i' a' j' n'=faceRow (.up z.d) i' a' j' n':=by simp [dotRelativeFace,faceRow,base,Site.h,Site.b,Site.c]
    have source:=((rooted_usable _).rich rs)
    have pre:V++S<+:V++P0:=by simp [P0,List.append_assoc]
    have ci:z.d.c < i':=by omega
    have c:= (Double.call_of_high (Or.inr ⟨ij,shape⟩) (l:=.up z.d) ci aj jn
      source.get.high vi si pre v s ca)
    have replay:=dot_loc_face_replay source zn aj uu nn.symm
    have qnext:=dot_flex_rep_block qt replay jj.symm pp
    have endGood:= (qnext.here lt ki aa.symm gw').here b lt root at'
    have target:=((rooted_usable _).rich ((rooted_usable _).close endGood.2 si rs))
    refine ⟨_,?_,target⟩
    rw [c]
    simp only [P0,List.append_assoc]
  · have fail:=dot_relative_face_delete b empty rs vi si lt ij aj jn
      (D:=R++(W'++(T'++D')))
    have err:copied (V++P0++[dotRelativeFace z i' a' j' n'])=none:=by
      simpa only [P0,List.append_assoc] using fail
    rw [Raw.case] at ca
    split_ifs at ca <;> simp_all

#print axioms dot_flex_rep_face
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
