import LogicUnity.CrossRepo.DotRankRelativeMacroUnits
import LogicUnity.CrossRepo.WideCleanupLocal

/-! The face cannot read a nonempty rooted stack's newest source.
Its first row necessarily cites the prior base, which is absent from
the eight columns. Hence the actual raw case is deletion. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

def dotRelativeFace (x:Loc) (i j k n:ℕ) : Row×ℕ :=
    ([x.d.h,x.d.b,x.base,i,j,k,n,n+1],4)

theorem dot_relative_face_map {x y:Loc} {f:ℕ→ℕ} {i j k n:ℕ}
    (m:Loc.Mor x y f) (t:Tail n f) :
    tr f [dotRelativeFace x i j k n]=[dotRelativeFace y (f i) (f j) (f k) (f n)] := by
  simp [dotRelativeFace,tr,mapRow,m.h,m.b,m.base,t.add]

theorem dot_relative_face_delete {x:Loc} {L:List ℕ} {i j k n:ℕ} {V S D:Pat}
    (b:x.base=L.headD x.d.c) (nonempty:L≠[]) (rs:rooted L.length (.up x.d) L S)
    (vi:V.length+1=x.d.c) (si:x.d.c+S.length=i)
    (bi:x.base < i) (ij:i < j) (jk:j < k) (kn:k < n) :
    copied (V++S++D++[dotRelativeFace x i j k n])=none := by
  cases L with
  | nil=>contradiction
  | cons p L=>
    obtain ⟨cp,low,A,B,rfl,ad,rs,al,head⟩:=rs
    change x.d.c+A.length=p at ad
    have pbase:p=x.base:=b.symm
    have oldlow:x.d.c≤L.headD x.d.c:=(base_of_rooted rs).1
    have oldhi:L.headD x.d.c < p:=by
      cases L with
      | nil=>exact cp
      | cons v L=>exact low v (by simp)
    obtain ⟨r,W,rfl,sz,eq⟩:=head
    change fromEnd r.1 3=L.headD x.d.c at eq
    have mem:L.headD x.d.c∈r.1:=by
      rw [←eq,fromEnd,List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    have o:=x.ord
    have pref:(V++A).length+1=x.base:=by rw [List.length_append,←pbase];omega
    have ln:(r::W).length=i-x.base:=by
      rw [List.length_append] at si
      omega
    rw [show V++(A++r::W)++D++[dotRelativeFace x i j k n]=
        (V++A)++(r::W)++D++[dotRelativeFace x i j k n] by simp only [List.append_assoc]]
    unfold dotRelativeFace
    apply WideCleanupLocal.copied_block_missing
    · simp
    · exact pref
    · exact ln
    · have :=x.le;omega
    refine ⟨r,by simp,L.headD x.d.c,mem,?_,?_,?_⟩
    · change x.d.h≤_;omega
    · change _ < x.base;omega
    · simp only [List.mem_cons,List.mem_nil_iff,or_false]
      omega

#print axioms dot_relative_face_delete
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
