import LogicUnity.CrossRepo.DotRankRelativeMacroGood
import LogicUnity.CrossRepo.DotRankMovingHeaderPairAlias

/-! Relative pair aliases are discharged by their literal pair branch.
The paired root is still permitted to be a single macro row. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RoadRank.LinkFrame (RowsFit)

variable {K:DotMacroClass} {J:DotPairClass} {x:Loc} {i k n:ℕ} {W:Pat} {r:Row×ℕ}

theorem dot_flex_good_pair_alias (q:DotFlexGood K x i k W) (a:k+W.length=n)
    (p:J.mode (.up x.d) x.base i n r) :
    DotFlexGood K x i k (W++[r]) := by
  apply dot_flex_good_intro
  intro y L f R b lt m t root at'
  obtain ⟨ft,al⟩:=q y L f R b lt m t root at'
  have fn:f n=f k+(tr f W).length:=by rw [←a,t.add,tr_len]
  have tn:Tail n f:=t.after (by omega)
  have ini:f i < f n:=by have :=root.pos;omega
  have mode:J.mode (.up y.d) y.base (f i) (f n) (mapRow f r):=by
    have h:=J.rebase p m.prior m.h m.b tn
    rwa [m.base] at h
  have spt:=J.support mode y.le lt ini
  change ∀ u∈(mapRow f r).1,u≤f n+1 ∧ (u<y.d.h ∨ u=y.d.h ∨ u=y.d.b ∨ u=y.base ∨ u=f i ∨ f n≤u) at spt
  have nev:=J.even mode
  have lit:=dot_flex_good_pair q a y L f R b lt m t root at'
  have pm:tr f [Stages.pair x.base i n]=[Stages.pair y.base (f i) (f n)]:=by
    simp [tr,Stages.pair,mapRow,m.base,tn.add]
  rw [tr_add,pm] at lit
  rw [tr_add,show tr f [r]=[mapRow f r] from rfl]
  refine ⟨ft.append ?_,fun S rs ad=>?_⟩
  · intro z hz
    obtain rfl:=List.mem_singleton.mp hz
    refine ⟨fun u hu=>?_,fun su=>False.elim (by rw [nev] at su;contradiction)⟩
    rcases (spt u hu).2 with h|h|h|h|h|h
    · exact .inl (by have :=y.ord;have :=y.le;omega)
    · exact .inl (by have :=y.ord;have :=y.le;omega)
    · exact .inl (by have :=y.ord;have :=y.le;omega)
    · exact .inl h.le
    · exact .inr (.inl h)
    · exact .inr (.inr (by omega))
  have hr:=((rooted_usable _).rich ((rooted_usable _).close al ad rs)).get
  have nxt:=((rooted_usable _).rich ((rooted_usable _).close lit.2 ad rs))
  rw [show S++(R++(tr f W++[mapRow f r]))=
       (S++(R++tr f W))++[mapRow f r] by simp only [List.append_assoc]]
  refine ⟨hr.anchor.append _,?_,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with old|new
    · exact hr.safe _ old
    obtain rfl:=List.mem_singleton.mp new
    refine ⟨fun v hv=>?_,fun su=>False.elim (by rw [nev] at su;contradiction)⟩
    change v≤y.d.h ∨ y.d.b≤v
    rcases (spt v hv).2 with h|h|h|h|h|h <;>
      have :=y.ord <;> have :=y.le <;> omega
  · intro z hz su
    rcases List.mem_append.mp hz with old|new
    · exact hr.high _ old su
    obtain rfl:=List.mem_singleton.mp new
    rw [nev] at su
    contradiction
  by_cases equal : mapRow f r=Stages.pair y.base (f i) (f n)
  · rw [equal]; simp only [List.append_assoc]
    exact nxt.get.ready
  apply ready_step
  intro V ctx loc valid stable
  let P:=V++(S++(R++tr f W))
  have loc':V.length+1=y.d.c:=loc
  have pin:P.length+1=f n:=by simp only [P,List.length_append]; change V.length+1=y.d.c at loc; omega
  rw [←List.append_assoc] at valid stable ⊢
  change Valid (P++[mapRow f r]) at valid
  change Stable (P++[mapRow f r]) at stable
  rcases J.read mode y.le lt ini ctx (List.prefix_append ..) pin valid stable with eq|br
  · exact False.elim (equal eq)
  · exact ⟨_,br,fun _=>⟨_,by simp only [P,List.append_assoc],nxt⟩⟩

#print axioms dot_flex_good_pair_alias
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
