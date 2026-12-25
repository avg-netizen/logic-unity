import LogicUnity.CrossRepo.DotIClosurePositiveRepairLimitGraph

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {p q r a b x y z d:Ω} {P Q:List (Ω×Ω)}
variable {l n:ℕ} {W:List Ω}

/-- FINITE marker completion of the infinite ladder.
A true native edge from a pinned old receiver carries an upper
cap for the new limiting image. A true outgoing edge at the
response limit, together with an inactive last band of the
request limit, forces the opposite inequality. Both tests can
be loaded in the SAME original finite reflection. -/
theorem limit_ladder_two_markers {A B:ℕ→Ω} (L:LadderRefl p r P A B)
    (cof:∀ t<x,∃ n,t<A n) (low:∀ n,B n<y)
    {u v w s t c:Ω} (pin:(u,v)∈P)
    (N:¬PosCoreI u) (cap:reachBound reg u≤stepUp reg x)
    (upper:Fact [v,y,w] 1) (wr:w<r)
    (lower:Fact [y,s,t] 1) (tr:t<r)
    (cx:c<x)
    (inactive:∀ k,c<k→k<x→∀ m n,¬Fact [k,m,n] 1) :
    LimitLadderRefl p r P A B x y := by
  classical
  intro F FL
  obtain ⟨i,ci⟩:=cof c cx
  let G:=F∪{v,y,w,s,t,B i}
  have Y:=triple_shape upper
  have Z:=triple_shape lower
  have gl:∀ k∈G,k<r:=by
    intro k hk
    rcases Finset.mem_union.mp hk with h|h
    · exact FL _ h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with e|e|e|e|e|e
    · exact e ▸ Y.1.trans (Y.2.trans wr)
    · exact e ▸ Y.2.trans wr
    · exact e ▸ wr
    · exact e ▸ Z.2.trans tr
    · exact e ▸ tr
    · exact e ▸ (low i).trans (Y.2.trans wr)
  obtain ⟨f,M,fix,pins,ladder,keep⟩:=L G gl
  have inc:∀ k∈F,k∈G:=fun _ h=>Finset.mem_union_left _ h
  have fv:f v=u:=pins _ pin (by simp [G])
  have FU:=keep [v,y,w] 1 ⟨upper,by simp [Y.1.trans (Y.2.trans wr),Y.2.trans wr,wr]⟩
    (by simp [G])
  have upper':Fact [u,f y,f w] 1:=by simpa [fv] using FU.1
  have reach:Reach u (f y):=triple upper'
  have uy:f y<reachBound reg u:=((global_reach_iff reg N).mp reach).2
  have fyx:f y≤x:=le_of_not_gt (fun H=>((cov_step reg x).2 H) (uy.trans_le cap))
  have bi:f (B i)=A i:=ladder i (by simp [G])
  have cf:c<f y:=ci.trans (bi.symm.trans_lt (M _ (by simp [G]) _ (by simp [G]) (low i)))
  have FL':=keep [y,s,t] 1 ⟨lower,by simp [Z.1.trans (Z.2.trans tr),Z.2.trans tr,tr]⟩
    (by simp [G])
  have xfy:x≤f y:=le_of_not_gt (fun H=>inactive _ cf H _ _ (by simpa using FL'.1))
  have fy:f y=x:=le_antisymm fyx xfy
  refine ⟨f,fun a ha b hb ab=>M _ (inc _ ha) _ (inc _ hb) ab,
    fun a ha ap=>fix _ (inc _ ha) ap,?_,fun n hn=>ladder _ (inc _ hn),
    fun zs l T sub=>keep _ _ T (fun k hk=>inc _ (sub _ hk))⟩
  intro v mem hv
  rcases List.mem_append.mp mem with e|e
  · exact pins _ e (inc _ hv)
  obtain rfl:=List.mem_singleton.mp e
  exact fy

/-- The same forcing mechanism works even when the response
limit has no outgoing edge: a late incoming origin instead
suffices, if every possible transported origin in the final
request band is prohibited from reaching any point below x. -/
theorem limit_ladder_incoming_markers {A B:ℕ→Ω} (L:LadderRefl p r P A B)
    (cof:∀ t<x,∃ n,t<A n) (low:∀ n,B n<y)
    {u v w c:Ω} (pin:(u,v)∈P)
    (N:¬PosCoreI u) (cap:reachBound reg u≤stepUp reg x)
    (upper:Fact [v,y,w] 1) (wr:w<r) (cx:c<x)
    (nonsparse:¬Sparse y) (yr:stepUp reg y<r)
    (no:∀ k,c<k→k<x→∀ m n,m<x→¬Fact [k,m,n] 1) :
    LimitLadderRefl p r P A B x y := by
  classical
  intro F FL
  obtain ⟨i,ci⟩:=cof c cx
  have J:¬∀ z<y,(∀ w∈({B i}:Finset Ω),w<z)→∀ q,¬Fact [z,y,q] 1:=
    fun H=>nonsparse ⟨{B i},by simp [low i],H⟩
  push Not at J
  obtain ⟨z,zy,K,t,T⟩:=J
  have lower:Fact [z,y,stepUp reg y] 1:=triple_drop T (cov_step reg y)
  let G:=F∪{v,y,w,z,stepUp reg y,B i}
  have Y:=triple_shape upper
  have gl:∀ k∈G,k<r:=by
    intro k hk
    rcases Finset.mem_union.mp hk with h|h
    · exact FL _ h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with e|e|e|e|e|e
    · exact e ▸ Y.1.trans (Y.2.trans wr)
    · exact e ▸ Y.2.trans wr
    · exact e ▸ wr
    · exact e ▸ zy.trans (Y.2.trans wr)
    · exact e ▸ yr
    · exact e ▸ (low i).trans (Y.2.trans wr)
  obtain ⟨f,M,fix,pins,ladder,keep⟩:=L G gl
  have inc:∀ k∈F,k∈G:=fun _ h=>Finset.mem_union_left _ h
  have fv:f v=u:=pins _ pin (by simp [G])
  have FU:=keep [v,y,w] 1 ⟨upper,by simp [Y.1.trans (Y.2.trans wr),Y.2.trans wr,wr]⟩
    (by simp [G])
  have upper':Fact [u,f y,f w] 1:=by simpa [fv] using FU.1
  have reach:Reach u (f y):=triple upper'
  have uy:f y<reachBound reg u:=((global_reach_iff reg N).mp reach).2
  have fyx:f y≤x:=le_of_not_gt (fun H=>((cov_step reg x).2 H) (uy.trans_le cap))
  have bi:f (B i)=A i:=ladder i (by simp [G])
  have cf:c<f z:=ci.trans (bi.symm.trans_lt (M _ (by simp [G]) _ (by simp [G]) (K _ (by simp))))
  have fzy:f z<f y:=M _ (by simp [G]) _ (by simp [G]) zy
  have FL':=keep [z,y,stepUp reg y] 1
    ⟨lower,by simp [zy.trans (Y.2.trans wr),Y.2.trans wr,yr]⟩ (by simp [G])
  have xfy:x≤f y:=le_of_not_gt (fun H=>no _ cf (fzy.trans H) _ _ H (by simpa using FL'.1))
  have fy:f y=x:=le_antisymm fyx xfy
  refine ⟨f,fun a ha b hb ab=>M _ (inc _ ha) _ (inc _ hb) ab,
    fun a ha ap=>fix _ (inc _ ha) ap,?_,fun n hn=>ladder _ (inc _ hn),
    fun zs l T sub=>keep _ _ T (fun k hk=>inc _ (sub _ hk))⟩
  intro v mem hv
  rcases List.mem_append.mp mem with e|e
  · exact pins _ e (inc _ hv)
  obtain rfl:=List.mem_singleton.mp e
  exact fy

#print axioms limit_ladder_two_markers
#print axioms limit_ladder_incoming_markers
end LogicUnity.CrossRepo.DotIClosurePositiveRepair