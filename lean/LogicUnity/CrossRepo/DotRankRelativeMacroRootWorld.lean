import LogicUnity.CrossRepo.DotRankRelativeMacroFace

/-! Mark the external root address in the world used to interpret a
unit. Its realization includes the actual rooted source interval,
without requiring the unit's pair to be independently rooted. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

structure DotRootLoc where
  loc : Loc
  root : ℕ
  above : loc.base < root

def DotRootLoc.real (x:DotRootLoc) (P:Pat):Prop :=
  ∃ (L:List ℕ) (V S:Pat), x.loc.base=L.headD x.loc.d.c ∧
      rooted L.length (.up x.loc.d) L S ∧ Site.real (.up x.loc.d) V ∧
      V.length+1=x.loc.d.c ∧ x.loc.d.c+S.length=x.root ∧ V++S<+:P

structure DotRootLoc.Mor (x y:DotRootLoc) (f:ℕ→ℕ):Prop where
  loc : Loc.Mor x.loc y.loc f
  root : f x.root=y.root

def dotRootWorld : World where
  Ctx:=DotRootLoc
  top:=DotRootLoc.root
  real:=DotRootLoc.real
  mor:=DotRootLoc.Mor
  high x:=by have :=x.loc.ord;have :=x.loc.le;have :=x.above;omega
  fix:=by
    intro x f h
    refine ⟨Loc.Mor.fixed x.loc (fun u hu=>h u ?_),h _ le_rfl⟩
    have :=x.loc.ord
    have :=x.loc.le
    have :=x.above
    rcases hu with h|h|h|h|h <;> omega
  comp:=fun a b=>⟨a.loc.comp b.loc,by simp [a.root,b.root]⟩

theorem dot_root_per : Persistent dotRootWorld := by
  rintro x U P ⟨L,V,S,b,rs,ctx,ad,si,pre⟩ ep
  exact ⟨L,V,S,b,rs,ctx,ad,si,pre.trans ep⟩

theorem DotRootLoc.real_loc {x:DotRootLoc} {P:Pat} (h:x.real P):x.loc.real P:=by
  obtain ⟨L,V,S,b,rs,ctx,ad,si,pre⟩:=h
  cases L with
  | nil=>
    exact ⟨V,[],ctx,ad,by simpa using b.symm,fun h=>absurd b.le (not_le.mpr h),(by simpa using (List.prefix_append V S).trans pre)⟩
  | cons p L=>
    obtain ⟨_,A,ap,al,ar⟩:=rooted_source rs (List.mem_cons_self ..)
    refine ⟨V,A,ctx,ad,by rw [b];exact al,fun _=>ar,?_⟩
    exact ((List.prefix_append_right_inj V).mpr ap).trans pre

theorem dot_root_view (x:DotRootLoc):View locWorld x.loc dotRootWorld x:=by
  refine ⟨fun u y=>u=y.loc,⟨?_,?_,?_⟩,rfl⟩
  · rintro u y rfl
    exact y.above.le
  · rintro u y P rfl h
    exact DotRootLoc.real_loc h
  · rintro u y z f rfl m
    exact ⟨z.loc,m.loc,rfl⟩

theorem dot_root_prior (x:DotRootLoc):View x.loc.d.M.world x.loc.d.x dotRootWorld x :=
  (loc_prior x.loc).trans (dot_root_view x)

theorem dot_root_node (x:DotRootLoc) (a j:ℕ):Block dotRootWorld x a j [node x.loc a j] :=
  (dot_root_view x).block (loc_node x.loc a j)

#print axioms dot_root_view
#print axioms dot_root_node
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
