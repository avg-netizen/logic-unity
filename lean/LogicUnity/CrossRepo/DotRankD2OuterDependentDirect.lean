import LogicUnity.CrossRepo.DotRankD2OuterExcessRich

/-! A wide direct alias can be paid on a dependent two-aim prefix.
Only its exact predecessor chain is needed for the native read, and
the resulting excess stage has the independently checked rich proof. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
variable {K:DotMacroClass} {x:DotRootLoc} {h k b:ℕ} {S R W T:Pat} {r:Row×ℕ}

theorem dot_direct_two_aim_ready (base:x.loc.base=x.loc.d.c)
    (hh:x.root < h) (hb:h < b) (rs:rooted 0 (.up x.loc.d) [] S)
    (atI:x.loc.d.c+S.length=x.root) (root:DotFlexRoot K (.up x.loc.d) [] x.root R)
    (atK:k=x.root+R.length) (atH:k+W.length=h) (atB:h+T.length=b)
    (gw:DotFlexGood K x.loc x.root k W) (upper:DotFlexRep K x.loc x.root h T)
    (head:RootHead x.root T) (mode:DotLooseDirectMode (.up x.loc.d) [h,x.root] b r) :
    Ready (.up x.loc.d) (S++(R++W++T)++[r]) := by
  let l:=Site.up x.loc.d
  obtain ⟨X,pr,size,eq⟩:=mode
  subst r
  have next:=dot_excess0_rich base hh hb rs atI root atK atH atB gw upper
  apply ready_step
  intro V ctx pin valid stable
  change V.length+1=x.loc.d.c at pin
  let Z:=V++S++R++W++T
  let r:=dotRouteMacro X l [h,x.root] b
  have eq:V++(S++(R++W++T)++[r])=Z++[r]:=by simp only [Z,l,List.append_assoc]
  rw [eq] at valid stable ⊢
  have old:=dot_loose_native_per X V Z (pr.real.real ctx)
    (by simp only [Z,List.append_assoc];exact List.prefix_append ..)
  have pos:Z.length+1=b:=by
    change V.length+1=x.loc.d.c at pin
    simp only [Z,List.length_append];omega
  have edge0:predecessor Z l.c=l.b:=by
    have e:=((rooted_usable _).rich rs).get.anchor.predecessor pin
    have pe:V++S<+:Z:=((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)
    obtain ⟨U,hu⟩:=pe
    unfold predecessor at *
    rwa [←hu,List.getD_append _ _ _ _ (by change x.loc.d.c-1<(V++S).length; simp;have :=((rooted_usable _).rich rs).pos;omega)]
  have edge1:predecessor Z x.root=l.c:=by
    have pq:V++S++R<+:Z:=(List.prefix_append ..).trans (List.prefix_append ..)
    exact root.head.edge (by change (V++S).length+1=x.root;simp only [List.length_append];omega) pq
  have edge2:predecessor Z h=x.root:=
    head.edge (by simp only [List.length_append];omega) (List.prefix_refl _)
  have edges:Edges Z l.c [h,x.root]:=⟨edge2,edge1,trivial⟩
  have ord:[h,x.root].Pairwise (fun a b=>b < a):=by simp [hh]
  have early:∀ u∈[h,x.root],l.c < u:=by
    intro u hu
    have :=x.above
    simp at hu
    rcases hu with rfl|rfl <;> change x.loc.d.c < _ <;> omega
  have br:=dot_loose_route_macro_read_edges old pos ord early edges edge0 size
    (by have :=x.loc.ord;have :=x.above;omega) valid
    (stable_prefix valid stable (List.prefix_append ..))
  refine ⟨_,br,fun _=>⟨_,?_,next⟩⟩
  simp only [Z,l,List.append_assoc]

#print axioms dot_direct_two_aim_ready
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
