import LogicUnity.Lanes.AstraA7.OrbitRootedIntervals

/-! A wider rooted world still exposes its earliest
ordinary W10 action without discarding the upper frames. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy RawThreePairFirst
open LogicUnity.Lanes.AstraA
theorem StackMark.root_donor_view {x : DonorMark} {y : StackMark}
    (same : x.mark.site=y.site) (suffix : ∃ H,y.aims=H++[x.stop,x.mark.aim]) :
    View donorWorld x rootStackWorld y := by
  let rel := fun x : DonorMark => fun y : StackMark=> x.mark.site=y.site ∧ ∃ H,y.aims=H++[x.stop,x.mark.aim]
  refine ⟨rel,⟨?_,?_,?_⟩,same,suffix⟩
  · rintro x y ⟨same,H,eq⟩
    change x.stop≤y.aims.headD y.site.c
    apply y.mem_bound
    simp [eq]
  · rintro x y U ⟨same,H,eq⟩ ⟨V,S,v,sz,lev,pre⟩
    rw [eq] at lev
    obtain ⟨P,p,q⟩ := rooted_drop_newer H lev
    change rooted 2 y.site [x.stop,x.mark.aim] P at q
    obtain ⟨_,_,A,T,rfl,enter,v,_,_⟩ := q
    obtain ⟨_,_,B,D,rfl,ad,seed,allow,_⟩ := v
    have ps : V++B++D<+:U := by
      rw [List.append_assoc]
      exact ((List.prefix_append_right_inj _).mpr ((List.prefix_append (B++D) T).trans p)).trans pre
    exact ⟨V,B,D,by rwa [same],by rwa [same],by rwa [same],by rw [List.length_append] at enter;omega,
      by rw [same];exact seed.2,by rwa [same],ps⟩
  rintro x y z f ⟨same,H,eq⟩ a
  have e : z.aims=H.map f++[f x.stop,f x.mark.aim] := by
    rw [←a.aims,eq,List.map_append];rfl
  have ord := z.order
  rw [e] at ord
  have ss := (List.pairwise_append.mp ord).2.1
  have c : z.site.c < f x.mark.aim := z.earlier _ (by simp [e])
  have b : f x.mark.aim < f x.stop := (List.pairwise_cons.mp ss).1 _ (by simp)
  let u : DonorMark := ⟨⟨z.site,f x.mark.aim,c⟩,f x.stop,b⟩
  exact ⟨u,⟨⟨same ▸ a.site,rfl⟩,rfl⟩,rfl,H.map f,e⟩

theorem StackMark.root_donor_at_bottom (x : StackMark) (H : List ℕ) {j i : ℕ}
    (shape : x.aims=H++[j,i]) :
    ∃ d : DonorMark,d.mark.site=x.site ∧ d.mark.aim=i ∧ d.stop=j ∧ View donorWorld d rootStackWorld x := by
  have ci : x.site.c < i := x.earlier _ (by simp [shape])
  have ord := x.order
  rw [shape] at ord
  have ij : i < j := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ (by simp)
  exact ⟨⟨⟨x.site,i,ci⟩,j,ij⟩,rfl,rfl,rfl,StackMark.root_donor_view rfl ⟨H,shape⟩⟩

theorem StackMark.root_mark_view {x : Mark} {y : StackMark}
    (same : x.site=y.site) (suffix : ∃ H,y.aims=H++[x.aim]) :
    View anchorMarked x rootStackWorld y := by
  let rel := fun x : Mark => fun y : StackMark=> x.site=y.site ∧ ∃ H,y.aims=H++[x.aim]
  refine ⟨rel,⟨?_,?_,?_⟩,same,suffix⟩
  · rintro x y ⟨same,H,eq⟩
    exact y.mem_bound (by simp [eq] : x.aim∈y.aims)
  · rintro x y P ⟨same,H,eq⟩ ⟨V,S,v,sz,lev,pre⟩
    rw [eq] at lev
    obtain ⟨Q,p,q⟩ := rooted_drop_newer H lev
    change rooted 1 y.site [x.aim] Q at q
    obtain ⟨_,_,A,D,rfl,enter,seed,_,_⟩ := q
    refine ⟨V,A,by rwa [same],by rwa [same],by rwa [same],by rw [same];exact seed.2,?_⟩
    exact ((List.prefix_append_right_inj _).mpr ((List.prefix_append A D).trans p)).trans pre
  rintro x y z f ⟨same,H,eq⟩ a
  have e : z.aims=H.map f++[f x.aim] := by
    rw [←a.aims,eq,List.map_append];rfl
  let u : Mark := ⟨z.site,f x.aim,z.earlier _ (by simp [e])⟩
  exact ⟨u,⟨same ▸ a.site,rfl⟩,rfl,H.map f,e⟩

#print axioms StackMark.root_mark_view
#print axioms StackMark.root_donor_at_bottom
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
