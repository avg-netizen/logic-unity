import LogicUnity.Lanes.AstraA7.OrbitStackDonor

/-! Dropping an arbitrary number of more recent
aims is a genuine world projection: it preserves
realization and lifts every future map to the
older stack. No fixed-shape copy is required. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy RawThreePairFirst
open LogicUnity.Lanes.AstraA
variable {l : Site} {S : Pat} {n : ℕ} {L : List ℕ}

theorem levels.drop_newer (H : List ℕ) (q : levels n l (H++L) S) :
    ∃ P,P<+:S ∧ levels L.length l L P := by
  induction H generalizing n S with
  | nil =>
    change levels n l L S at q
    exact ⟨S,List.prefix_refl _,q.order_data.1.symm ▸ q⟩
  | cons a H ih =>
    change levels n l (a::(H++L)) S at q
    cases n with
    | zero => have e := q.1;contradiction
    | succ n =>
      obtain ⟨_,_,A,B,rfl,ad,q,_⟩ := q
      obtain ⟨P,p,v⟩ := ih q
      exact ⟨P,p.trans (List.prefix_append ..),v⟩

theorem StackMark.suffix_view {x y : StackMark}
    (same : x.site=y.site) (suffix : ∃ H,y.aims=H++x.aims) :
    View stackWorld x stackWorld y := by
  let rel := fun x y : StackMark=> x.site=y.site ∧ ∃ H,y.aims=H++x.aims
  refine ⟨rel,⟨?_,?_,?_⟩,same,suffix⟩
  · rintro x y ⟨same,H,e⟩
    change x.aims.headD x.site.c≤y.aims.headD y.site.c
    cases h : x.aims with
    | nil => simpa only [List.headD_nil,same] using y.base_bound
    | cons a L =>
      rw [List.headD_cons]
      apply y.mem_bound
      simp [e,h]
  · rintro x y P ⟨same,H,e⟩ ⟨V,S,v,ad,r,pre⟩
    rw [e] at r
    obtain ⟨B,b,z⟩ := r.drop_newer H
    change StackMark.real x P
    refine ⟨V,B,by rwa [same],by rwa [same],by rwa [same],?_⟩
    exact ((List.prefix_append_right_inj _).mpr b).trans pre
  rintro x y z f ⟨same,H,e⟩ a
  let L := x.aims.map f
  have suffix : z.aims=H.map f++L := by rw [←a.aims,e,List.map_append]
  have get : ∀ v∈L,v∈z.aims := fun _ m=>suffix.symm ▸ List.mem_append_right _ m
  have ord : L.Pairwise (fun a b=>b < a) := by
    have s := z.order
    rw [suffix] at s
    exact (List.pairwise_append.mp s).2.1
  let u : StackMark := ⟨z.site,L,fun _ m=>z.earlier _ (get _ m),ord⟩
  exact ⟨u,⟨same ▸ a.site,rfl⟩,rfl,H.map f,suffix⟩

def DonorMark.toStack (x : DonorMark) : StackMark :=
  ⟨x.mark.site,[x.stop,x.mark.aim],by
     simp;exact ⟨x.mark.lt.trans x.late,x.mark.lt⟩,
    by simp [x.late]⟩

private theorem StackMark.to_donor_view {x : DonorMark} {y : StackMark}
    (same : x.mark.site=y.site) (suffix : ∃ H,y.aims=H++[x.stop,x.mark.aim]) :
    View donorWorld x stackWorld y := by
  let rel := fun x : DonorMark => fun y : StackMark=> x.mark.site=y.site ∧ ∃ H,y.aims=H++[x.stop,x.mark.aim]
  refine ⟨rel,⟨?_,?_,?_⟩,same,suffix⟩
  · rintro x y ⟨same,H,eq⟩
    change x.stop≤y.aims.headD y.site.c
    apply y.mem_bound
    simp [eq]
  · rintro x y P ⟨same,H,eq⟩ ⟨V,S,v,sz,lev,pre⟩
    rw [eq] at lev
    obtain ⟨A,D,p,a,b,r,q⟩ := lev.adjacent H []
    have ps : V++A++D<+:P := by
      rw [List.append_assoc]
      exact ((List.prefix_append_right_inj _).mpr p).trans pre
    exact ⟨V,A,D,by rwa [same],by rwa [same],by rwa [same],b,by rw [same];exact r.2,by rwa [same],ps⟩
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

theorem DonorMark.stack_view (x : DonorMark) : View donorWorld x stackWorld x.toStack :=
  StackMark.to_donor_view rfl ⟨[],rfl⟩

theorem StackMark.donor_at_bottom (x : StackMark) (H : List ℕ) {j i : ℕ}
    (shape : x.aims=H++[j,i]) :
    ∃ d : DonorMark,d.mark.site=x.site ∧ d.mark.aim=i ∧ d.stop=j ∧ View donorWorld d stackWorld x := by
  have ci : x.site.c < i := x.earlier _ (by simp [shape])
  have ord := x.order
  rw [shape] at ord
  have ij : i < j := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ (by simp)
  exact ⟨⟨⟨x.site,i,ci⟩,j,ij⟩,rfl,rfl,rfl,StackMark.to_donor_view rfl ⟨H,shape⟩⟩

#print axioms StackMark.suffix_view
#print axioms StackMark.donor_at_bottom
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
