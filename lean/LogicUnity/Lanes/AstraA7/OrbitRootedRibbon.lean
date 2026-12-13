import LogicUnity.Lanes.AstraA7.OrbitHigherDonorRibbon
import LogicUnity.Lanes.AstraA7.OrbitRootedStack

/-! Transport a one-layer action into the W8/W10 receiver
without forgetting the live point's predecessor. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA
variable {l : Site} {x : DonorMark} {D : Pat} {a i h b c p : ℕ}

theorem rooted_ribbon_stem (q : Allows (rooted 1) x.mark.site [x.mark.aim] x.stop D)
    (hi : x.stop < h) (hb : h < b) :
    Stem donorWorld x h b (b+1)
      ([faceRow x.mark.site x.mark.aim h b (b+1),
        capTen x.mark.site x.mark.aim x.stop h b (b+1) (b+2)]++
        tr (launchWith x.mark.site x.mark.aim x.stop h b (b+1) (b+3)) D) := by
  refine ⟨by simp,fun y f a B cut z=>?_⟩
  change DonorMark at y
  have old : Across x.mark.site y.mark.site f := a.rel.marked.1
  have aim : f x.mark.aim=y.mark.aim := a.rel.marked.2
  have stop : f x.stop=y.stop := a.rel.endpoint
  let e := donorDeck y a.pos a.lt a.bc
  let o := Site.up e
  let g := launchWith x.mark.site x.mark.aim x.stop h b (b+1) (b+3)
  have late := x.mark.lt
  have g0 : g x.stop=b+3 := by
    change (if x.stop=x.mark.aim then _ else _)=_
    rw [if_neg x.late.ne',launch_after (late.trans x.late) le_rfl]
    simp
  have tail : Tail x.stop (f ∘ g) := by
    apply (launchWith_tail late x.late (by omega : x.stop≤b+3)).comp
    change Tail (g x.stop) f
    rw [g0]
    exact a.toTail.after (by omega)
  have av : View arena y.mark.site e.M.world e.x :=
    (anchor_mark_view y.mark).trans ((donor_forget y).trans (visit_view donor_per y []))
  have ac : Across x.mark.site o (f ∘ g) := by
    refine ⟨prior_substitution old av (fun u hu=>?_ ),?_,?_,?_⟩
    · have := x.mark.site.ord.1
      have := x.mark.site.ord.2.1
      change launchWith x.mark.site x.mark.aim x.stop h b (b+1) (b+3) u=u
      rw [launchWith,if_neg (by omega)]
      exact if_pos hu
    · change f (g x.mark.site.h)=f h
      have eq : g x.mark.site.h=h := launchWith_h late
      rw [eq]
    · change f (g x.mark.site.b)=f b
      have eq : g x.mark.site.b=b := launchWith_b late
      rw [eq]
    · change f (g x.mark.site.c)=f (b+1)
      have eq : g x.mark.site.c=b+1 := launchWith_c late
      rw [eq]
  let F := faceRow y.mark.site y.mark.aim (f h) (f b) (f (b+1))
  let C := capTen y.mark.site y.mark.aim y.stop (f h) (f b) (f (b+1)) (f (b+2))
  have seed0 : rooted 0 o [] [F] := ⟨rfl,donor_face_anchor y a.pos a.lt a.bc⟩
  have plus1 : f (b+2)=o.c+1 := a.add 1
  have seed1 : rooted 1 o [f (b+2)] [F,C] :=
    ⟨by omega,by simp,[F],[C],rfl,plus1.symm,seed0,donor_wide_frame y a.pos a.lt a.bc _,
      ⟨C,[],rfl,by simp [C,capTen],rfl⟩⟩
  have live : (f ∘ g) x.mark.aim=f (b+2) := by
    change f (g x.mark.aim)=f (b+2)
    rw [show g x.mark.aim=b+1+1 from launchWith_job]
  have atStart : o.c+2=(f ∘ g) x.stop := by
    change f (b+1)+2=f (g x.stop)
    rw [g0]
    exact (a.add 2).symm
  have q' := q.2 o (f ∘ g) ac tail (by rw [←atStart];omega)
    (by simp only [List.mem_singleton,forall_eq,live];rw [←atStart,plus1];omega)
    [F,C] (by exact atStart) (by simp only [List.map_cons,List.map_nil,live];exact seed1)
  have next : f (b+2+1)=f (b+2)+1 := (a.toTail.after (show b+1≤b+2 by omega)).add 1
  have one : tr f [faceRow x.mark.site x.mark.aim h b (b+1),
        capTen x.mark.site x.mark.aim x.stop h b (b+1) (b+2)]=[F,C] := by
    simp [tr,mapRow,faceRow,capTen,F,C,old.h,old.b,old.c,aim,stop,a.add,next]
  rw [tr_add,tr_comp,one]
  exact ⟨fun t m=> (List.mem_append.mp m).elim ((z.get a.pos a.lt).1 t) (q'.safe t),
    reflect_red donor_per y (q'.ready _ cut ((visit_view donor_per y []).block z))⟩

theorem rooted_ribbon_block (q : Allows (rooted 1) x.mark.site [x.mark.aim] x.stop D)
    (hi : x.stop < h) (hb : h < b) :
    Block donorWorld x h b ([rowNode x.mark.site h b]++
      ([faceRow x.mark.site x.mark.aim h b (b+1),
        capTen x.mark.site x.mark.aim x.stop h b (b+1) (b+2)]++
        tr (launchWith x.mark.site x.mark.aim x.stop h b (b+1) (b+3)) D)) :=
  (rooted_ribbon_stem q hi hb).get
    (((anchor_mark_view x.mark).trans (donor_forget x)).block (site_node x.mark.site h b)) rfl

#print axioms rooted_ribbon_block
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
