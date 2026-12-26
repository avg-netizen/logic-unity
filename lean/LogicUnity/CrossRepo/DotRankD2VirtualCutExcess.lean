import LogicUnity.CrossRepo.DotRankD2VirtualCutColumns

/-! General excess block above a terminal cut. The earlier
prepared columns are native rooted actions, and the terminal
root itself is left flexible. Arbitrary many earlier aims. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

theorem cut_root_mark_view {x:Mark} {y:StackMark}
    (same:x.site=y.site) (suffix:∃ H,y.aims=H++[x.aim]) :
    View anchorMarked x cutStackWorld y := by
  let rel:=fun x:Mark=>fun y:StackMark=>x.site=y.site ∧ ∃ H,y.aims=H++[x.aim]
  refine ⟨rel,⟨?_,?_,?_⟩,same,suffix⟩
  · rintro x y ⟨same,H,eq⟩
    exact y.mem_bound (by simp [eq] : x.aim∈y.aims)
  · rintro x y P ⟨same,H,eq⟩ ⟨V,S,v,sz,lev,len,pre⟩
    cases H with
    | nil =>
      have shape:y.aims=[x.aim]:=by simpa using eq
      rw [shape] at lev len
      change rooted 0 y.site [] S at lev
      exact ⟨V,S,by rwa [same],by rwa [same],by rwa [same],
        by rw [same];exact lev.2,pre⟩
    | cons a H =>
      have shape:y.aims=a::(H++[x.aim]):=by simpa [List.cons_append] using eq
      rw [shape] at lev
      change rooted (H++[x.aim]).length y.site (H++[x.aim]) S at lev
      obtain ⟨Q,p,q⟩:=rooted_drop_newer H lev
      change rooted 1 y.site [x.aim] Q at q
      obtain ⟨_,_,A,D,rfl,enter,seed,_,_⟩:=q
      refine ⟨V,A,by rwa [same],by rwa [same],by rwa [same],by rw [same];exact seed.2,?_⟩
      exact ((List.prefix_append_right_inj _).mpr ((List.prefix_append A D).trans p)).trans pre
  · rintro x y z f ⟨same,H,eq⟩ a
    have e:z.aims=H.map f++[f x.aim]:=by rw [←a.aims,eq,List.map_append];rfl
    let u:Mark:=⟨z.site,f x.aim,z.earlier _ (by simp [e])⟩
    exact ⟨u,⟨same ▸ a.site,rfl⟩,rfl,H.map f,e⟩

noncomputable def cutExcessDeck (X:StackMark) {h b:ℕ} (hh:cutStackWorld.top X<h) (hb:h<b) : Deck :=
  ⟨sample cut_stack_per X,[],h,b,b+1,hh,hb,by omega⟩

theorem cut_excess_block {X:StackMark} {B H:List ℕ} {i a h b:ℕ} {D:Pat} {g:ℕ → ℕ}
    (shape:X.aims=i::B) (oldest:X.aims=H++[a])
    (hh:cutStackWorld.top X<h) (hb:h<b)
    (q:Allows (rooted B.length) X.site B i D)
    (fixed:∀ u,u<X.site.h → g u=u)
    (fh:g X.site.h=h) (fb:g X.site.b=b) (fc:g X.site.c=b+1)
    (fg:B.map g=slotColumns (b+1) B.length)
    (fi:g i=b+1+B.length+1) (t:Tail i g) :
    let o:=Site.up (cutExcessDeck X hh hb)
    Block cutStackWorld X h b
      ([rowNode X.site h b]++([faceRow X.site a h b (b+1)]++
        (prepareColumns X.site o B i++tr g D))) := by
  let o:=Site.up (cutExcessDeck X hh hb)
  let x:Mark:=⟨X.site,a,X.earlier _ (by simp [oldest])⟩
  let start:Pat:=[faceRow X.site a h b (b+1)]
  let P:=prepareColumns X.site o B i
  let u:Pat:=[rowNode X.site h b]
  have node:Block cutStackWorld X h b u:=(cut_stack_forget X).block (site_node _ _ _)
  have body:Stem cutStackWorld X h b (b+1) (start++(P++tr g D)):=by
    refine ⟨by simp [start],fun Y f mv Read cut base=>?_⟩
    change StackMark at Y
    let cc:=f (b+1)
    let d':Deck:=⟨sample cut_stack_per Y,[],f h,f b,cc,mv.pos,mv.lt,mv.bc⟩
    let e:=Site.up d'
    let aa:=f a
    let ii:=f i
    let BB:=B.map f
    have fromX:StackMap X Y f:=mv.rel
    have ys:Y.aims=ii::BB:=by rw [←fromX.aims,shape,List.map_cons]
    have yo:Y.aims=H.map f++[aa]:=by rw [←fromX.aims,oldest,List.map_append];rfl
    let y:Mark:=⟨Y.site,aa,Y.earlier _ (by simp [yo])⟩
    have rootView:View anchorMarked y cutStackWorld Y:=cut_root_mark_view rfl ⟨H.map f,yo⟩
    have seed:AnchorRich e [faceRow Y.site aa (f h) (f b) cc]:=
      anchor_rich_from_projected_face cut_stack_per y rootView
        (i:=f h) (j:=f b) (k:=cc) mv.pos mv.lt mv.bc
    have cutPrior:CutStackPrior Y e:=visit_view cut_stack_per Y []
    have prep:=cut_prepared_columns (H:=[]) cutPrior (by exact ys) seed
    have t':Tail (g i) f:=mv.toTail.after (by omega)
    have tail:=t.comp t'
    have proj:View arena Y.site d'.M.world d'.x:=
      (cut_stack_forget Y).trans (visit_view cut_stack_per Y [])
    have move:Across X.site e (f∘g):=
      ⟨prior_substitution fromX.site proj fixed,
       by show f (g X.site.h)=f h;rw [fh],
       by show f (g X.site.b)=f b;rw [fb],
       by show f (g X.site.c)=cc;rw [fc]⟩
    have gg:B.map (f∘g)=slotColumns e.c BB.length:=by
      rw [←List.map_map,fg,slotColumns_map f _ _ mv.toTail]
      simp [BB]
      rfl
    have aa':(f∘g) i=e.c+BB.length+1:=by
      change f (g i)=cc+BB.length+1
      rw [fi,show b+1+B.length+1=(b+1)+(B.length+1) by omega,mv.toTail.add]
      simp [cc,BB,Nat.add_assoc]
    have seed':rooted B.length e (B.map (f∘g))
        ([faceRow Y.site aa (f h) (f b) cc]++prepareColumns Y.site e BB ii):=by
      rw [gg,show B.length=BB.length by simp [BB]]
      exact prep
    have pos:e.c<(f∘g) i:=by rw [aa'];omega
    have low:∀ x∈B,(f∘g) x<(f∘g) i:=by
      intro x mx
      have m':=(List.mem_map_of_mem (f:=f∘g) mx)
      rw [gg] at m'
      rw [aa']
      exact slotColumns_below m'
    have snd:=q.2 e (f∘g) move tail pos low _ (by rw [aa'];simp;omega) seed'
    have fr:tr f start=[faceRow Y.site aa (f h) (f b) cc]:=by
      have fn:f (b+1+1)=cc+1:=mv.toTail.add 1
      simp [start,tr,mapRow,faceRow,fromX.site.h,fromX.site.b,fromX.site.c,aa,cc,fn]
    have pp:tr f P=prepareColumns Y.site e BB ii:=
      prepareColumns_map (o:=o) (o':=e) fromX.site rfl rfl rfl mv.toTail _ _
    rw [tr_add,tr_add,fr,pp,tr_comp]
    have ok:Clear (f h) (f b) (Read++(([faceRow Y.site aa (f h) (f b) cc]++prepareColumns Y.site e BB ii)++tr (f∘g) D)):=
      fun r hr=>(List.mem_append.mp hr).elim ((base.get mv.pos mv.lt).1 r) (snd.safe r)
    have ret:=reflect_red cut_stack_per Y (snd.ready Read cut ((visit_view cut_stack_per Y []).block base))
    change Red cutStackWorld Y (f h) (f b) _ at ret
    exact ⟨by simpa only [List.append_assoc] using ok,by simpa only [List.append_assoc] using ret⟩
  exact body.get node rfl

#print axioms cut_root_mark_view
#print axioms cut_excess_block
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
