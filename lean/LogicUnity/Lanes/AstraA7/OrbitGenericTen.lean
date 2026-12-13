import LogicUnity.Lanes.AstraA7.OrbitPortableTen

/-! A portable W10 action is available at an
arbitrary sampled two-aim site, not just the
coordinates of the three-pair testbed. It will
serve as a live lower layer when a W11 reopens a
higher donor. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy RawReplicaSweep RawThreePairFirst
open LogicUnity.Lanes.AstraA
variable {o : Site} {S : Pat} {h b c p : ℕ} {f : ℕ→ℕ} {X : DonorMark}

noncomputable def donorDeck (x : DonorMark) (hh : x.stop < h) (hb : h < b) (bc : b < c) : Deck :=
  ⟨sample donor_per x,[],h,b,c,hh,hb,bc⟩

theorem donor_face_anchor (x : DonorMark) (hh : x.stop < h) (hb : h < b) (bc : b < c) :
    AnchorRich (.up (donorDeck x hh hb bc)) [faceRow x.mark.site x.mark.aim h b c] :=
  anchor_rich_from_projected_face donor_per x.mark (donor_forget x) hh hb bc

private theorem donor_prior_projected {z : Deck}
    (saved : View donorWorld X z.M.world z.x) (move : Across (.up z) o f) :
    ∃ x : DonorMark,DonorMap X x f ∧ x.stop < o.h ∧ View donorWorld x arena o ∧
      ∀ g : ℕ→ℕ,(∀ u,u < x.mark.site.h → g u=u) → Prior x.mark.site o g := by
  cases o with
  | start => exact False.elim move.prev
  | up d =>
    obtain ⟨u,rel,view⟩ := move.prev
    obtain ⟨x,fromX,here⟩ := saved.back (y':=u) (f:=f) (show z.M.world.mor z.x u f from rel)
    have projected : View donorWorld x d.M.world d.x := here.trans view
    have baseView : View arena x.mark.site d.M.world d.x :=
      (anchor_mark_view x.mark).trans ((donor_forget x).trans projected)
    refine ⟨x,fromX,projected.size.trans_lt d.hh,projected.trans (prior_view d),fun g fixed=>?_⟩
    exact prior_substitution (f:=id) (s:=g) (Across.fixed x.mark.site (fun _ _=>rfl)) baseView fixed

theorem donor_wide_sound_projected {z : Deck}
    (saved : View donorWorld X z.M.world z.x)
    (a : Across (.up z) o f) (t : Tail p f)
    (q : AnchorRich o S) (ad : o.c+S.length=f p) :
    AnchorSound o (S++tr f [capTen X.mark.site X.mark.aim X.stop z.h z.b z.c p]) := by
  obtain ⟨x,move,bound,proj,prior⟩ := donor_prior_projected saved a
  let l := x.mark.site
  have e0 : f X.mark.site.h=l.h := move.marked.1.h
  have e1 : f X.mark.site.b=l.b := move.marked.1.b
  have e2 : f X.mark.site.c=l.c := move.marked.1.c
  have e3 : f X.mark.aim=x.mark.aim := move.marked.2
  have e6 : f X.stop=x.stop := move.endpoint
  obtain ⟨a0,b0,_⟩ := l.ord
  have start : l.c < x.mark.aim := x.mark.lt
  have stop : x.mark.aim < x.stop := x.late
  obtain ⟨hb',bc',_⟩ := o.ord
  have pos := q.pos
  let r := capTen l x.mark.aim x.stop o.h o.b o.c (f p)
  have face : tr f [capTen X.mark.site X.mark.aim X.stop z.h z.b z.c p]=[r] := by
    have h9 : f z.h=o.h := a.h
    have h12 : f z.b=o.b := a.b
    have h13 : f z.c=o.c := a.c
    have h15 : f (p+1)=f p+1 := t.add 1
    simp [tr,mapRow,r,capTen,h9,h12,h13,h15,e0,e1,e2,e3,e6]
  rw [face]
  have hs := q.get
  refine ⟨hs.anchor.append _,?_,?_,?_⟩
  · intro s mem
    rcases List.mem_append.mp mem with old|current
    · exact hs.safe _ old
    obtain rfl := List.mem_singleton.mp current
    simp [r,capTen,suitable,gapHi];omega
  · intro s mem suited
    rcases List.mem_append.mp mem with old|current
    · exact hs.high _ old suited
    obtain rfl := List.mem_singleton.mp current
    simp [r,capTen,suitable] at suited
  apply ready_step
  intro V ctx pin valid stable
  rw [←List.append_assoc] at valid stable
  have real : DonorMark.real x V := proj.real ctx
  obtain ⟨U,B,D,ur,up,enter,fit,rich,d,pre⟩ := real
  have pre' := pre.trans (List.prefix_append V S)
  have atI : (U++B).length+1=x.mark.aim := by simp only [List.length_append];omega
  have dst : (V++S).length+1=f p := by simp only [List.length_append];omega
  have old : predecessor (V++S) l.c=l.b := by
    have key : predecessor (U++B) l.c=l.b := rich.get.anchor.predecessor up
    have inside : l.c-1 < (U++B).length := by simp only [List.length_append];have := rich.pos;omega
    obtain ⟨Z,ez⟩ := (List.prefix_append (U++B) D).trans pre'
    unfold predecessor at *
    rwa [←ez,List.getD_append _ _ _ _ inside]
  obtain ⟨ca,ma⟩ := portable_ten_literal atI fit dst pre' start stop bound hb' bc' (by omega)
    (allows_portable d start) (fun t mt=>(d.apply start (by simp) enter ⟨rfl,rich⟩).high _ (List.mem_append_right _ mt))
    old (hs.anchor.predecessor pin) valid (stable_prefix valid stable (List.prefix_append ..))
  let g := launch l x.mark.aim o.h o.b o.c (f p)
  have m : Across l o g := ⟨prior g (fun _ hu=>if_pos hu),launch_h ..,launch_b ..,launch_c ..⟩
  have gTail : Tail x.mark.aim g := launch_tail start (by omega)
  have act := (d.map m gTail).more (S:=S)
    (by rw [show g x.mark.aim=f p by simp [g,launch_after start le_rfl]]
        exact ad) (by simpa using (show levels 0 o [] S from ⟨rfl,q⟩))
  let Q := (V++S)++tr g D
  have step : rawStep ((V++S)++[r]) 0=some Q := by
    change Raw.case ((V++S)++[r])=.M at ca
    change M ((V++S)++[r])=some Q at ma
    rw [rawStep,ca,ma];rfl
  refine ⟨fun _=>Q,⟨fun _=>?_,?_⟩,fun _=>⟨_,?_,act.rich⟩⟩
  · rw [←List.append_assoc]
    exact .single ⟨0,step⟩
  · rw [←List.append_assoc]
    exact (transRank ca ma).trans ⟨fun rr _=>rr,fun rr=>rr 0⟩
  · change (V++S)++tr g D=_
    exact List.append_assoc ..


theorem donor_wide_sound_generic {hh : X.stop < h} {hb : h < b} {bc : b < c}
    (a : Across (.up (donorDeck X hh hb bc)) o f) (t : Tail p f)
    (q : AnchorRich o S) (ad : o.c+S.length=f p) :
    AnchorSound o (S++tr f [capTen X.mark.site X.mark.aim X.stop h b c p]) :=
  donor_wide_sound_projected (visit_view donor_per X []) a t q ad

theorem projected_donor_frame {z : Deck} (x : DonorMark)
    (view : View donorWorld x z.M.world z.x) (p : ℕ) :
    Allows (levels 0) (.up z) [] p [capTen x.mark.site x.mark.aim x.stop z.h z.b z.c p] := by
  refine ⟨by simp,fun o f a t _ _ S ad level=>?_⟩
  exact donor_wide_sound_projected view a t level.2 ad

theorem donor_wide_frame (x : DonorMark) (hh : x.stop < h) (hb : h < b) (bc : b < c) (p : ℕ) :
    Allows (levels 0) (.up (donorDeck x hh hb bc)) [] p [capTen x.mark.site x.mark.aim x.stop h b c p] := by
  refine ⟨by change 0<1;decide,fun o f a t _ _ S ad level=>?_⟩
  exact donor_wide_sound_generic a t level.2 ad

#print axioms donor_wide_frame
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
