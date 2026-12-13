import LogicUnity.Lanes.AstraA7.OrbitPortableCompletion
import LogicUnity.Lanes.AstraA7.OrbitDonorWorld
import LogicUnity.Lanes.AstraA7.OrbitThreePairSpineReady

/-! Replace the exact seal of the original W10 with
a moving donor world. The copied packet may be any
admissible first-layer action between the two old
live aims; it is interpreted in the actual W8 site. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy RawReplicaSweep RawThreePairFirst
open LogicUnity.Lanes.AstraA
variable {l o : Site} {D U Z S : Pat} {i j h b c p : ℕ} {f : ℕ→ℕ}

def capTen (l : Site) (i j h b c p : ℕ) : R :=
  ([l.h,l.b,l.c,i,j,h,b,c,p,p+1],5)

private theorem cap_ten_entry (late : l.c < i) (ij : i < j) (jh : j < h) (hb : h < b) (bc : b < c)
    (cp : c < p) {u : ℕ} (bound : u≤j)
    (shape : u < l.h ∨ u=l.h ∨ u=l.b ∨ u=l.c ∨ i≤u) :
    apEntry (capTen l i j h b c p).1 5 u=some (launch l i h b c p u) := by
  obtain ⟨a,e,_⟩ := l.ord
  rcases shape with lo|rfl|rfl|rfl|hi
  · simp [capTen,apEntry,fromEnd,List.getD,lo,not_lt.mpr bound,launch]
  · rw [launch_h]
    simp [capTen,apEntry,fromEnd,List.getD,show ¬j < l.h by omega,show l.h < i by omega]
  · rw [launch_b]
    simp [capTen,apEntry,fromEnd,List.getD,show ¬j < l.b by omega,show ¬l.b < l.h by omega,
      show l.b < i by omega,a.ne]
  · rw [launch_c]
    simp [capTen,apEntry,fromEnd,List.getD,show ¬j < l.c by omega,show ¬l.c < l.h by omega,
      late,(a.trans e).ne,e.ne]
  · rw [launch_after late hi]
    have ord : Increasing (capTen l i j h b c p).1 := by simp [capTen,Increasing,List.pairwise_cons];omega
    have e := entry_affine ord (by change 7≤10;decide) hi bound
    change _=some (p+u-i) at e
    rw [e,show p+u-i=p+(u-i) by omega]

theorem portable_ten_literal (pin : U.length+1=i) (fit : i+D.length=j) (dst : Z.length+1=p)
    (pre : U++D<+:Z) (late : l.c < i) (ij : i < j) (jh : j < h) (hb : h < b) (bc : b < c) (cp : c < p)
    (q : Portable l i D) (high : ∀ t∈D,suitable t.1=true → l.c≤gapHi t)
    (old : predecessor Z l.c=l.b) (new : predecessor Z c=b)
    (v : Valid (Z++[capTen l i j h b c p])) (s : Stable Z) :
    Raw.case (Z++[capTen l i j h b c p])=.M ∧
    M (Z++[capTen l i j h b c p])=some (Z++tr (launch l i h b c p) D) := by
  let r := capTen l i j h b c p
  let f := launch l i h b c p
  have pl : U.length+D.length≤Z.length := by simpa only [List.length_append] using pre.length_le
  have vD : Valid (U++D) := by
    have pr := pre.trans (List.prefix_append Z [r])
    exact v.prefix (List.prefix_of_prefix_length_le v.starts pr (by simp only [List.length_append];change 2≤U.length+D.length;have := l.ord.2.2;omega)) pr
  have bnd := valid_suffix_bounds vD rfl pin
  have apOut : optMap (fun t : R=>(ap t.1 r.1 r.2).map (fun w=>(w,t.2))) D=some (tr f D) := by
    apply optMap_eq_map
    intro t mt
    rw [ap_of_entries (g:=f)]
    · rfl
    · change ¬(10 < 7 ∨ i=0)
      have := l.ord.2.2
      omega
    · intro u mu
      exact cap_ten_entry late ij jh hb bc cp (by have := bnd t mt u mu;omega) (q t mt u mu)
  obtain ⟨W,e⟩ := pre
  have cc : copied (Z++[r])=some (Z++tr f D) := by
    rw [←e]
    exact copied_block (by change 7≤10;decide) pin (by change D.length=j-i;omega)
      (by simp only [←List.length_append,e];omega) apOut
  refine ⟨?_,portable_completion pin dst ⟨W,e⟩ late (by have := l.ord.1;have := l.ord.2.1;omega)
    hb bc cp q high old new v s cc⟩
  change Raw.case (Z++[r])=.M
  rw [Raw.case,if_neg (by simp;omega),cc,if_neg (by simp),
    show r=(r.1,r.2) from rfl,kind_concat (by omega)]
  simp [r,capTen]

def spineDonor : DonorMark := ⟨spineMark3,6,by decide⟩

noncomputable def donorDeck13 : Deck :=
  ⟨sample donor_per spineDonor,[],9,12,13,by decide,by decide,by decide⟩

theorem donor_anchor13 : AnchorRich (.up donorDeck13) [spine25[12]] :=
  anchor_rich_from_projected_face donor_per spineMark3 (donor_forget spineDonor) (i:=9) (j:=12) (k:=13)
    (by decide) (by decide) (by decide)

theorem donor_node12 : Block donorDeck13.M.world donorDeck13.x 9 12 [rowNode .start 9 12] :=
  ((anchor_mark_view spineMark3).trans ((donor_forget spineDonor).trans
    (visit_view donor_per spineDonor []))).block (site_node .start 9 12)

private theorem donor_prior (move : Across (.up donorDeck13) o f) :
    ∃ x : DonorMark, DonorMap spineDonor x f ∧ x.stop < o.h ∧ View donorWorld x arena o ∧
      ∀ g : ℕ→ℕ,(∀ u,u < x.mark.site.h → g u=u) → Prior x.mark.site o g := by
  cases o with
  | start => exact False.elim move.prev
  | up d =>
    obtain ⟨u,rel,view⟩ := move.prev
    let x := visit donorWorld spineDonor u
    have projected : View donorWorld x d.M.world d.x := (visit_view donor_per spineDonor u).trans view
    have baseView : View arena x.mark.site d.M.world d.x :=
      (anchor_mark_view x.mark).trans ((donor_forget x).trans projected)
    refine ⟨x,rel,projected.size.trans_lt d.hh,projected.trans (prior_view d),fun g fixed=>?_⟩
    exact prior_substitution (f:=id) (s:=g) (Across.fixed x.mark.site (fun _ _=>rfl)) baseView fixed

theorem donor_wide_sound (a : Across (.up donorDeck13) o f) (t : Tail 14 f)
    (q : AnchorRich o S) (ad : o.c+S.length=f 14) :
    AnchorSound o (S++tr f [capAfterAnchor]) := by
  obtain ⟨x,move,bound,proj,prior⟩ := donor_prior a
  let l := x.mark.site
  have e0 : f 0=l.h := move.marked.1.h
  have e1 : f 1=l.b := move.marked.1.b
  have e2 : f 2=l.c := move.marked.1.c
  have e3 : f 3=x.mark.aim := move.marked.2
  have e6 : f 6=x.stop := move.endpoint
  obtain ⟨a0,b0,_⟩ := l.ord
  have start : l.c < x.mark.aim := x.mark.lt
  have stop : x.mark.aim < x.stop := x.late
  obtain ⟨hb,bc,_⟩ := o.ord
  have pos := q.pos
  let r := capTen l x.mark.aim x.stop o.h o.b o.c (f 14)
  have face : tr f [capAfterAnchor]=[r] := by
    have h9 : f 9=o.h := a.h
    have h12 : f 12=o.b := a.b
    have h13 : f 13=o.c := a.c
    have h15 : f 15=f 14+1 := t.add 1
    simp [tr,mapRow,capAfterAnchor,r,capTen,h9,h12,h13,h15,e0,e1,e2,e3,e6]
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
  have dst : (V++S).length+1=f 14 := by simp only [List.length_append];omega
  have old : predecessor (V++S) l.c=l.b := by
    have key : predecessor (U++B) l.c=l.b := rich.get.anchor.predecessor up
    have inside : l.c-1 < (U++B).length := by simp only [List.length_append];have := rich.pos;omega
    obtain ⟨Z,ez⟩ := (List.prefix_append (U++B) D).trans pre'
    unfold predecessor at *
    rwa [←ez,List.getD_append _ _ _ _ inside]
  obtain ⟨ca,ma⟩ := portable_ten_literal atI fit dst pre' start stop bound hb bc (by omega)
    (allows_portable d start) (fun t mt=>(d.apply start (by simp) enter ⟨rfl,rich⟩).high _ (List.mem_append_right _ mt))
    old (hs.anchor.predecessor pin) valid (stable_prefix valid stable (List.prefix_append ..))
  let g := launch l x.mark.aim o.h o.b o.c (f 14)
  have m : Across l o g := ⟨prior g (fun _ hu=>if_pos hu),launch_h ..,launch_b ..,launch_c ..⟩
  have gTail : Tail x.mark.aim g := launch_tail start (by omega)
  have act := (d.map m gTail).more (S:=S)
    (by change o.c+S.length=g x.mark.aim
        rw [show g x.mark.aim=f 14 by simp [g,launch_after start le_rfl]]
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

theorem donor_wide_allows :
    Allows (levels 0) (.up donorDeck13) [] 14 [capAfterAnchor] := by
  refine ⟨by decide,fun o f a t _ _ S ad level=>?_⟩
  exact donor_wide_sound a t level.2 ad

#print axioms portable_ten_literal
#print axioms donor_wide_allows
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
