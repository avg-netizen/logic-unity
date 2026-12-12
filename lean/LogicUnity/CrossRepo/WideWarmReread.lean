import LogicUnity.CrossRepo.WideLastWarmClone

/-! The exact head reread ends at a reheaded warm packet
whose earlier read interval is strictly shorter. -/
namespace LogicUnity.CrossRepo.WideWarmReread

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareExit WideLastWarmClone WideBareRibbon WideArchiveMap
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmExit WideHeadHistory WidePackedWord
open LogicUnity.CrossRepo.WideWarmPair WideRenewedWarm WideCleanupPair WideHeadCompletion WideCompletionWord
open LogicUnity.CrossRepo.WideWarmBottomSource (NamedAt)

theorem compare_bands {P Q W : Pat} {u v p q : ℕ}
    (B : Band P u v p) (C : Band Q u v q) (cut : P=Q++W) :
    B.rows=C.rows++W := by
  have n : B.earlier.length=C.earlier.length := by
    have h₁ := B.beginAt
    have h₂ := C.beginAt
    omega
  have eq : B.earlier=C.earlier := by
    have t := congrArg (List.take B.earlier.length) (B.shape.symm.trans (cut.trans
      (congrArg (·++W) C.shape)))
    rw [List.append_assoc] at t
    rw [List.take_left,n,List.take_left] at t
    exact t
  have e := B.shape.symm.trans (cut.trans (congrArg (·++W) C.shape))
  rw [eq,List.append_assoc] at e
  exact List.append_cancel_left e

theorem ribbon_agree {u v p q a c x : ℕ}
    (uv : u<v) (vp : v+2<p) (vq : v+2<q) (pa : p<a) (qa : q<a) (ac : a<c)
    (name : NamedAt u v (v+2) x) :
    ribbonMap u v p a c x=ribbonMap u v q a c x := by
  have F := ribbon_map uv vp pa ac (le_refl (v+2))
  have G := ribbon_map uv vq qa ac (le_refl (v+2))
  unfold NamedAt at name
  rcases name with below|rfl|rfl|rfl|rfl|above
  · rw [F.fixed _ below,G.fixed _ below]
  · rw [F.atU,G.atU]
  · rw [F.atV,G.atV]
  · rw [F.atV1,G.atV1]
  · rw [F.atV2,G.atV2]
  · exact (by simpa using (F.affine x above 0).trans (G.affine x above 0).symm)

def Band.relocated {U Q : Pat} {u v p a c : ℕ} (B : Band U u v p)
    (ulo : 3<u) (uv : u<v) (vp : v+2<p) (pa : p<a) (ac : a<c)
    (atQ : Q.length+1=c+2) :
    Band (Q++B.rows.map (mapRow (ribbonMap u v p a c))) a c (c+2+(p-(v+2))) := by
  let f := ribbonMap u v p a c
  have H := ribbon_map uv vp pa ac (le_refl (v+2))
  have edge (x : ℕ) (hx : v+2≤x) : f x=c+2+(x-(v+2)) := by
    simpa using H.affine x hx 0
  refine ⟨Q,_,rfl,atQ,?_,?_,B.local_map ulo uv vp pa ac atQ,?_⟩
  · rw [List.length_map]
    have h := B.endAt
    omega
  · intro r hr x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨nm,bd⟩ := B.entries s hs y hy
    unfold NamedAt at nm ⊢
    rcases nm with lo|rfl|rfl|rfl|rfl|hi
    · rw [H.fixed _ lo]
      exact ⟨Or.inl (by omega),by omega⟩
    · rw [H.atU]; exact ⟨Or.inr (Or.inl rfl),by omega⟩
    · rw [H.atV]; exact ⟨Or.inr (Or.inr (Or.inl rfl)),by omega⟩
    · rw [H.atV1]; exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))),by omega⟩
    · rw [H.atV2]; exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),by omega⟩
    · rw [show ribbonMap u v p a c y=c+2+(y-(v+2)) from edge y hi]
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))),by omega⟩
  · intro r hr fit
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have hh := B.high s hs (by simpa [mapRow,suitable] using fit)
    have f0 : f 0=0 := H.fixed 0 (by omega)
    change c+2≤(s.1.map f).getD s.2 0
    rw [show (s.1.map f).getD s.2 0=f (s.1.getD s.2 0) by
      conv_lhs => enter [3]; rw [←f0]
      rw [List.getD_map],edge _ hh]
    omega

def HeadExit.fixedPrefix {P : Pat} (H : HeadExit P) : Pat :=
  H.swept++evens [H.u,H.v,H.v+1] [H.v+2] H.anchor H.site

structure ReadTail {P : Pat} {k : ℕ} (H : WarmHeadExit P k) where
  prefixRows : Pat
  window : Pat
  owner : ℕ
  boundary : prefixRows.length+1=owner
  stable : Stable prefixRows
  baseIn : base<+:prefixRows
  band : Band prefixRows H.head.anchor H.head.site owner
  packing : Packed prefixRows window H.head.anchor H.head.site owner k (H.depth+1)
  single : packing.word=[0]
  shape : H.head.read=prefixRows++window
  prefixLength : owner-(H.head.site+2)=H.tail.band.rows.length
  less : owner-(H.head.site+2)<H.head.band.rows.length

def translate {P : Pat} {k : ℕ} (H : WarmHeadExit P k) : ReadTail H := by
  let G := H.head
  let W := H.tail
  let f := ribbonMap G.u G.v G.parent G.anchor G.site
  let Q := HeadExit.fixedPrefix G
  let R := Q++W.band.rows.map (mapRow f)
  let q := G.site+2+(W.owner-(G.v+2))
  have qLen : Q.length+1=G.site+2 := by
    have h := G.atSite
    simp [Q,HeadExit.fixedPrefix,evens_length]
    omega
  have bLen : G.v+2+W.band.rows.length=W.owner := W.band.endAt
  have aR : R.length+1=q := by
    simp only [R,List.length_append,List.length_map,q]
    omega
  have under : W.prefixRows<+:G.swept := (show W.prefixRows<+:G.earlier from
    ⟨W.window,W.split.symm⟩).trans G.retained
  have incQ : G.swept<+:Q := List.prefix_append ..
  have incR : Q<+:R := List.prefix_append ..
  have toR := under.trans (incQ.trans incR)
  have old : G.v+2<W.owner := W.packing.before
  have new : G.site+2<q := by dsimp [q]; omega
  have headGap : G.v+2<G.anchor := G.parentAbove.trans G.beforeAnchor
  have hom := ribbon_map G.order G.parentAbove G.beforeAnchor G.beforeSite old.le
  have pairs : (⟨G.site,[firstRow G.u G.v G.anchor G.site,lastRow G.u G.v G.anchor G.site]⟩ :
      WideArchive.Slice).Present Q := by
    exact ⟨G.swept,[],G.atSite,by simp [Q,HeadExit.fixedPrefix,bottom_shape]⟩
  have earlierAnchor : W.owner<G.anchor := W.before.trans G.beforeAnchor
  have stQ : Stable Q :=
    stable_even_suffix G.stable (evens_unsuitable [G.u,G.v,G.v+1] [G.v+2] G.anchor G.site rfl)
  have sameMap : W.band.rows.map (mapRow f)=W.band.rows.map
      (mapRow (ribbonMap G.u G.v W.owner G.anchor G.site)) := by
    apply List.map_congr_left
    intro r hr
    change (r.1.map f,r.2)=_
    congr 1
    apply List.map_congr_left
    intro x hx
    exact ribbon_agree G.order G.parentAbove old G.beforeAnchor earlierAnchor G.beforeSite
      (W.band.entries r hr x hx).1
  have stR : Stable R := by
    change Stable (Q++W.band.rows.map (mapRow f))
    rw [sameMap]
    exact stable_append_local stQ
      (W.band.local_map G.positive G.order old earlierAnchor G.beforeSite qLen)
  have translatedBand : Band R G.anchor G.site q := by
    change Band (Q++W.band.rows.map (mapRow f)) G.anchor G.site q
    rw [sameMap]
    exact Band.relocated W.band G.positive G.order old earlierAnchor G.beforeSite qLen
  let K := W.packing.rehead toR hom headGap G.beforeSite new (pairs.extend incR)
  have band : G.band.rows=W.band.rows++W.window := compare_bands G.band W.band W.split
  have qcut : q-(G.site+2)=W.band.rows.length := by dsimp [q]; omega
  refine ⟨R,_,q,aR,stR,W.baseIn.trans toR,translatedBand,K,W.single,?_,?_,?_⟩
  · change Q++G.band.rows.map (mapRow f)=R++W.window.map (mapRow f)
    rw [band,List.map_append,←List.append_assoc]
  · exact qcut
  · change q-(G.site+2)<G.band.rows.length
    rw [qcut,band,List.length_append]
    have := List.length_pos_of_ne_nil W.packing.nonempty
    omega

end LogicUnity.CrossRepo.WideWarmReread

#print axioms LogicUnity.CrossRepo.WideWarmReread.translate
