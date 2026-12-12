import LogicUnity.CrossRepo.WideWarmSweepSource

/-! A late bare source is itself a complete warm Y
pattern, after a translation of the old head and
spine. Its last Y is not a one-row short recall. -/
namespace LogicUnity.CrossRepo.WideWarmBareLate

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideWarmSweep WideWarmPair WideWarmRun WideWarmEven WideWarmTall
open LogicUnity.CrossRepo.WideWarmSweepSource WideWarmRibbon
open LogicUnity.CrossRepo.WideAlternatingSeam WideHeadCompletion WideHeadOdd WideHeadEven
open LogicUnity.CrossRepo.WideWarmArchive WideArchive WideEmptySpine
open LogicUnity.CrossRepo.WideNormalizationTrace
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)

def rename {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F) :=
  relocate S.u S.v (selectedSpine S e) J.anchor J.start (parityPad e)

def place {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (J : Frame F) :=
  (currentRows S J.preRows J.anchor J.start).length+1

structure Images {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F) : Prop where
  u : rename S e J S.u=J.anchor
  v : rename S e J S.v=J.start
  q : rename S e J (S.v+1)=J.start+1
  parent : rename S e J S.parent=J.start+S.spine.length+2
  start : rename S e J S.start=J.start+S.spine.length+3
  affine : ∀ a,rename S e J (S.middleSeam+a)=place S J+a

theorem images {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (ready : Ready F S) (ok : AnchorOK S e J.anchor) : Images S e J := by
  let w := selectedSpine S e
  let pad := parityPad e
  let f := rename S e J
  have p : pad≤1 := by cases e <;> decide
  have ord := selected_ordered S ready e J ok
  have a0 : 0<step w-1-pad := by cases e <;> simp [w,pad,step,selectedSpine,parityPad]
  have a1 : 1<step w-1-pad := by cases e <;> simp [w,pad,step,selectedSpine,parityPad]
  have a2 : 2<step w-1-pad := by cases e <;> simp [w,pad,step,selectedSpine,parityPad]
  have e0 := relocate_head_at (i:=0) p ord a0
  have e1 := relocate_head_at (i:=1) p ord a1
  have e2 := relocate_head_at (i:=2) p ord a2
  change f S.u=J.anchor at e0
  change f S.v=J.start+1-1 at e1
  change f (S.v+1)=J.start+2-1 at e2
  obtain ⟨par,st⟩ := selected_images S e J.anchor J.start ord
  have eqQ : f (S.v+1)=J.start+1 := e2.trans (by omega)
  refine ⟨e0,by simpa using e1,eqQ,par,st,?_⟩
  intro j
  obtain ⟨lo,_⟩ := selected_cuts S e J.anchor J.start ok.1
  have own := current_own S e J.preRows J.anchor J.start J.start_at
  change fromEnd (tall S.u S.v w J.anchor J.start pad) 2=place S J at own
  have up : ¬S.middleSeam+j<S.u := by
    have := S.head_increases
    have := S.parent_large'
    have := S.parent_before'
    omega
  change (if S.middleSeam+j<S.u then _ else if S.middleSeam+j<fromEnd
    (tall S.u S.v w J.anchor J.start pad) (step w+2) then _ else _)=_
  rw [if_neg up,lo,if_neg (by omega : ¬S.middleSeam+j<S.middleSeam),own]
  omega

theorem readZ_relocated {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (ready : Ready F S) (ok : AnchorOK S e J.anchor) :
    (WideHeadOdd.readZ S.u S.v S.middleSpine S.start S.middleSeam k).map
      (mapRow (rename S e J))=
      WideHeadOdd.readZ J.anchor J.start (S.middleSpine.map (rename S e J))
        (rename S e J S.start) (place S J) k := by
  let f := rename S e J
  let w := S.middleSpine
  let L := place S J
  have I := images S e J ready ok
  have fu : f S.u=J.anchor := I.u
  have fv : f S.v=J.start := I.v
  have fq : f (S.v+1)=J.start+1 := I.q
  have oldLast : (w.map f).getLastD 0=f S.parent := by
    simp [w,HeadSite.middleSpine,List.map_append,low_snoc]
  have at0 : f S.middleSeam=L := by simpa only [Nat.add_zero] using I.affine 0
  have at1 : f (S.middleSeam+1)=L+1 := I.affine 1
  have rib : (ribbonHead [S.u,S.v,S.v+1] w S.start (S.middleSeam+1)).map (mapRow f)=
      ribbonHead [J.anchor,J.start,J.start+1] (w.map f) (f S.start) (L+1) := by
    rw [ribbonHead_map (c':=L+1) (fun i _=>by simpa only [Nat.add_assoc] using I.affine (1+i))]
    simp only [List.map_cons,List.map_nil,fu,fv,fq]
  have a : ∀ i, f (S.middleSeam+1+w.length+2+i)=L+1+w.length+2+i := by
    intro i
    simpa only [Nat.add_assoc] using I.affine (1+w.length+2+i)
  have tap : (tape_head S.u S.v S.start S.middleSeam (S.middleSeam+1)
        (S.middleSeam+1+w.length+2) k).map (mapRow f)=
      tape_head J.anchor J.start (f S.start) L (L+1) (L+1+w.length+2) k := by
    rw [tape_head_map (j':=L+1+w.length+2) (fun i _=>a i),fu,fv,at0,at1]
  have last : (pair_head S.u S.v S.start S.middleSeam (S.middleSeam+1)
        (S.middleSeam+1+w.length+2+3*k)).map (mapRow f)=
      pair_head J.anchor J.start (f S.start) L (L+1) (L+1+w.length+2+3*k) := by
    rw [pair_head_map (j':=L+1+w.length+2+3*k)
      (fun i _=>by simpa only [Nat.add_assoc] using a (3*k+i)),fu,fv,at0,at1]
  have X : mapRow f (X_head S.u S.v (w.getLastD 0) S.start S.middleSeam)=
      X_head J.anchor J.start ((w.map f).getLastD 0) (f S.start) L := by
    rw [oldLast,show w.getLastD 0=S.parent by simp [w,HeadSite.middleSpine,low_snoc]]
    simp only [mapRow,X_head,List.map_cons,List.map_nil,fu,fv,at0,at1]
  change (WideHeadOdd.readZ S.u S.v w S.start S.middleSeam k).map (mapRow f)=_
  simp only [WideHeadOdd.readZ,List.map_append,List.map_singleton,X,rib,tap,last,List.length_map]
  rfl

theorem spine_images {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (ready : Ready F S) (ok : AnchorOK S e J.anchor) :
    S.middleSpine.map (rename S e J)=List.range' (J.start+2) S.middleSpine.length := by
  let w := selectedSpine S e
  let pad := parityPad e
  have p : pad≤1 := by cases e <;> decide
  have ord := selected_ordered S ready e J ok
  apply List.ext_getElem
  · simp
  · intro i a b
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul]
    have lt : i<S.middleSpine.length := by simpa only [List.length_map] using a
    have bound : i+3<step w-1-pad := by
      cases e <;> simp [w,pad,selectedSpine,parityPad,step,HeadSite.middleSpine] at lt ⊢ <;> omega
    have eq : (head S.u S.v w).getD (i+3) 0=S.middleSpine[i] := by
      have showW : w=S.middleSpine++([S.start,S.middleSeam]++if e then [S.next.start] else []) := by
        simp [w,selectedSpine,HeadSite.middleSpine,List.append_assoc]
      rw [head,showW]
      change (S.middleSpine++_).getD i 0=_
      rw [List.getD_append _ _ _ _ lt,List.getD_eq_getElem _ _ lt]
    have h := relocate_head_at (i:=i+3) p ord bound
    rw [eq,if_neg (by omega : ¬i+3=0)] at h
    change rename S e J _=_ at h
    exact h.trans (by omega)

theorem prefix_length {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (J : Frame F) :
    (currentRows S J.preRows J.anchor J.start).length=J.start+S.spine.length+3 := by
  rw [current_count]
  have := J.start_at
  omega

def lateSite {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (ready : Ready F S) (ok : AnchorOK S e J.anchor) : HeadSite k := by
  let H := currentRows S J.preRows J.anchor J.start
  let f := rename S e J
  let L := place S J
  let W := S.middleSpine.map f
  let P := H++[X_head J.anchor J.start (W.getLastD 0) (f S.start) L]
  have I := images S e J ready ok
  have p : f S.start=J.start+S.spine.length+3 := I.start
  have len := prefix_length S J
  have l : L=J.start+S.spine.length+4 := by
    change H.length+1=_
    change H.length=_ at len
    omega
  have stH : Stable H := stable_even_suffix J.stable (evens_unsuitable _ _ _ _ rfl)
  have wn : W=List.range' (J.start+2) (S.spine.length+1) := by
    change S.middleSpine.map (rename S e J)=_
    simpa only [HeadSite.middleSpine,List.length_append,List.length_singleton] using spine_images S e J ready ok
  have old : ∀ x∈W,x<f S.start := by
    intro x hx
    rw [wn] at hx
    obtain ⟨t,lt,eq⟩ := List.mem_range'.mp hx
    omega
  have last : lowAt J.start W=f S.parent := by
    change lowAt J.start ((S.spine++[S.parent]).map f)=_
    rw [List.map_append,List.map_singleton,lowAt_snoc]
  let B := [X_head J.anchor J.start (W.getLastD 0) (f S.start) L]
  have stop : completionPredecessor P (f S.start)=J.start+S.spine.length+2 := by
    change completionPredecessor (H++B) (f S.start)=_
    rw [p,show J.start+S.spine.length+3=J.start+(S.spine.length+3) by omega]
    exact (even_predecessor J.preRows B [S.u,S.v,S.v+1] (selectedSpine S false)
      J.anchor J.start (S.spine.length+3) J.start_at (by omega)
      (by simp [selectedSpine])).trans (by omega)
  exact {
    u := J.anchor
    v := J.start
    head_increases := J.before
    preRows := P
    spine := W
    parent := f S.start
    seam := L
    start := L+1
    start_at := by simp only [P,List.length_append,List.length_singleton,L,place,H]
    parent_large := by omega
    parent_before := by omega
    seam_before := by omega
    older := old
    small := by rw [last]; have := I.parent; change f S.parent=_ at this; omega
    stable := stable_even_suffix stH (by simp [X_head,suitable])
    pred := by rw [stop,last]; exact I.parent.symm }

theorem late_site_pattern {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (ready : Ready F S) (ok : AnchorOK S e J.anchor) :
    (lateSite S e J ready ok).pattern=shiftedPrefix S e J.preRows J.anchor J.start := by
  unfold shiftedPrefix
  rw [show relocate S.u S.v (selectedSpine S e) J.anchor J.start (parityPad e)=rename S e J from rfl,
    readZ_relocated S e J ready ok]
  simp only [lateSite,HeadSite.pattern,HeadSite.cut,WideHeadEven.cutY,WideHeadEven.readY,
    WideHeadOdd.readZ,HeadSite.endY,WideHeadEven.endY,pair_head,List.append_assoc]
  rfl

theorem late_replay {F : Pat} {k : ℕ} (S : HeadSite (k+1)) (e : Bool) (J : Frame F)
    (ready : Ready F S) (ok : AnchorOK S e J.anchor) :
    Replay (2*k+1) (shiftedPrefix S e J.preRows J.anchor J.start)
      ((lateSite S e J ready ok).final k) := by
  rw [←late_site_pattern S e J ready ok]
  exact HeadSite.run k (lateSite S e J ready ok)

end LogicUnity.CrossRepo.WideWarmBareLate
