import LogicUnity.CrossRepo.WideLateProducerRead
import LogicUnity.CrossRepo.WideOffsetBottom

/-! New suitable rows in the copied gap read the same parent
and predecessor as the original body. The first row read by
the bottom supplies exactly that predecessor after translation.
Thus a supported actual copied gap needs no extra completion. -/
namespace LogicUnity.CrossRepo.WideLateArchiveBand

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideWarmRun WideWarmRibbon WideWarmSweep WideWarmEven WideWarmTall
open LogicUnity.CrossRepo.WideWarmBareLate WideWarmSourceCopies WideWarmYShift WideWarmPair
open LogicUnity.CrossRepo.WideOuterHeadBody WideLateCanonicalBand WideLateProducerRead
open LogicUnity.CrossRepo.WideLateTransfer WidePackedBottom WideHeadCompletion WideNormalizationTrace
open LogicUnity.CrossRepo.WideAlternatingSeam (Y Z)
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableCopy

def Anchored (r : Row×ℕ) (p lo : ℕ) : Prop :=
  r.2<r.1.length ∧ gapHi r=p ∧ gapLo r=lo

theorem body_anchors {k : ℕ} (L : HeadSite k) (ne : L.spine≠[]) :
    ∀ r∈[leadX L]++tail L++[y L],suitable r.1=true→
      Anchored r L.parent (L.spine.getLastD 0) := by
  intro r hr fit
  simp only [tail,WideHeadEven.readY,ribbonHead,List.mem_append,List.mem_singleton] at hr
  rcases hr with (rfl|(((ev|rfl)|word)|rfl))|rfl
  · simp [leadX,X_head,suitable] at fit
  · have no := evens_unsuitable [L.u,L.v,L.v+1] L.spine L.parent L.start rfl _ ev
    rw [no] at fit
    contradiction
  · refine ⟨by simp [oddHead] <;> omega,?_,?_⟩
    · exact oddHead_hi _ _ _ _ rfl
    · exact oddHead_low _ _ _ _ rfl ne
  · have no := WideHeadEven.tape_head_unsuitable _ _ _ _ _ _ _ _ word
    rw [no] at fit
    contradiction
  · simp [X_head,suitable] at fit
  · simp [y,Y,suitable] at fit

theorem anchored_map {r : Row×ℕ} {hi lo : ℕ} (h : Anchored r hi lo) (f : ℕ→ℕ) :
    Anchored (mapRow f r) (f hi) (f lo) := by
  rcases h with ⟨i,e₁,e₂⟩
  refine ⟨by simpa only [mapRow,List.length_map] using i,?_,?_⟩
  · change (r.1.map f).getD r.2 0=f hi
    exact (map_getD f r.1 i).trans (congrArg f e₁)
  · change (r.1.map f).getD (r.2-1) 0=f lo
    exact (map_getD f r.1 (by omega)).trans (congrArg f e₂)

theorem extra_anchors {h d : ℕ} {B D : Body h d} {F : Pat} {k : ℕ}
    (S : HeadSite (k+1)) (e : Bool) (J : Frame F) (R : Ready F S) (ok : AnchorOK S e J.anchor)
    (eq : B.prefix=shiftedPrefix S e J.preRows J.anchor J.start)
    (atBody : B.H.a=place S J) (move : B.reads D)
    {G : Pat} (g : D.pre=currentRows S J.preRows J.anchor J.start++G) :
    let L := lateSite S e J R ok
    ∀ r∈G,suitable r.1=true→Anchored r L.parent (L.spine.getLastD 0) := by
  let L := lateSite S e J R ok
  let A := currentRows S J.preRows J.anchor J.start
  have fields := late_prefix_fields S e J R ok
  have shape : B.prefix=A++([leadX L]++tail L++[y L]) := by
    rw [eq,←late_site_pattern S e J R ok,pattern_tail,fields.1]
    simp only [A,L,List.append_assoc]
  obtain ⟨pre,body⟩ := split_body B shape atBody.symm
  obtain ⟨δ,_,_,_,arch,_⟩ := move
  have gap : D.pre.drop B.pre.length=G := by rw [pre,g,List.drop_left]
  have ne : L.spine≠[] := by
    change S.middleSpine.map (rename S e J)≠[]
    simp [HeadSite.middleSpine]
  have a : B.H.a=L.seam := atBody.trans fields.2.2.2.symm
  dsimp only
  intro r hr fit
  obtain ⟨s,hs,n,rfl⟩ := arch r (gap.symm ▸ hr) fit
  have suitableOld : suitable s.1=true := by simpa only [mapRow,suitable,List.length_map] using fit
  rw [body] at hs
  have h := anchored_map (body_anchors L ne s hs suitableOld) (sh B.H.a n)
  have before := L.parent_before
  have older : L.spine.getLastD 0<L.parent := fields.2.2.1
  change Anchored (mapRow (sh B.H.a n) s) L.parent (L.spine.getLastD 0)
  simpa only [sh,if_pos (by omega : L.parent<B.H.a),
      if_pos (by omega : L.spine.getLastD 0<B.H.a)] using h

theorem local_from_archive {k : ℕ} (T : HeadSite k) (packed : Packed T) (sp : T.spine≠[])
    (nz : 0<T.u) (P : Pat) (a c : ℕ) (addr : P.length+1=c) (ac : a<c)
    (r0 : Row×ℕ) (G : Pat)
    (row : fromEnd r0.1 3=T.spine.getLastD 0)
    (even : suitable r0.1=false)
    (anchors : ∀ r∈G,suitable r.1=true→Anchored r T.parent (T.spine.getLastD 0)) :
    let Q := P++evens [T.u,T.v,T.v+1] (bottomSpine T false) a c
    let f := bottomMap T.u T.v a c
    let K := Q++([r0]++G).map (mapRow f)
    ∀ r∈([r0]++G).map (mapRow f),suitable r.1=true→Local K r := by
  intro Q f K r mem fits
  let j := Q.length+1
  have uv := T.head_increases
  have p := packed.2
  have jEq : j=c+T.spine.length+2 := by simp [j,Q,evens_length,bottomSpine] <;> omega
  have high (x : ℕ) (hx : T.v≤x) : f x=c+x-T.v := by
    simp [f,bottomMap,show ¬x<T.u by omega,show x≠T.u by omega]
  have floor : f (T.spine.getLastD 0)=j-1 := by
    rw [packed_last T packed sp,high _ (by omega),jEq]
    omega
  have parent : f T.parent=j := by rw [high _ (by omega),jEq]; omega
  have fz : f 0=0 := if_pos nz
  have pred : completionPredecessor K j=j-1 := by
    have a := WideOffsetBottom.pred_mapped_first Q (G.map (mapRow f)) r0 f fz
    simpa only [K,List.map_append,List.map_singleton,List.append_assoc,row,floor,j] using a
  obtain ⟨s,old,rfl⟩ := List.mem_map.mp mem
  have fit0 : suitable s.1=true := by simpa only [mapRow,suitable,List.length_map] using fits
  rcases List.mem_append.mp old with first|body
  · obtain rfl := List.mem_singleton.mp first
    rw [even] at fit0
    contradiction
  · obtain ⟨_,hi,lo⟩ := anchored_map (anchors s body fit0) f
    rw [parent] at hi
    rw [floor] at lo
    change gapHi (mapRow f s)≤gapLo (mapRow f s) ∨
      (gapHi (mapRow f s)-1<K.length ∧ completionPredecessor K (gapHi (mapRow f s))≤gapLo (mapRow f s))
    rw [hi,lo,pred]
    exact Or.inr ⟨by simp only [K,List.length_append,List.length_map,List.length_singleton,j]; omega,le_rfl⟩

end LogicUnity.CrossRepo.WideLateArchiveBand
