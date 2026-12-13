import LogicUnity.Lanes.AstraA8.HistoryClippedReframe

/-! A sparse literal copy need not mark all older names in the
numeric band. Only marked roots and their above-floor predecessor
paths are needed to carry the rank comparison. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {H K B W : Pat} {L : ℕ→Prop} {f : ℕ→ℕ} {b : ℕ} {r : R}

/-- Every reachable above-floor predecessor of a marked old root
is marked and carried. At the bottom only the stop condition is
retained, so arbitrary holes below or off that route are allowed. -/
def ScopedClip (H K : Pat) (L : ℕ→Prop) (f : ℕ→ℕ) (b : ℕ) : Prop :=
  ∀ x, L x → b<x → x≤H.length →
    (b<predecessor H x → L (predecessor H x) ∧ predecessor K (f x)=f (predecessor H x)) ∧
    (predecessor H x≤b → predecessor K (f x)≤f b)

theorem scoped_clip_of_full (c : ClippedArchive H K f b) (mark : ∀ x≥b,L x) :
    ScopedClip H K L f b := by
  intro x _ hi bound
  exact ⟨fun p=>⟨mark _ p.le,(c x hi bound).1 p⟩,(c x hi bound).2⟩

theorem ScopedClip.append_suffix (c : ScopedClip H K L f b)
    (F : Ren H.length K.length L f) (v : Valid (H++B)) (on : OnRows L B) (mark : L b) :
    ScopedClip (H++B) (K++B.map (mapRow f)) L f b := by
  intro x use above bound
  by_cases old : x≤H.length
  · have hdr := RawSpineCompletion.preceding_same
      (RawPersistentPrefix.prefix_take (List.prefix_append H B) le_rfl) (by omega : 0<x) old
    have fpos : 0<f x := by
      rw [←F.fix 0 (by omega)]
      exact F.lt (F.small _ (by omega)) use (by omega)
    have hdr' := RawSpineCompletion.preceding_same
      (RawPersistentPrefix.prefix_take (List.prefix_append K (B.map (mapRow f))) le_rfl) fpos (F.low use old)
    rw [←hdr,←hdr']
    exact c x use above old
  have e := mapped_predecessor F (by omega : H.length<x) bound
  have p := predecessor_supported v on (by omega : H.length<x) bound
  rw [e]
  refine ⟨fun _=>⟨p,rfl⟩,?_⟩
  intro low
  rcases low.eq_or_lt with eq|lt
  · rw [eq]
  exact (F.lt p mark lt).le

theorem ScopedClip.path {P Q : Pat} {x lo : ℕ} {T : Row}
    (F : Ren H.length K.length L f) (c : ScopedClip P Q L f b)
    (v : Valid P) (mark : L b) (atLo : L lo) (above : b≤lo)
    (lx : lo<x) (bound : x≤P.length) (used : L x)
    (p : Wide.Path P lo x T) :
    (∀ y∈T,L y) ∧ Wide.Path Q (f lo) (f x) (T.map f) := by
  induction T generalizing x with
  | nil =>
    have bx := above.trans_lt lx
    refine ⟨by simp,?_⟩
    change predecessor Q (f x)≤f lo
    by_cases stop : predecessor P x≤b
    · have e := (c x used bx bound).2 stop
      rcases above.eq_or_lt with rfl|l
      · exact e
      exact e.trans (F.lt mark atLo l).le
    have src : predecessor P x≤lo := p
    obtain ⟨sup,hit⟩ := (c x used bx bound).1 (by omega)
    rw [hit]
    rcases src.eq_or_lt with e|l
    · rw [e]
    exact (F.lt sup atLo l).le
  | cons y T ih =>
    have byy := above.trans_lt p.2.1
    obtain ⟨sup,hit⟩ := (c x used (above.trans_lt lx) bound).1 (p.1.symm ▸ byy)
    rw [p.1] at sup hit
    have earlier : y≤P.length := by rw [←p.1];exact (predecessor_lt v (by omega) bound).le.trans bound
    obtain ⟨rest,q⟩ := ih p.2.1 earlier sup p.2.2
    refine ⟨?_,⟨hit,F.lt atLo sup p.2.1,q⟩⟩
    intro z mz
    rcases List.mem_cons.mp mz with rfl|m
    · exact sup
    exact rest _ m

theorem ScopedClip.mixed_demands (c : ScopedClip H K L f b) (F : Ren H.length K.length L f)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f))) (on : OnRows L B)
    (mixed : MixedBand b B) (mark : L b) :
    DemandedRoutes H K L f B := by
  have whole := c.append_suffix F v on mark
  intro t mt awake
  rcases mixed t mt with band|forest
  · obtain ⟨i,hi,e⟩ := List.getElem_of_mem (List.mem_append_right H mt)
    have row := v.rows i hi
    rw [e] at row
    have bs := gap_bounds row awake
    have shape := suitable_size row awake
    have low := band_lower row awake band
    have lower : L (gapLo t) := by
      unfold gapLo
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact on _ mt _ (List.getElem_mem _)
    have upper : L (gapHi t) := by
      unfold gapHi
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact on _ mt _ (List.getElem_mem _)
    have src : gapHi t≤(H++B).length := by omega
    have path := (names_iff v bs.1 src).mp rfl
    obtain ⟨keep,move⟩ := whole.path F v mark lower low bs.1 src upper path
    obtain ⟨j,hj,e'⟩ := List.getElem_of_mem (List.mem_append_right K (List.mem_map_of_mem (f:=mapRow f) mt))
    have dst := w.rows j hj
    rw [e'] at dst
    have aw : suitable (mapRow f t).1=true := by simpa only [mapRow,suitable,List.length_map] using awake
    have bt := gap_bounds dst aw
    refine ⟨fun x mx=>keep _ (by simpa only [List.mem_reverse] using mx),?_⟩
    apply (names_iff w bt.1 (by omega)).mpr
    simpa only [gapLo,gapHi,mapRow,F.get,←List.map_reverse] using move
  have here := forest_no_gap v forest awake
  have there := forest_no_gap w ((forest_band_map_iff F mark (on _ mt)).mpr forest)
    (by simpa only [mapRow,suitable,List.length_map] using awake)
  rw [here,there,List.map_nil]
  exact ⟨by simp, rfl⟩

theorem ScopedClip.local_routes
    (clip : ScopedClip H K L f b) (F : Ren H.length K.length L f) (b3 : 3≤b) (bH : b≤H.length)
    (on : OnRows L B) (band : MixedBand b B) (mark : L b) :
    LocalRoutes H K L f (K++B.map (mapRow f)) := by
  intro C r form seen inside active v U cp vu wu onU
  have e : B.map (mapRow f)=(C++[r]).map (mapRow f) := by
    apply List.append_cancel_left (as:=K)
    simpa only [List.map_append,List.map_singleton,List.append_assoc] using form
  have same := marked_pat_map_inj F on active e
  have bandC : MixedBand b (C++[r]) := same ▸ band
  have row := rowAt_last v
  have inH : H.length<cutLo r := by
    by_contra! old
    have h := active r (by simp) (cutLo r) (end_mem (by omega) row.step_fits)
    change K.length<fromEnd (r.1.map f) (r.2+2) at inside
    rw [F.last] at inside
    exact inside.not_ge (F.low h old)
  have kindTarget : Raw.kind (K++C.map (mapRow f)++[mapRow f r])=.M := by
    rw [form] at seen
    unfold Raw.case at seen
    split at seen
    · contradiction
    split at seen
    · contradiction
    exact seen
  have kindSource := (kind_map F (active r (by simp))).symm.trans kindTarget
  have sourceCase : Raw.case (H++C++[r])=.M := by
    unfold Raw.case
    rw [if_neg (by simp only [List.length_append,List.length_singleton];have := F.baseLen;omega),
      cp,if_neg (by simp),kindSource]
  exact clip.mixed_demands F vu wu onU (mixed_band_copied v bandC inH bH b3 sourceCase cp) mark

/-- Internal tests require no dense band of admitted names.
Only the actually followed marked predecessor paths have to match
above the cutoff. -/
theorem scoped_test_accessible (clip : ScopedClip H K L f b) (F : Ren H.length K.length L f)
    (b3 : 3≤b) (bH : b≤H.length) (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (band : MixedBand b B) (mark : L b) (rank : Ranked (H++B)) :
    Acc (TestStep K) (K++B.map (mapRow f)) :=
  mixed_test_accessible_by_guards F b3 bH v w source left right on band mark
    (fun _ tracked mixed=>clip.local_routes F b3 bH tracked mixed mark) rank

/-- Rebind an actual moving M to its proper native donor using a
sparse clipped archive. No ambient dense marking is needed, and a
wholly old read gives a strict raw native descent. -/
theorem scoped_literal_boundary (v : Valid (W++[r])) (stable : Stable (W++[r]))
    (pre : Ranked W) (caseM : Raw.case (W++[r])=.M) (fail : ¬Ranked (W++[r]))
    (high : 3≤hd r) (fit : Fits r (spanRows W r))
    (b3 : 3≤b) (bb : b<cutLo r) (marked : Dom r b) (band : MixedBand b (spanRows W r))
    (old : ScopedClip (W.take (cutLo r-1)) W (Dom r) (act r) b) :
    let native := W.take (cutLo r-1)++spanRows W r
    Ranked native ∧
    (cutHi r≤W.length → TransGen (StepR rawStep) native W) ∧
    ∃ X D q Y, M (W++[r])=some X ∧
      ReflTransGen (TestStep W) (W++D++[q]) X ∧
      Valid (W++D++[q]) ∧ Stable (W++D++[q]) ∧ A (W++D) ∧
      ¬A (W++D++[q]) ∧ StepR rawStep Y (W++D++[q]) ∧ ¬A Y ∧
      ((Raw.case (W++D++[q])=.M ∧ cutLo q≤W.length) ∨
       (Raw.case (W++D++[q])=.limit ∧ src q≤W.length)) := by
  intro native
  let H := W.take (cutLo r-1)
  let B := spanRows W r
  have row := rowAt_last v
  have bounds := cuts row
  have h : 3≤cutLo r := high.trans (head_le_cut row.increasing row.step_fits)
  have len : H.length=cutLo r-1 := by unfold H;rw [List.length_take];omega
  have head : base<+:H := List.prefix_of_prefix_length_le v.starts ((List.take_prefix ..).trans (List.prefix_append W _))
    (by change 2≤H.length;omega)
  have preW : base<+:W := head.trans (List.take_prefix ..)
  have vw := v.prefix preW (List.prefix_append ..)
  have stW := RawStableFrontier.stable_prefix v stable (List.prefix_append ..)
  have stH : Stable H := RawStableFrontier.stable_prefix vw stW (List.take_prefix (cutLo r-1) W)
  have readPre : H++B<+:W := by
    unfold H B spanRows
    rw [←List.take_add]
    exact List.take_prefix ..
  have vb := vw.prefix (head.trans (List.prefix_append ..)) readPre
  have sb := RawStableFrontier.stable_prefix vw stW readPre
  have rb : Ranked (H++B) := by
    rcases readPre.length_le.eq_or_lt with e|lt
    · have same := readPre.eq_of_length_le e.ge
      rwa [same]
    have descend := RawStablePrefixAccess.complete_proper_prefix_strict vw stW pre
      ((head.trans (List.prefix_append ..)).length_le) lt
    have eq := (List.prefix_iff_eq_take.mp readPre).symm
    rw [eq] at descend
    exact (ranked_iff_acc vb).mpr (acc_transGen_iff.mp
      ((acc_transGen_iff.mpr ((ranked_iff_acc vw).mp pre)).inv descend))
  have F : Ren H.length W.length (Dom r) (act r) := by rw [len];exact act_ren row high
  have cp := copied_of_fits v high fit
  have vc := copied_valid v cp
  have demand := old.mixed_demands F vb vc fit.dom band marked
  have aligned := (finish_of_demanded_routes F vb vc stH stW fit.dom demand).1
  rw [finish_stable vb sb,List.drop_left] at aligned
  have run := (finish_copy v cp).1.trans (congrArg some aligned)
  have bad : ¬A (W++B.map (mapRow (act r))) := by
    intro good
    apply fail
    apply (ranked_iff_acc v).mpr
    refine Acc.intro _ ?_
    rintro X ⟨j,e⟩
    rw [step_M caseM run e]
    exact good
  have target := RawStableSweep.M_stabilizes v run
  have ac := scoped_test_accessible old F b3 (show b≤H.length from by rw [len];omega) vb vc sb stH stW fit.dom band marked rb
  have ext := external_failure_of_test_acc (by omega : 2≤W.length) vc target ⟨_,rfl⟩ ac
    ((ranked_iff_acc vw).mp pre) bad
  refine ⟨rb,?_,?_⟩
  · intro oldRead
    have x : (H++B).length<W.length := by
      rw [List.length_append,len,span_length (by omega : 0<cutLo r) oldRead]
      omega
    have smaller := RawStablePrefixAccess.complete_proper_prefix_strict vw stW pre vb.base_len x
    rwa [←List.prefix_iff_eq_take.mp readPre] at smaller
  obtain ⟨D,q,Y,a,b,c,d,e,g,j⟩ := ext
  exact ⟨_,D,q,Y,run,a,b,c,d,e,g,j⟩

/-- Executable guard for a sparse clipped archive. Unmarked roots
are skipped, and the last edge is checked only as an inequality. -/
def scopedGuard (H K : Pat) (S : ℕ→Bool) (f : ℕ→ℕ) (b : ℕ) : Bool :=
  (List.range (H.length+1)).all fun x =>
    if b<x ∧ S x=true then
      if b<predecessor H x then
        S (predecessor H x) && decide (predecessor K (f x)=f (predecessor H x))
      else decide (predecessor K (f x)≤f b)
    else true

theorem scopedGuard_iff {S : ℕ→Bool} :
    scopedGuard H K S f b=true ↔ ScopedClip H K (fun x=>S x=true) f b := by
  rw [scopedGuard,List.all_eq_true]
  constructor
  · intro h x sx bx bound
    have p := h x (List.mem_range.mpr (by omega))
    rw [if_pos ⟨bx,sx⟩] at p
    by_cases step : b<predecessor H x
    · simp only [if_pos step,Bool.and_eq_true,decide_eq_true_eq] at p
      exact ⟨fun _=>p,fun outside=>(step.not_ge outside).elim⟩
    simp only [if_neg step,decide_eq_true_eq] at p
    exact ⟨fun inside=>(step inside).elim,fun _=>p⟩
  intro h x mx
  by_cases need : b<x ∧ S x=true
  · rw [if_pos need]
    have bound : x≤H.length := by have := List.mem_range.mp mx;omega
    obtain ⟨active,stop⟩ := h x need.2 need.1 bound
    by_cases inside : b<predecessor H x
    · have m := active inside
      simp [inside,m.1,m.2]
    simp [inside,stop (by omega)]
  rw [if_neg need]

#print axioms scopedGuard_iff
#print axioms scoped_literal_boundary
#print axioms scoped_test_accessible
#print axioms ScopedClip.append_suffix
#print axioms ScopedClip.path
#print axioms ScopedClip.mixed_demands
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
