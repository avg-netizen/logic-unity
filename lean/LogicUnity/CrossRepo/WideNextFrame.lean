import LogicUnity.CrossRepo.WideSiblingDrain
import LogicUnity.CrossRepo.WideCoreDeletion

/-! The actual cleaned branches, not only a schematic paired
limit, instantiate the sibling-drain grammar. Their retained
caller is the exact relocated index-two archive. -/
namespace LogicUnity.CrossRepo.WideNextFrame

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideCompletionWord WideAlternatingSeam WideAlternatingRun
open LogicUnity.CrossRepo.WideArchive WideCleanupLong WideArchiveEven
open LogicUnity.CrossRepo.WideCleanupPair WideNormalizationTrace
open LogicUnity.CrossRepo.WideRetainedCaller WideNextLimit WideCleanupRun WideCompletionRibbon

theorem actual_caller {k : ℕ} (C : Site (k+1)) (even : Bool) (P : Pat) (u v : ℕ)
    (empty : C.spine=[]) (parent : C.parent=3)
    (pre : P.length+1=v)
    (anchor : even=false → u=C.next.start)
    (ordered : (tall (selectedSpine C even) u v (parityPad even)).Pairwise (·<·)) :
    shiftedPrefix C even P u v=currentRows C P u v++
      caller 3 C.start C.middleSeam u v ((currentRows C P u v).length+1) k := by
  let a := (currentRows C P u v).length+1
  let w := selectedSpine C even
  let pad := parityPad even
  let f := relocate w u v pad
  have source : readZ C.middleSpine C.start C.middleSeam k=archived 3 C.start C.middleSeam k := by
    simp [readZ,archived,Site.middleSpine,empty,parent,low]
  have pad1 : pad≤1 := by cases even <;> decide
  have good : 2<step w-1-pad := by
    cases even <;> simp [w,selectedSpine,step,pad,parityPad]
  have at0 := relocate_head_at (w:=w) (a:=u) (c:=v) (pad:=pad) (i:=0) pad1 ordered (by omega)
  have at1 := relocate_head_at (w:=w) (a:=u) (c:=v) (pad:=pad) (i:=1) pad1 ordered (by omega)
  have at2 := relocate_head_at (w:=w) (a:=u) (c:=v) (pad:=pad) (i:=2) pad1 ordered good
  have z : f 0=u := at0
  have o : f 1=v := by change f 1=v+1-1 at at1; simpa using at1
  have t : f 2=v+1 := by
    change f 2=v+2-1 at at2
    rw [at2]
    omega
  obtain ⟨rp,rs⟩ := selected_images C even u v ordered
  have f3 : f 3=v+2 := by simpa only [parent,empty,List.length_nil,Nat.add_zero] using rp
  have fp : f C.start=v+3 := by simpa only [empty,List.length_nil,Nat.add_zero] using rs
  obtain ⟨left,_⟩ := selected_cuts C even u v anchor
  have own := current_own C even P u v pre
  have prior : 3<C.start := by
    have p := C.parent_before
    have q := C.seam_before
    omega
  have q := C.parent_before'
  change currentRows C P u v++(readZ C.middleSpine C.start C.middleSeam k).map (mapRow f)=_
  rw [source]
  congr 1
  unfold caller
  apply List.map_congr_left
  intro r hr
  simp only [mapRow,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x hx
  rcases archived_entries k (by decide : 2<3) prior q r hr x hx with rfl|rfl|rfl|rfl|rfl|⟨lo,hi⟩
  · exact z
  · exact o
  · exact t
  · exact f3
  · rw [fp,redirect]
    split_ifs <;> omega
  · change (if x<fromEnd (tall w u v pad) (step w+2) then _ else _)=_
    rw [left,if_neg (not_lt.mpr lo),own]
    unfold redirect
    split_ifs <;> omega

abbrev InitialSite (r : ℕ) := firstSite (2*r+1)
abbrev Frozen (r : ℕ) := (lastSelected r (InitialSite r)).next.preRows

structure CallerShape (F : WideSiblingDrain.Frame 0) (k : ℕ) : Prop where
  shape : ∃ P : Pat, ∃ u v p₁ p₂ : ℕ,
    3<u ∧ u<v ∧ 3<p₁ ∧ p₁<p₂ ∧ p₂<u ∧ P.length+1=v ∧ Stable P ∧
    F.older=P++evenRows [3,p₁,p₂] u v ∧ F.owner=v+4 ∧
    F.window=caller 3 p₁ p₂ u v F.owner k ∧ WideCoreDeletion.SeamRead P p₁ p₂ ∧
    p₁=9+3*(k+1) ∧ WideCompletionSecond.oldPrefix (k+1)<+:P

/-- A frame of width exactly three times the original word
count, extracted from the actual normalized terminal. -/
theorem frame_from_advance (r : ℕ) (h : Ready (Frozen r) (InitialSite r))
    (even : Bool) (J : WideCleanupRun.Frame (Frozen r))
    (hA : AnchorOK (InitialSite r) even J.anchor) :
    let K := advance (InitialSite r) h even J hA
    ∃ F : WideSiblingDrain.Frame 0,
      K.preRows=F.older++F.window ∧
      K.anchor=F.owner ∧ K.start=F.childAt ∧
      Stable (F.older++F.window) ∧ F.window.length=3*(2*r+2) ∧ CallerShape F (2*r) := by
  let C := InitialSite r
  let K := advance C h even J hA
  let U := currentRows C J.preRows J.anchor J.start
  let a := U.length+1
  let W := caller 3 C.start C.middleSeam J.anchor J.start a (2*r)
  have empty : C.spine=[] := rfl
  have parent : C.parent=3 := rfl
  have ordered := selected_ordered C h even J hA
  have e : K.preRows=U++W := actual_caller C even J.preRows J.anchor J.start
    empty parent J.start_at hA.1 ordered
  have width : W.length=3*(2*r+2) := caller_length _ _ _ _ _ _ _
  have eq : a+W.length=K.start := by
    have len := K.start_at
    rw [e,List.length_append] at len
    dsimp only [a]
    omega
  have prior : 3<C.start := by have := C.parent_before; have := C.seam_before; omega
  have before : C.start<C.middleSeam := C.parent_before'
  have av : J.start+3<a := by
    have n := current_count C J.preRows J.anchor J.start
    have l := J.start_at
    change J.start+3<(currentRows C J.preRows J.anchor J.start).length+1
    rw [n,empty]
    simp only [List.length_nil,Nat.add_zero]
    omega
  let F : WideSiblingDrain.Frame 0 := {
    older := U
    window := W
    owner := a
    childAt := K.start
    owner_at := rfl
    window_at := eq
    window_nonempty := by omega
    owner_large := by omega
    bounded := by
      rw [←eq,width]
      exact caller_bound _ (by decide) prior before J.before.le av
    base_in_older := by
      have prefix0 : base<+:C.preRows := by
        change base<+:header++body (2*r+1)++promoted (7+3*(2*r+1))
        have H : base<+:header := (List.prefix_append ..).trans (List.prefix_append ..)
        exact (H.trans (List.prefix_append ..)).trans (List.prefix_append ..)
      have ev := final_preRows (2*r+1) C
      rw [lastSelected_next] at ev
      have pf : C.preRows<+:Frozen r := by
        change C.preRows<+:(lastSelected r C).next.preRows
        rw [ev]
        exact List.prefix_append ..
      exact ((prefix0.trans pf).trans J.retained).trans (List.prefix_append ..)
    }
  refine ⟨F,e,rfl,rfl,e ▸ K.stable,width,?_⟩
  have strong : 3<J.anchor := by
    have HB : C.middleSeam<C.next.start := C.next.parent_before.trans C.next.seam_before
    cases even
    · have e : J.anchor=C.next.start := hA.1 rfl
      omega
    · have e : C.next.start<J.anchor := hA.2 rfl
      omega
  have beforeLen : F.owner=J.start+4 := by
    change (currentRows C J.preRows J.anchor J.start).length+1=J.start+4
    rw [current_count,empty]
    simp only [List.length_nil,Nat.add_zero]
    have h := J.start_at
    omega
  have sep : C.middleSeam<J.anchor := by
    have h := C.next.parent_before.trans C.next.seam_before
    change C.middleSeam<C.next.start at h
    cases even
    · rw [hA.1 rfl]; exact h
    · exact h.trans (hA.2 rfl)
  have seen : C.preRows<+:J.preRows := by
    have ev := final_preRows (2*r+1) C
    rw [lastSelected_next] at ev
    have pf : C.preRows<+:Frozen r := by
      change C.preRows<+:(lastSelected r C).next.preRows
      rw [ev]
      exact List.prefix_append ..
    exact pf.trans J.retained
  refine ⟨⟨J.preRows,J.anchor,J.start,C.start,C.middleSeam,strong,J.before,
    prior,before,sep,J.start_at,J.stable,?_,beforeLen,rfl,
    WideCoreDeletion.seam_in_initial_site C J.preRows parent (h.odd.extend J.retained),rfl,seen⟩⟩
  simp [F,U,currentRows,selectedSpine,empty,parent]

theorem nextLimit_frame (m : ℕ) :
    ∃ F : WideSiblingDrain.Frame 0,
      nextLimit m=WideLimitPair.paired (F.older++F.window) F.owner F.childAt ∧
      Stable (F.older++F.window) ∧ F.window.length=3*2^(m+1) ∧ CallerShape F (2^(m+1)-2) := by
  let r := 2^m-1
  have rp : r+1=2^m := Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.two_pow_pos _))
  have count : 2*r+2=2^(m+1) := by rw [pow_succ]; omega
  obtain ⟨h,even,J,hA,run,_,_⟩ := normalize_even_width_caller r
  let K := advance (InitialSite r) h even J hA
  obtain ⟨F,p,a,c,safe,width,shape⟩ := frame_from_advance r h even J hA
  have trace : Replay (7*r+8) (header++repeatWord (2*r+2))
      (WideLimitPair.paired K.preRows K.anchor K.start) := run
  rw [count,show 7*r+8=7*2^m+1 by omega,p,a,c] at trace
  obtain ⟨Q,E,other,_⟩ := nextLimit_spec m
  have e : Q=header++repeatWord (2^(m+1)) :=
    Option.some.inj (E.symm.trans (candidate_E _))
  rw [e] at other
  have rr : 2*r=2^(m+1)-2 := by omega
  exact ⟨F,replay_deterministic other trace,safe,by rwa [count] at width,rr ▸ shape⟩

noncomputable def nextFrame (m : ℕ) : WideSiblingDrain.Frame 0 :=
  Classical.choose (nextLimit_frame m)

theorem seed_rank_iff_drained_frames :
    (∃ α, HasRankRaw seed α) ↔
      ∀ m n : ℕ, ∀ path : WideSiblingDrain.Choices (2^(n+1)),
        ∃ α, HasRankRaw
          (WideSiblingDrain.drain (2^(n+1)) ((nextFrame m).withCount (2^(n+1))) path).pattern α := by
  rw [seed_rank_exists_iff]
  constructor
  · intro h m
    have eq := (Classical.choose_spec (nextLimit_frame m)).1
    have R := h m
    rw [eq] at R
    exact (WideSiblingDrain.paired_rank_iff_drained (nextFrame m)).mp R
  · intro h m
    have eq := (Classical.choose_spec (nextLimit_frame m)).1
    rw [eq]
    exact (WideSiblingDrain.paired_rank_iff_drained (nextFrame m)).mpr (h m)

end LogicUnity.CrossRepo.WideNextFrame

#print axioms LogicUnity.CrossRepo.WideNextFrame.nextLimit_frame
#print axioms LogicUnity.CrossRepo.WideNextFrame.seed_rank_iff_drained_frames
