import LogicUnity.CrossRepo.WideCleanupPop

/-! Reverse the finite chain of archived sites. The earlier
windows are kept in a frozen prefix throughout, separate from
the moving even ribbon on the right. -/
namespace LogicUnity.CrossRepo.WideCleanupRun

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionRibbon WideAlternatingSeam
open LogicUnity.CrossRepo.WideAlternatingRun WideArchive WideCleanupLong WideArchiveEven
open LogicUnity.CrossRepo.WideCleanupPair WideCleanupPop WideNormalizationTrace

theorem stop_bound {S : Slice} {F : Pat} (h : S.Present F) : S.stop≤F.length+1 := by
  obtain ⟨P,T,len,rfl⟩ := h
  simp only [Slice.stop,List.length_append]
  omega

theorem archive_in_final_prefix :
    ∀ (k : ℕ) (C : Site k) (S : Slice), S∈archive k C → S.Present (finalSite k C).preRows
  | 0,C,S,h => by simp [archive] at h
  | k+1,C,S,h => by
    simp only [archive,List.mem_cons] at h
    have pre : C.next.preRows<+:(finalSite k C.next).preRows := by
      rw [final_preRows]
      exact List.prefix_append ..
    rcases h with rfl|rfl|later
    · have e : (oddSlice C).Present C.next.preRows :=
        ⟨C.preRows,(evenSlice C).rows,C.start_at,archive_append C⟩
      exact e.extend pre
    · have e : (evenSlice C).Present C.next.preRows :=
        ⟨C.middleRows,[],C.middle_length,by rw [archive_append]; simp [Site.middleRows,oddSlice]⟩
      exact e.extend pre
    · exact archive_in_final_prefix k C.next _ later

structure Ready {k : ℕ} (F : Pat) (C : Site k) : Prop where
  ordered : C.spine.Pairwise (·<·)
  above : ∀ x∈C.spine,2<x
  present : ∀ S∈archive k C,S.Present F

theorem Ready.next {F : Pat} {k : ℕ} {C : Site (k+1)} (h : Ready F C) : Ready F C.next := by
  refine ⟨next_spine_ordered C h.ordered,?_,?_⟩
  · intro x hx
    have hx' : x∈(C.spine++[C.parent])++[C.start] := hx
    rcases List.mem_append.mp hx' with m|m
    · rcases List.mem_append.mp m with old|par
      · exact h.above _ old
      · rw [List.mem_singleton.mp par]
        exact C.parent_large
    · rw [List.mem_singleton.mp m]
      exact C.parent_large'
  · intro S hS
    exact h.present S (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS))

theorem Ready.odd {F : Pat} {k : ℕ} {C : Site (k+1)} (h : Ready F C) :
    (oddSlice C).Present F := h.present _ (List.mem_cons_self ..)

theorem Ready.even {F : Pat} {k : ℕ} {C : Site (k+1)} (h : Ready F C) :
    (evenSlice C).Present F := h.present _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

structure Frame (F : Pat) where
  preRows : Pat
  anchor : ℕ
  start : ℕ
  retained : F<+:preRows
  stable : Stable preRows
  start_at : preRows.length+1=start
  anchor_large : 2<anchor
  before : anchor<start

def AnchorOK {k : ℕ} (C : Site (k+1)) (even : Bool) (a : ℕ) : Prop :=
  (even=false → a=C.next.start) ∧ (even=true → C.next.start<a)

theorem selected_ordered {F : Pat} {k : ℕ} (C : Site (k+1))
    (h : Ready F C) (even : Bool) (J : Frame F) (anchor : AnchorOK C even J.anchor) :
    (tall (selectedSpine C even) J.anchor J.start (parityPad even)).Pairwise (·<·) := by
  have large := C.parent_large
  have hp := C.parent_before
  have hc := C.seam_before
  have pb := C.parent_before'
  have bend : C.middleSeam<C.next.start := C.next.parent_before.trans C.next.seam_before
  have front : (C.spine++[C.parent,C.start,C.middleSeam]).Pairwise (·<·) := by
    rw [List.pairwise_append]
    refine ⟨h.ordered,by simp [hp.trans hc,pb,(hp.trans hc).trans pb],?_⟩
    intro x hx y hy
    have nx := C.older _ hx
    simp at hy
    omega
  apply tall_ordered _ _ _ J.anchor_large J.before
  · rw [selectedSpine,List.pairwise_append]
    refine ⟨front,by cases even <;> simp,?_⟩
    intro x hx y hy
    cases even with
    | false => simp at hy
    | true =>
      simp at hy
      subst y
      rcases List.mem_append.mp hx with old|new
      · have xx := C.older _ old
        omega
      · simp at new
        omega
  · intro x hx
    simp only [selectedSpine,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (old|p|s|b)|extra
    · exact (h.above _ old)
    · omega
    · omega
    · omega
    · cases even with
      | false => simp at extra
      | true => simp at extra; omega
  · intro x hx
    simp only [selectedSpine,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (old|p|s|b)|extra
    · have xx := C.older _ old
      cases even
      · have := anchor.1 rfl; omega
      · have := anchor.2 rfl; omega
    · cases even
      · have := anchor.1 rfl; omega
      · have := anchor.2 rfl; omega
    · cases even
      · have := anchor.1 rfl; omega
      · have := anchor.2 rfl; omega
    · cases even
      · have := anchor.1 rfl; omega
      · have := anchor.2 rfl; omega
    · cases even with
      | false => simp at extra
      | true => simp at extra; have := anchor.2 rfl; omega

def advance {F : Pat} {k : ℕ} (C : Site (k+1)) (h : Ready F C)
    (even : Bool) (J : Frame F) (anchor : AnchorOK C even J.anchor) : Frame F where
  preRows := shiftedPrefix C even J.preRows J.anchor J.start
  anchor := (currentRows C J.preRows J.anchor J.start).length+1
  start := secondAddress C even J.preRows J.anchor J.start
  retained := (J.retained.trans (List.prefix_append ..)).trans (List.prefix_append ..)
  stable := shifted_stable C even J.preRows J.anchor J.start J.start_at
    (selected_ordered C h even J anchor) J.stable
  start_at := rfl
  anchor_large := by rw [current_count]; omega
  before := by
    rw [secondAddress,second_length,even_width]
    omega

theorem advance_later {F : Pat} {k : ℕ} (C : Site (k+1)) (_h : Ready F C)
    (even : Bool) (J : Frame F) (anchor : AnchorOK C even J.anchor) :
    F.length+1<(advance C _h even J anchor).anchor := by
  have p := J.retained.length_le
  change F.length+1<(currentRows C J.preRows J.anchor J.start).length+1
  rw [current_count]
  omega

def entry {F : Pat} {k : ℕ} (C : Site (k+1)) (even : Bool) (J : Frame F) : Pat :=
  current C even J.preRows J.anchor J.start

def exit {F : Pat} {k : ℕ} (C : Site (k+1)) (J : Frame F) : Pat :=
  J.preRows++evenRows (C.spine++[C.parent]) J.anchor J.start

theorem advance_replay {F : Pat} {k : ℕ} (C : Site (k+1)) (h : Ready F C)
    (even : Bool) (J : Frame F) (anchor : AnchorOK C even J.anchor) :
    Replay 2 (entry C even J) (exit C (advance C h even J anchor)) :=
  pair_replay C even J.preRows J.anchor J.start J.start_at J.anchor_large J.before
    anchor.1 (selected_ordered C h even J anchor) (h.even.extend J.retained) J.stable

def lastSelected : (r : ℕ) → Site (2*r+1) → Site 1
  | 0,C => C
  | r+1,C => lastSelected r C.next.next

theorem advance_length {F : Pat} {k : ℕ} (C : Site (k+1)) (h : Ready F C)
    (even : Bool) (J : Frame F) (anchor : AnchorOK C even J.anchor) :
    (exit C (advance C h even J anchor)).length=(entry C even J).length+2*C.spine.length+3*k+7 := by
  have len := second_length C even J.preRows J.anchor J.start
  rw [even_width] at len
  simp only [exit,advance,List.length_append,evenRows_length,List.length_singleton,
    entry,current]
  omega

theorem sweep_detailed {F : Pat} :
    ∀ (r : ℕ) (C : Site (2*r+1)) (h : Ready F C) (even : Bool) (J : Frame F),
      AnchorOK (lastSelected r C) even J.anchor →
      ∃ K : Frame F, F.length+1<K.anchor ∧
        Replay (3*r+2) (entry (lastSelected r C) even J) (exit C K) ∧
        (exit C K).length+r=(entry (lastSelected r C) even J).length+
          (r+1)*(2*C.spine.length+7*r+7) ∧
        ∃ (e : Bool) (J' : Frame F) (hA : AnchorOK C e J'.anchor), K=advance C h e J' hA
  | 0,C,h,even,J,anchor => by
    exact ⟨advance C h even J anchor,advance_later C h even J anchor,
      advance_replay C h even J anchor,by simpa [lastSelected,Nat.add_assoc] using advance_length C h even J anchor,
      ⟨even,J,anchor,rfl⟩⟩
  | r+1,C,h,even,J,anchor => by
    obtain ⟨K,Klate,first,count,_⟩ := sweep_detailed r C.next.next h.next.next even J anchor
    have inside := stop_bound h.next.odd
    rw [odd_stop] at inside
    have pop : Replay 1 (exit C.next.next K) (entry C true K) :=
      reopen_archived C K.preRows K.anchor K.start (h.next.odd.extend K.retained)
        (by exact inside.trans (le_of_lt Klate)) K.before
    have good : AnchorOK C true K.anchor := by
      refine ⟨by simp,fun _=>?_⟩
      have eh := stop_bound h.even
      rw [even_stop] at eh
      exact eh.trans_lt Klate
    have last := advance_replay C h true K good
    refine ⟨advance C h true K good,advance_later C h true K good,?_,?_,⟨true,K,good,rfl⟩⟩
    · have out := (first.append pop).append last
      rw [show 3*(r+1)+2=3*r+2+1+2 by omega]
      exact out
    · have lenPop : (entry C true K).length+1=(exit C.next.next K).length := by
        unfold entry exit
        rw [after_pair_rows C]
        simp
      have lenLast := advance_length C h true K good
      rw [Site.next_spine,Site.next_spine] at count
      change (exit C (advance C h true K good)).length+(r+1)=
        (entry (lastSelected r C.next.next) even J).length+((r+1)+1)*(2*C.spine.length+7*(r+1)+7)
      ring_nf at lenLast count ⊢
      omega

theorem sweep_exact {F : Pat} (r : ℕ) (C : Site (2*r+1)) (h : Ready F C)
    (even : Bool) (J : Frame F) (anchor : AnchorOK (lastSelected r C) even J.anchor) :
    ∃ K : Frame F, F.length+1<K.anchor ∧
      Replay (3*r+2) (entry (lastSelected r C) even J) (exit C K) ∧
      (exit C K).length+r=(entry (lastSelected r C) even J).length+
        (r+1)*(2*C.spine.length+7*r+7) := by
  obtain ⟨K,late,run,len,_⟩ := sweep_detailed r C h even J anchor
  exact ⟨K,late,run,len⟩

theorem sweep {F : Pat} (r : ℕ) (C : Site (2*r+1)) (h : Ready F C)
    (even : Bool) (J : Frame F) (anchor : AnchorOK (lastSelected r C) even J.anchor) :
    ∃ K : Frame F, F.length+1<K.anchor ∧
      Replay (3*r+2) (entry (lastSelected r C) even J) (exit C K) := by
  obtain ⟨K,late,run,_⟩ := sweep_exact r C h even J anchor
  exact ⟨K,late,run⟩

theorem lastSelected_next : ∀ (r : ℕ) (C : Site (2*r+1)),
    finalSite (2*r+1) C=(lastSelected r C).next
  | 0,_ => rfl
  | r+1,C => lastSelected_next r C.next.next

private theorem last_odd_request (w : List ℕ) (a c : ℕ) :
    oddRow w a c=tallRequest w a c 0 := by simp [oddRow,tallRequest,tall,step]

theorem normalize_even_width_caller (r : ℕ) :
    let C := firstSite (2*r+1)
    let F := (lastSelected r C).next.preRows
    ∃ (h : Ready F C) (e : Bool) (J : Frame F) (hA : AnchorOK C e J.anchor),
      let K := advance C h e J hA
      let Z := WideLimitPair.paired K.preRows K.anchor K.start
      Replay (7*r+8) (header++repeatWord (2*r+2)) Z ∧ case Z=.limit ∧
        Z.length=27*(r+1)*(r+1)+7*(r+1)+6 := by
  let k := 2*r+1
  let C := firstSite k
  let D := lastSelected r C
  let S := D.next
  let F := S.preRows
  have E : finalSite k C=S := lastSelected_next r C
  have ready : Ready F C := by
    refine ⟨by simp [C,firstSite],by simp [C,firstSite],?_⟩
    intro X hx
    have p := archive_in_final_prefix k C X hx
    rw [E] at p
    exact p
  let J : Frame F := {
    preRows := S.cut
    anchor := S.start
    start := S.endY
    retained := (List.prefix_append ..).trans (List.prefix_append ..)
    stable := stable_even_suffix S.middle_stable (by simp [X,suitable])
    start_at := cutY_length _ _ _ _ _ _ S.start_at
    anchor_large := S.parent_large'
    before := by
      have h := S.parent_before'
      dsimp only [Site.middleSeam] at h
      omega
  }
  have anchor : AnchorOK D false J.anchor := ⟨fun _=>rfl,by simp⟩
  have first := candidate_early_run k
  have H : C.final k=entry D false J := by
    rw [final_exact,E]
    have w : S.spine++[S.parent]=selectedSpine D false := by
      simp [S,Site.next,Site.middleSpine,selectedSpine,List.append_assoc]
    rw [w,ribbon,last_odd_request]
    simp [entry,current,currentRows,parityPad,J,List.append_assoc]
  have first' : Replay (2*k+2) (header++repeatWord (k+1)) (entry D false J) := H ▸ first
  obtain ⟨K,_,rest,count,e,J',good,eK⟩ := sweep_detailed r C ready false J anchor
  have rootBase : base<+:C.preRows := by
    change base<+:header++body k++promoted (7+3*k)
    have h : base<+:header := ((List.prefix_append ..).trans (List.prefix_append ..))
    exact (h.trans (List.prefix_append ..)).trans (List.prefix_append ..)
  have fbase : base<+:F := by
    have h := final_preRows k C
    rw [E] at h
    change base<+:S.preRows
    rw [h]
    exact rootBase.trans (List.prefix_append ..)
  have short := short_end C K.preRows K.anchor K.start (by rfl) (by rfl)
    K.start_at K.anchor_large K.before (fbase.trans K.retained) K.stable
  refine ⟨ready,e,J',good,?_⟩
  rw [←eK]
  refine ⟨?_,short.2,?_⟩
  · have whole := (first'.append rest).append short.1
    rw [show 7*r+8=(2*k+2)+(3*r+2)+2 by dsimp [k]; omega]
    exact whole
  · have h0 : (entry D false J).length=5*(2*r+2)*(2*r+2)+4*(2*r+2)+5 := by
      rw [←H]
      exact candidate_early_length k
    have h1 : (WideLimitPair.paired K.preRows K.anchor K.start).length=(exit C K).length := by
      simp [WideLimitPair.paired,exit,C,firstSite,evenRows_length]
    change (exit C K).length+r=(entry D false J).length+(r+1)*(2*C.spine.length+7*r+7) at count
    have hs : C.spine.length=0 := rfl
    rw [h0,hs] at count
    rw [h1]
    ring_nf at count ⊢
    omega

theorem normalize_even_width_exact (r : ℕ) :
    ∃ Z, Replay (7*r+8) (header++repeatWord (2*r+2)) Z ∧ case Z=.limit ∧
      Z.length=27*(r+1)*(r+1)+7*(r+1)+6 := by
  obtain ⟨h,e,J,hA,run,lim,len⟩ := normalize_even_width_caller r
  exact ⟨_,run,lim,len⟩

theorem normalize_even_width (r : ℕ) :
    ∃ Z, Replay (7*r+8) (header++repeatWord (2*r+2)) Z ∧ case Z=.limit := by
  obtain ⟨Z,run,lim,_⟩ := normalize_even_width_exact r
  exact ⟨Z,run,lim⟩

theorem positive_E_normalizes (m : ℕ) :
    ∃ Q Z, E seed (m+1)=some Q ∧ Replay (7*2^m+1) Q Z ∧ case Z=.limit := by
  let r := 2^m-1
  have rp : r+1=2^m := Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.two_pow_pos _))
  have choices : 2*r+2=2^(m+1) := by rw [pow_succ]; omega
  obtain ⟨Z,run,lim⟩ := normalize_even_width r
  rw [choices,show 7*r+8=7*2^m+1 by omega] at run
  exact ⟨_,Z,candidate_E _ ,run,lim⟩

end LogicUnity.CrossRepo.WideCleanupRun

#print axioms LogicUnity.CrossRepo.WideCleanupRun.positive_E_normalizes

#print axioms LogicUnity.CrossRepo.WideCleanupRun.sweep
