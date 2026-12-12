import LogicUnity.CrossRepo.WideWarmPortPop

/-! Reverse traversal of complete warm archive pairs. The
original frozen archive is a prefix of all intermediate sites. -/
namespace LogicUnity.CrossRepo.WideWarmPortSweep

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideCleanupRun (stop_bound)
open LogicUnity.CrossRepo.WideAlternatingSeam WideWarmPortRun WideWarmPortArchive WideHeadEven
open LogicUnity.CrossRepo.WideCompletionWord
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadCompletion WideWarmPortTall WideWarmPortEven
open LogicUnity.CrossRepo.WideWarmPortPair WideWarmPortPop WideNormalizationTrace

theorem archive_in_final_prefix :
    ∀ (k : ℕ) (C : HeadSite k) (S : Slice), S∈archive k C → S.Present (HeadSite.last k C).preRows
  | 0,C,S,h => by simp [archive] at h
  | k+1,C,S,h => by
    simp only [archive,List.mem_cons] at h
    have pre : C.next.preRows<+:(HeadSite.last k C.next).preRows := by
      rw [final_preRows]
      exact List.prefix_append ..
    rcases h with rfl|rfl|later
    · have e : (oddSlice C).Present C.next.preRows :=
        ⟨C.preRows,(evenSlice C).rows,C.start_at,archive_append C⟩
      exact e.extend pre
    · have e : (evenSlice C).Present C.next.preRows :=
        ⟨C.middleRows,[],C.middle_length,by rw [archive_append]; simp [HeadSite.middleRows,oddSlice]⟩
      exact e.extend pre
    · exact archive_in_final_prefix k C.next _ later

structure Ready {k : ℕ} (F : Pat) (C : HeadSite k) : Prop where
  ordered : C.spine.Pairwise (·<·)
  above : ∀ x∈C.spine,C.q<x
  present : ∀ S∈archive k C,S.Present F

theorem Ready.next {F : Pat} {k : ℕ} {C : HeadSite (k+1)} (h : Ready F C) : Ready F C.next := by
  refine ⟨next_ordered C h.ordered,?_,?_⟩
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

theorem Ready.odd {F : Pat} {k : ℕ} {C : HeadSite (k+1)} (h : Ready F C) :
    (oddSlice C).Present F := h.present _ (List.mem_cons_self ..)

theorem Ready.even {F : Pat} {k : ℕ} {C : HeadSite (k+1)} (h : Ready F C) :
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

def AnchorOK {k : ℕ} (C : HeadSite (k+1)) (even : Bool) (a : ℕ) : Prop :=
  (even=false → a=C.next.start) ∧ (even=true → C.next.start<a)

theorem anchor_above {k : ℕ} (C : HeadSite (k+1)) (e : Bool) (a : ℕ)
    (h : AnchorOK C e a) : C.q<a := by
  have later : C.start<C.next.start := by
    have h₁ := C.parent_before'
    have h₂ := C.next.parent_before.trans C.next.seam_before
    change C.middleSeam<C.next.start at h₂
    omega
  have old := C.parent_large'
  cases e
  · rw [h.1 rfl]; omega
  · have := h.2 rfl; omega

theorem selected_ordered {F : Pat} {k : ℕ} (C : HeadSite (k+1))
    (h : Ready F C) (even : Bool) (J : Frame F) (anchor : AnchorOK C even J.anchor) :
    (tall C.u C.v C.q (selectedSpine C even) J.anchor J.start (parityPad even)).Pairwise (·<·) := by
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
  apply tall_ordered C.head_increases C.third_increases _ _ _ (anchor_above C even J.anchor anchor) J.before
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

def advance {F : Pat} {k : ℕ} (C : HeadSite (k+1)) (h : Ready F C)
    (even : Bool) (J : Frame F) (anchor : AnchorOK C even J.anchor) : Frame F where
  preRows := shiftedPrefix C even J.preRows J.anchor J.start
  anchor := (currentRows C J.preRows J.anchor J.start).length+1
  start := secondAddress C even J.preRows J.anchor J.start
  retained := (J.retained.trans (List.prefix_append ..)).trans (List.prefix_append ..)
  stable := shifted_stable C even J.preRows J.anchor J.start J.start_at
    (selected_ordered C h even J anchor) J.stable
  start_at := rfl
  anchor_large := by
    have := J.anchor_large
    have := J.before
    have := J.start_at
    rw [current_count]
    omega
  before := by
    rw [secondAddress,second_length,even_width]
    omega

theorem advance_later {F : Pat} {k : ℕ} (C : HeadSite (k+1)) (_h : Ready F C)
    (even : Bool) (J : Frame F) (anchor : AnchorOK C even J.anchor) :
    F.length+1<(advance C _h even J anchor).anchor := by
  have p := J.retained.length_le
  change F.length+1<(currentRows C J.preRows J.anchor J.start).length+1
  rw [current_count]
  omega

def entry {F : Pat} {k : ℕ} (C : HeadSite (k+1)) (even : Bool) (J : Frame F) : Pat :=
  current C even J.preRows J.anchor J.start

def exit {F : Pat} {k : ℕ} (C : HeadSite (k+1)) (J : Frame F) : Pat :=
  J.preRows++evens [C.u,C.v,C.q] (C.spine++[C.parent]) J.anchor J.start

theorem advance_replay {F : Pat} {k : ℕ} (C : HeadSite (k+1)) (h : Ready F C)
    (even : Bool) (J : Frame F) (anchor : AnchorOK C even J.anchor) :
    Replay 2 (entry C even J) (exit C (advance C h even J anchor)) :=
  pair_replay C even J.preRows J.anchor J.start J.start_at (anchor_above C even J.anchor anchor) J.before
    anchor.1 (selected_ordered C h even J anchor) (h.even.extend J.retained) J.stable

def lastSelected : (r : ℕ) → HeadSite (2*r+1) → HeadSite 1
  | 0,C => C
  | r+1,C => lastSelected r C.next.next

theorem advance_length {F : Pat} {k : ℕ} (C : HeadSite (k+1)) (h : Ready F C)
    (even : Bool) (J : Frame F) (anchor : AnchorOK C even J.anchor) :
    (exit C (advance C h even J anchor)).length=(entry C even J).length+2*C.spine.length+3*k+7 := by
  have len := second_length C even J.preRows J.anchor J.start
  rw [even_width] at len
  simp only [exit,advance,List.length_append,evens_length,List.length_singleton,
    entry,current]
  omega

theorem sweep_detailed {F : Pat} :
    ∀ (r : ℕ) (C : HeadSite (2*r+1)) (h : Ready F C) (even : Bool) (J : Frame F),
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
        change (current C true K.preRows K.anchor K.start).length+1=
          (K.preRows++evens [C.u,C.v,C.q] (C.next.next.spine++[C.next.next.parent])
            K.anchor K.start).length
        rw [after_pair_rows C]
        simp
      have lenLast := advance_length C h true K good
      rw [HeadSite.next_spine,HeadSite.next_spine] at count
      change (exit C (advance C h true K good)).length+(r+1)=
        (entry (lastSelected r C.next.next) even J).length+((r+1)+1)*(2*C.spine.length+7*(r+1)+7)
      ring_nf at lenLast count ⊢
      omega

theorem sweep_exact {F : Pat} (r : ℕ) (C : HeadSite (2*r+1)) (h : Ready F C)
    (even : Bool) (J : Frame F) (anchor : AnchorOK (lastSelected r C) even J.anchor) :
    ∃ K : Frame F, F.length+1<K.anchor ∧
      Replay (3*r+2) (entry (lastSelected r C) even J) (exit C K) ∧
      (exit C K).length+r=(entry (lastSelected r C) even J).length+
        (r+1)*(2*C.spine.length+7*r+7) := by
  obtain ⟨K,late,run,len,_⟩ := sweep_detailed r C h even J anchor
  exact ⟨K,late,run,len⟩

theorem sweep {F : Pat} (r : ℕ) (C : HeadSite (2*r+1)) (h : Ready F C)
    (even : Bool) (J : Frame F) (anchor : AnchorOK (lastSelected r C) even J.anchor) :
    ∃ K : Frame F, F.length+1<K.anchor ∧
      Replay (3*r+2) (entry (lastSelected r C) even J) (exit C K) := by
  obtain ⟨K,late,run,_⟩ := sweep_exact r C h even J anchor
  exact ⟨K,late,run⟩

theorem lastSelected_next : ∀ (r : ℕ) (C : HeadSite (2*r+1)),
    HeadSite.last (2*r+1) C=(lastSelected r C).next
  | 0,_ => rfl
  | r+1,C => lastSelected_next r C.next.next


def bottomSpine {k : ℕ} (C : HeadSite k) (even : Bool) : List ℕ :=
  C.spine++[C.parent]++(if even then [C.start] else [])

def bottom {k : ℕ} (C : HeadSite k) (even : Bool) (P : Pat) (a c : ℕ) : Pat :=
  (P++evens [C.u,C.v,C.q] (bottomSpine C false) a c)++
    [tallRequest C.u C.v C.q (bottomSpine C even) a c (parityPad even)]

theorem return_to_bottom {k : ℕ} (C : HeadSite (k+1)) (P : Pat) (a c : ℕ)
    (carry : (oddSlice C).Present P)
    (anc : C.middleSeam≤a) (ac : a<c) :
    Replay 1 (P++evens [C.u,C.v,C.q] (C.next.spine++[C.next.parent]) a c)
      (bottom C true P a c) := by
  have eq1 : C.next.spine=bottomSpine C true := by
    simp [HeadSite.next,HeadSite.middleSpine,bottomSpine,List.append_assoc]
  have eq2 : C.next.spine++[C.next.parent]=selectedSpine C false := by
    simp [HeadSite.next,HeadSite.middleSpine,selectedSpine,List.append_assoc]
  rw [evens_extend_public,show C.next.spine.length+1=(C.next.spine++[C.next.parent]).length by simp,
    even_last_request,eq2]
  have E : P++evens [C.u,C.v,C.q] C.next.spine a c=bottom C true P a c := by
    rw [eq1,show bottomSpine C true=bottomSpine C false++[C.start] by
      simp [bottomSpine,List.append_assoc]]
    rw [evens_extend_public,
      show (bottomSpine C false).length+1=(bottomSpine C false++[C.start]).length by simp,
      even_last_request]
    simp [bottom,bottomSpine,parityPad,List.append_assoc]
  rw [←List.append_assoc,E]
  have incl : P<+:bottom C true P a c :=
    (List.prefix_append ..).trans (List.prefix_append ..)
  exact .remove (tall_reads_odd_delete C _ a c anc ac (carry.extend incl))
    (by simpa using Replay.done (bottom C true P a c))

theorem last_cut_ready (S : HeadSite 0) :
    Stable S.cut ∧ S.cut.length+1=S.endY ∧ S.start<S.endY := by
  have st : Stable (S.middleRows++[X_head S.u S.v S.parent S.start (S.start+S.spine.length+2+3*0)]) :=
    stable_even_suffix S.middle_stable (by simp [X_head,suitable])
  refine ⟨by simpa only [HeadSite.cut,WideWarmPortMoves.cutY,HeadSite.middleRows,List.append_assoc] using st,
    WideWarmPortMoves.cut_lengthY _ _ _ _ _ _ _ _ _ S.start_at,?_⟩
  simp [HeadSite.endY,WideHeadEven.endY]
  omega

theorem last_tall (u v q₀ : ℕ) (w : List ℕ) (a c : ℕ) :
    oddHead [u,v,q₀] w a c=tallRequest u v q₀ w a c 0 := by
  simp [oddHead,tallRequest,tall,step,head]

def AnchorBottom {k : ℕ} (C : HeadSite k) (even : Bool) (a : ℕ) : Prop :=
  (even=false → a=C.start) ∧ (even=true → C.start<a)

/-- An even number of moving words ends just above the bottom
return, after removing the last retained odd seam. This stops
before the older native window and does not decide its rank. -/
theorem even_sweep_to_bottom :
    ∀ (r : ℕ) (C : HeadSite (2*r)), C.spine.Pairwise (·<·) →
      (∀ x∈C.spine,C.q<x) →
      ∃ e P a c, AnchorBottom C e a ∧ Stable P ∧ P.length+1=c ∧ a<c ∧
        C.preRows<+:P ∧ Replay (3*r) (C.final (2*r)) (bottom C e P a c)
  | 0,C,_,_ => by
    obtain ⟨st,len,lt⟩ := last_cut_ready C
    have pref : C.preRows<+:C.cut := (List.prefix_append ..).trans (List.prefix_append ..)
    refine ⟨false,C.cut,C.start,C.endY,⟨fun _=>rfl,by simp⟩,st,len,lt,pref,?_⟩
    have eq : C.final 0=bottom C false C.cut C.start C.endY := by
      simp [HeadSite.final,bottom,bottomSpine,ribbonHead,last_tall,parityPad,List.append_assoc]
    exact eq.symm ▸ Replay.done _
  | r+1,C,ordered,above => by
    let D := lastSelected r C.next
    let S := D.next
    let F := S.preRows
    have se : C.last (2*(r+1))=S := lastSelected_next r C.next
    have R : Ready F C := by
      refine ⟨ordered,above,?_⟩
      intro T ht
      change T.Present S.preRows
      rw [←se]
      exact archive_in_final_prefix _ C T ht
    obtain ⟨st,len,lt⟩ := last_cut_ready S
    have prefS : F<+:S.cut := (List.prefix_append ..).trans (List.prefix_append ..)
    let J : Frame F := ⟨S.cut,S.start,S.endY,prefS,st,len,by
      have h := S.parent_large'; have := S.head_increases; have := S.third_increases; omega,lt⟩
    have hA : AnchorOK D false J.anchor := ⟨fun _=>rfl,by simp⟩
    have start : C.final (2*(r+1))=entry D false J := by
      rw [HeadSite.final_eq_last,se]
      have w : S.spine++[S.parent]=selectedSpine D false := by
        simp [S,HeadSite.next,HeadSite.middleSpine,selectedSpine,List.append_assoc]
      rw [w,ribbonHead,last_tall]
      simp [entry,current,currentRows,parityPad,J,S,HeadSite.next,List.append_assoc]
    obtain ⟨K,late,run,_,_⟩ := sweep_detailed r C.next R.next false J hA
    have H := stop_bound R.odd
    rw [odd_stop] at H
    have pop : Replay 1 (exit C.next K) (bottom C true K.preRows K.anchor K.start) :=
      return_to_bottom C K.preRows K.anchor K.start (R.odd.extend K.retained)
        (H.trans late.le) K.before
    have E := stop_bound R.even
    rw [even_stop] at E
    have p : C.preRows<+:F := by
      change C.preRows<+:S.preRows
      rw [←se,final_preRows]
      exact List.prefix_append ..
    refine ⟨true,K.preRows,K.anchor,K.start,⟨by simp,fun _=>?_⟩,
      K.stable,K.start_at,K.before,p.trans K.retained,?_⟩
    · have := C.parent_before'
      have hb := C.next.parent_before.trans C.next.seam_before
      change C.middleSeam<C.next.start at hb
      omega
    · rw [start,show 3*(r+1)=3*r+2+1 by omega]
      exact run.append pop

end LogicUnity.CrossRepo.WideWarmPortSweep

#print axioms LogicUnity.CrossRepo.WideWarmPortSweep.sweep_detailed
#print axioms LogicUnity.CrossRepo.WideWarmPortSweep.even_sweep_to_bottom
