import LogicUnity.CrossRepo.WideRetainedCaller

/-! Exact retained archive for all early alternating steps.
Every stored window is backed by an actual persistent array slice,
and the final ribbon spells the boundary addresses in order. -/
namespace LogicUnity.CrossRepo.WideArchive

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionRibbon WideAlternatingSeam
open LogicUnity.CrossRepo.WideAlternatingRun

structure Slice where
  start : ℕ
  rows : Pat

def Slice.stop (S : Slice) : ℕ := S.start+S.rows.length

def Slice.Present (S : Slice) (P : Pat) : Prop :=
  ∃ H T : Pat, H.length+1=S.start ∧ P=H++S.rows++T

theorem Slice.Present.extend {S : Slice} {P Q : Pat} (h : S.Present P) (pq : P<+:Q) :
    S.Present Q := by
  obtain ⟨H,T,hH,rfl⟩ := h
  obtain ⟨R,eq⟩ := pq
  exact ⟨H,T++R,hH,by simp [←eq,List.append_assoc]⟩

theorem Slice.Present.read {S : Slice} {P : Pat} (h : S.Present P) :
    (P.drop (S.start-1)).take S.rows.length=S.rows := by
  obtain ⟨H,T,hH,rfl⟩ := h
  rw [show S.start-1=H.length by omega]
  simp [List.append_assoc]

def oddSlice {k : ℕ} (C : Site (k+1)) : Slice :=
  ⟨C.start,readY C.spine C.parent C.seam C.start (k+1)⟩

def evenSlice {k : ℕ} (C : Site (k+1)) : Slice :=
  ⟨C.middleSeam,readZ C.middleSpine C.start C.middleSeam k++
    [X (low C.middleSpine) C.middleSeam C.endZ]⟩

theorem odd_width {k : ℕ} (C : Site (k+1)) :
    (oddSlice C).rows.length=C.spine.length+3*k+5 := by
  simp [oddSlice,readY,ribbon_length,tape_length]
  omega

theorem even_width {k : ℕ} (C : Site (k+1)) :
    (evenSlice C).rows.length=C.spine.length+3*k+7 := by
  simp [evenSlice,readZ,ribbon_length,tape_length,lastPair,Site.middleSpine]
  omega

theorem archive_append {k : ℕ} (C : Site (k+1)) :
    C.next.preRows=C.preRows++(oddSlice C).rows++(evenSlice C).rows := by
  simp [Site.next,Site.middleCut,cutZ,Site.middleRows,oddSlice,evenSlice,List.append_assoc]

theorem odd_stop {k : ℕ} (C : Site (k+1)) :
    (oddSlice C).stop=(evenSlice C).start := by
  have h := C.middle_length
  simp only [Site.middleRows,List.length_append] at h
  have p := C.start_at
  change C.start+(readY C.spine C.parent C.seam C.start (k+1)).length=C.middleSeam
  omega

theorem even_stop {k : ℕ} (C : Site (k+1)) :
    (evenSlice C).stop=C.next.start := by
  have h := C.next.start_at
  rw [archive_append] at h
  simp only [List.length_append] at h
  unfold Slice.stop
  rw [←odd_stop C]
  change C.start+(oddSlice C).rows.length+(evenSlice C).rows.length=C.next.start
  have p := C.start_at
  omega

def archive : (k : ℕ) → Site k → List Slice
  | 0,_ => []
  | k+1,C => oddSlice C::evenSlice C::archive k C.next

def finalSite : (k : ℕ) → Site k → Site 0
  | 0,C => C
  | k+1,C => finalSite k C.next

inductive Aligned : ℕ → List Slice → ℕ → Prop
  | done (a : ℕ) : Aligned a [] a
  | step (S : Slice) {Ss : List Slice} {e : ℕ} :
      Aligned S.stop Ss e → Aligned S.start (S::Ss) e

theorem archive_aligned :
    ∀ (k : ℕ) (C : Site k), Aligned C.start (archive k C) (finalSite k C).start
  | 0,C => .done C.start
  | k+1,C => by
    change Aligned (oddSlice C).start (oddSlice C::evenSlice C::archive k C.next) _
    apply Aligned.step (oddSlice C)
    rw [odd_stop C]
    apply Aligned.step (evenSlice C)
    rw [even_stop C]
    exact archive_aligned k C.next

theorem archive_count : ∀ (k : ℕ) (C : Site k), (archive k C).length=2*k
  | 0,_ => rfl
  | k+1,C => by simp [archive,archive_count k C.next]; omega

theorem final_preRows :
    ∀ (k : ℕ) (C : Site k), (finalSite k C).preRows=C.preRows++(archive k C).flatMap Slice.rows
  | 0,C => by simp [finalSite,archive]
  | k+1,C => by
    rw [finalSite,final_preRows k C.next,archive_append,archive]
    simp [List.flatMap_cons,List.append_assoc]

theorem final_spine :
    ∀ (k : ℕ) (C : Site k),
      (finalSite k C).spine++[(finalSite k C).parent] =
        C.spine++[C.parent]++(archive k C).map Slice.start
  | 0,C => by simp [finalSite,archive]
  | k+1,C => by
    rw [finalSite,final_spine k C.next,archive]
    simp [Site.next,Site.middleSpine,oddSlice,evenSlice,List.append_assoc]

theorem final_exact (k : ℕ) (C : Site k) :
    C.final k=(finalSite k C).cut++ribbon
      ((finalSite k C).spine++[(finalSite k C).parent])
      (finalSite k C).start (finalSite k C).endY := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih C.next

theorem preRows_prefix_final (k : ℕ) (C : Site k) : C.preRows<+:C.final k := by
  rw [final_exact]
  have P : C.preRows<+:(finalSite k C).preRows := by rw [final_preRows]; exact List.prefix_append .. 
  exact ((P.trans (List.prefix_append ..)).trans (List.prefix_append ..)).trans (List.prefix_append ..)

theorem archive_present : ∀ (k : ℕ) (C : Site k) (S : Slice),
    S∈archive k C → S.Present (C.final k)
  | 0,C,S,h => by simp [archive] at h
  | k+1,C,S,h => by
    simp only [archive,List.mem_cons] at h
    rcases h with rfl|rfl|later
    · have e : (oddSlice C).Present C.next.preRows :=
        ⟨C.preRows,(evenSlice C).rows,C.start_at,archive_append C⟩
      exact e.extend (preRows_prefix_final k C.next)
    · have e : (evenSlice C).Present C.next.preRows :=
        ⟨C.middleRows,[],C.middle_length,by
          rw [archive_append]; simp [Site.middleRows,oddSlice]⟩
      exact e.extend (preRows_prefix_final k C.next)
    · exact archive_present k C.next _ later

theorem final_stable (k : ℕ) (C : Site k) : Stable (C.final k) := by
  let S := finalSite k C
  have st := S.middle_stable
  have hcut : Stable S.cut := stable_even_suffix st (by simp [X,suitable])
  have pred : completionPredecessor S.cut S.start=low S.middleSpine := by
    change completionPredecessor
      (S.middleRows++[X S.parent S.start (S.start+S.spine.length+2+3*0)]) S.start=_
    rw [predecessor_append _ _ (by have := S.middle_length; have := S.parent_before'; have := S.parent_large'; omega)]
    exact S.middle_pred
  rw [final_exact]
  change Stable (S.cut++ribbon S.middleSpine S.start S.endY)
  have hs : S.start<S.endY := by
    have := S.parent_before'
    dsimp only [Site.middleSeam] at this
    omega
  exact stable_ribbon _ _ _ _ hcut (cutY_length _ _ _ _ _ _ S.start_at) hs pred

/-- This reference witnesses why the archived odd window fails
when its older seam is not among the new request's names. -/
theorem odd_seam_reference {k : ℕ} (C : Site (k+1)) :
    ∃ r∈(oddSlice C).rows, C.seam∈r.1 := by
  let j := C.start+C.spine.length+2+3*k+1
  refine ⟨Y C.parent C.seam C.start j,?_,by simp [Y]⟩
  unfold oddSlice readY
  rw [tape]
  simp [WideAlternatingSeam.word,j]

theorem odd_slice_delete {k : ℕ} (C : Site (k+1)) {P D : Pat} {t : Row} {l : ℕ}
    (hl : l+2≤t.length)
    (start : P.length+1=C.start) (point : fromEnd t (l+2)=C.start)
    (endpt : fromEnd t (l+1)=(oddSlice C).stop)
    (ge : t.headD 0≤C.seam) (absent : C.seam∉t)
    (size : P.length+(oddSlice C).rows.length+D.length≠1) :
    case (P++(oddSlice C).rows++D++[(t,l)])=.del := by
  have len : (oddSlice C).rows.length=fromEnd t (l+1)-fromEnd t (l+2) := by
    rw [endpt,point,Slice.stop]
    change (oddSlice C).rows.length=C.start+(oddSlice C).rows.length-C.start
    omega
  obtain ⟨r,hr,mem⟩ := odd_seam_reference C
  have lt : C.seam<fromEnd t (l+2) := by rw [point]; exact C.seam_before
  exact LogicUnity.CrossRepo.WideCleanupLocal.case_block_missing hl (start.trans point.symm)
    len size ⟨r,hr,C.seam,mem,ge,lt,absent⟩

theorem next_spine_ordered {k : ℕ} (C : Site (k+1))
    (ordered : C.spine.Pairwise (·<·)) :
    C.next.spine.Pairwise (·<·) := by
  change ((C.spine++[C.parent])++[C.start]).Pairwise (·<·)
  rw [List.pairwise_append,List.pairwise_append]
  refine ⟨⟨ordered,by simp,?_⟩,by simp,?_⟩
  · intro a ha b hb
    rw [List.mem_singleton.mp hb]
    exact C.older _ ha
  · intro a ha b hb
    rw [List.mem_singleton.mp hb]
    rcases List.mem_append.mp ha with mem|mem
    · have := C.older _ mem
      have := C.parent_before
      have := C.seam_before
      omega
    · rw [List.mem_singleton.mp mem]
      have := C.parent_before
      have := C.seam_before
      omega

theorem final_site_ordered : ∀ (k : ℕ) (C : Site k),
    C.spine.Pairwise (·<·) → (finalSite k C).spine.Pairwise (·<·)
  | 0,_,h => h
  | k+1,C,h => final_site_ordered k C.next (next_spine_ordered C h)

theorem final_spine_ordered (k : ℕ) (C : Site k) (ordered : C.spine.Pairwise (·<·)) :
    ((finalSite k C).spine++[(finalSite k C).parent]).Pairwise (·<·) := by
  rw [List.pairwise_append]
  refine ⟨final_site_ordered k C ordered,by simp,?_⟩
  intro a ha b hb
  rw [List.mem_singleton.mp hb]
  exact (finalSite k C).older _ ha

end LogicUnity.CrossRepo.WideArchive

#print axioms LogicUnity.CrossRepo.WideArchive.archive_present
#print axioms LogicUnity.CrossRepo.WideArchive.final_spine
#print axioms LogicUnity.CrossRepo.WideArchive.final_stable
