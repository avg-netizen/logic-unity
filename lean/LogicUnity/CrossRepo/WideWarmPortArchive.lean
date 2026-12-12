import LogicUnity.CrossRepo.WideWarmPortRun

/-! Literal archive, rather than a list of guessed boundary addresses.
Each retained warm slice is still present in the final pattern. -/
namespace LogicUnity.CrossRepo.WideWarmPortArchive

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionRibbon
open LogicUnity.CrossRepo.WideAlternatingSeam (Y predecessor_append)
open LogicUnity.CrossRepo.WideArchive (Slice Aligned)
open LogicUnity.CrossRepo.WideHeadCompletion WideWarmPortMoves WideWarmPortRun
open LogicUnity.CrossRepo.WideHeadEven (tape_head_length)
open LogicUnity.CrossRepo.WideHeadOdd (pair_length)
open LogicUnity.CrossRepo.WideWarmRibbon WideNormalizationTrace

def oddSlice {k : ℕ} (C : HeadSite (k+1)) : Slice :=
  ⟨C.start,readY C.u C.v C.q C.spine C.parent C.seam C.start (k+1)⟩

def evenSlice {k : ℕ} (C : HeadSite (k+1)) : Slice :=
  ⟨C.middleSeam,readZ C.u C.v C.q C.middleSpine C.start C.middleSeam k++
    [X_head C.u C.v (C.middleSpine.getLastD 0) C.middleSeam C.endZ]⟩

theorem odd_width {k : ℕ} (C : HeadSite (k+1)) :
    (oddSlice C).rows.length=C.spine.length+3*k+5 := by
  simp [oddSlice,readY,ribbonHead_length,tape_head_length]
  omega

theorem even_width {k : ℕ} (C : HeadSite (k+1)) :
    (evenSlice C).rows.length=C.spine.length+3*k+7 := by
  simp [evenSlice,readZ,ribbonHead_length,tape_head_length,pair_length,HeadSite.middleSpine]
  omega

theorem archive_append {k : ℕ} (C : HeadSite (k+1)) :
    C.next.preRows=C.preRows++(oddSlice C).rows++(evenSlice C).rows := by
  simp [HeadSite.next,HeadSite.middleCut,cutZ,HeadSite.middleRows,oddSlice,evenSlice,List.append_assoc]

theorem odd_stop {k : ℕ} (C : HeadSite (k+1)) :
    (oddSlice C).stop=(evenSlice C).start := by
  have h := C.middle_length
  simp only [HeadSite.middleRows,List.length_append] at h
  have p := C.start_at
  change C.start+(readY C.u C.v C.q C.spine C.parent C.seam C.start (k+1)).length=C.middleSeam
  omega

theorem even_stop {k : ℕ} (C : HeadSite (k+1)) :
    (evenSlice C).stop=C.next.start := by
  have h := C.next.start_at
  rw [archive_append] at h
  simp only [List.length_append] at h
  unfold Slice.stop
  rw [←odd_stop C]
  change C.start+(oddSlice C).rows.length+(evenSlice C).rows.length=C.next.start
  have p := C.start_at
  omega

def archive : (k : ℕ) → HeadSite k → List Slice
  | 0,_ => []
  | k+1,C => oddSlice C::evenSlice C::archive k C.next

theorem archive_aligned :
    ∀ (k : ℕ) (C : HeadSite k), Aligned C.start (archive k C) (HeadSite.last k C).start
  | 0,C => .done C.start
  | k+1,C => by
    change Aligned (oddSlice C).start (oddSlice C::evenSlice C::archive k C.next) _
    apply Aligned.step (oddSlice C)
    rw [odd_stop C]
    apply Aligned.step (evenSlice C)
    rw [even_stop C]
    exact archive_aligned k C.next

theorem archive_count : ∀ (k : ℕ) (C : HeadSite k), (archive k C).length=2*k
  | 0,_ => rfl
  | k+1,C => by simp [archive,archive_count k C.next]; omega

theorem final_preRows :
    ∀ (k : ℕ) (C : HeadSite k), (HeadSite.last k C).preRows=C.preRows++(archive k C).flatMap Slice.rows
  | 0,C => by simp [HeadSite.last,archive]
  | k+1,C => by
    rw [HeadSite.last,final_preRows k C.next,archive_append,archive]
    simp [List.flatMap_cons,List.append_assoc]

theorem final_spine :
    ∀ (k : ℕ) (C : HeadSite k),
      (HeadSite.last k C).spine++[(HeadSite.last k C).parent] =
        C.spine++[C.parent]++(archive k C).map Slice.start
  | 0,C => by simp [HeadSite.last,archive]
  | k+1,C => by
    rw [HeadSite.last,final_spine k C.next,archive]
    simp [HeadSite.next,HeadSite.middleSpine,oddSlice,evenSlice,List.append_assoc]

theorem preRows_prefix_final (k : ℕ) (C : HeadSite k) : C.preRows<+:C.final k := by
  rw [HeadSite.final_eq_last]
  have P : C.preRows<+:(HeadSite.last k C).preRows := by rw [final_preRows]; exact List.prefix_append .. 
  exact ((P.trans (List.prefix_append ..)).trans (List.prefix_append ..)).trans (List.prefix_append ..)

theorem archive_present : ∀ (k : ℕ) (C : HeadSite k) (S : Slice),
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
          rw [archive_append]; simp [HeadSite.middleRows,oddSlice]⟩
      exact e.extend (preRows_prefix_final k C.next)
    · exact archive_present k C.next _ later

theorem final_stable (k : ℕ) (C : HeadSite k) : Stable (C.final k) := by
  let S := HeadSite.last k C
  have st := S.middle_stable
  have hcut : Stable S.cut := stable_even_suffix st (by simp [X_head,suitable])
  have pred : completionPredecessor S.cut S.start=S.middleSpine.getLastD 0 := by
    change completionPredecessor
      (S.middleRows++[X_head S.u S.v S.parent S.start (S.start+S.spine.length+2+3*0)]) S.start=_
    rw [predecessor_append _ _ (by have := S.middle_length; have := S.parent_before'; have := S.parent_large'; omega)]
    exact S.middle_pred
  rw [HeadSite.final_eq_last]
  change Stable (S.cut++ribbonHead [S.u,S.v,S.q] S.middleSpine S.start S.endY)
  have hs : S.start<S.endY := by
    have := S.parent_before'
    dsimp only [HeadSite.middleSeam] at this
    omega
  exact stable_head_ribbon _ _ _ _ _ rfl (by simp [HeadSite.middleSpine]) hcut
    (cut_lengthY _ _ _ _ _ _ _ _ _ S.start_at) hs pred

/-- This reference witnesses why the archived odd window fails
when its older seam is not among the new request's names. -/
theorem odd_seam_reference {k : ℕ} (C : HeadSite (k+1)) :
    ∃ r∈(oddSlice C).rows, C.seam∈r.1 := by
  let j := C.start+C.spine.length+2+3*k+1
  refine ⟨Y C.parent C.seam C.start j,?_,by simp [Y]⟩
  unfold oddSlice readY
  rw [tape_head]
  simp [word_head,j]

theorem odd_slice_delete {k : ℕ} (C : HeadSite (k+1)) {P D : Pat} {t : Row} {l : ℕ}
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


theorem next_ordered {k : ℕ} (C : HeadSite (k+1))
    (ordered : C.spine.Pairwise (·<·)) :
    C.next.spine.Pairwise (·<·) := by
  change ((C.spine++[C.parent])++[C.start]).Pairwise (·<·)
  rw [List.pairwise_append,List.pairwise_append]
  refine ⟨⟨ordered,by simp,?_⟩,by simp,?_⟩
  · intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact C.older _ hx
  · intro x hx y hy
    rw [List.mem_singleton.mp hy]
    have h : C.parent<C.start := C.parent_before.trans C.seam_before
    rcases List.mem_append.mp hx with old|now
    · exact (C.older _ old).trans h
    · rwa [List.mem_singleton.mp now]

theorem next_above {k : ℕ} (C : HeadSite (k+1))
    (above : ∀ x∈C.spine,C.q<x) :
    ∀ x∈C.next.spine,C.next.q<x := by
  intro x hx
  change x∈(C.spine++[C.parent])++[C.start] at hx
  simp only [List.mem_append,List.mem_singleton] at hx
  rcases hx with (old|rfl)|rfl
  · exact above _ old
  · exact C.parent_large
  · exact C.parent_large'

end LogicUnity.CrossRepo.WideWarmPortArchive

#print axioms LogicUnity.CrossRepo.WideWarmPortArchive.archive_present
#print axioms LogicUnity.CrossRepo.WideWarmPortArchive.final_spine
#print axioms LogicUnity.CrossRepo.WideWarmPortArchive.odd_slice_delete
