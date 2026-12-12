import LogicUnity.CrossRepo.WideWarmPortPair

/-! The translated reverse-archive deletion keeps precisely
the two earlier boundary columns needed for the next pair. -/
namespace LogicUnity.CrossRepo.WideWarmPortPop

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideAlternatingSeam WideWarmPortRun WideWarmPortArchive
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadCompletion WideWarmPortTall WideWarmPortEven WideWarmPortPair
open LogicUnity.CrossRepo.WideNormalizationTrace WideCleanupLocal

theorem even_last_request (u v q₀ : ℕ) (w : List ℕ) (a c : ℕ) :
    evenHead [u,v,q₀] w a c w.length=tallRequest u v q₀ w a c 1 := by
  simp [evenHead,tallRequest,tall,step,List.take_length,head,List.append_assoc]

private theorem unnamed_odd_seam {k : ℕ} (C : HeadSite (k+1)) (a c : ℕ)
    (anc : C.middleSeam≤a) (ac : a<c) :
    C.seam∉tall C.u C.v C.q (selectedSpine C false) a c 1 := by
  intro mem
  have p := C.parent_before
  have b := C.seam_before
  have e := C.parent_before'
  have vq := C.third_increases
  have large := C.parent_large
  have uv := C.head_increases
  simp only [tall,head,selectedSpine,Bool.false_eq_true,if_false,List.append_nil,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_range',Nat.one_mul] at mem
  rcases mem with ((((h|h|h)|(hh|h|h|h))|h))|⟨j,hj,hj'⟩
  all_goals try omega
  · have := C.older _ hh
    omega

theorem tall_reads_odd_delete {k : ℕ} (C : HeadSite (k+1)) (Q : Pat) (a c : ℕ)
    (anc : C.middleSeam≤a) (ac : a<c)
    (carry : (oddSlice C).Present Q) :
    case (Q++[tallRequest C.u C.v C.q (selectedSpine C false) a c 1])=.del := by
  let w := selectedSpine C false
  let t := tall C.u C.v C.q w a c 1
  have eq : w=(C.spine++[C.parent])++[C.start,C.middleSeam] := by
    simp [w,selectedSpine,List.append_assoc]
  have cuts : fromEnd t (step w+2)=C.start ∧ fromEnd t (step w+1)=C.middleSeam := by
    simpa only [t,eq] using
      even_read_cuts C.u C.v C.q (C.spine++[C.parent]) C.start C.middleSeam a c
  have hl : step w+2≤t.length := by
    change step w+2≤(tall C.u C.v C.q w a c 1).length
    rw [tall_length]
    have : 3≤step w := by simp [step]
    omega
  obtain ⟨H,T,st,rfl⟩ := carry
  have size : H.length+(oddSlice C).rows.length+T.length≠1 := by
    rw [odd_width]
    omega
  exact odd_slice_delete C hl st cuts.1 (cuts.2.trans (odd_stop C).symm)
    (by change C.u≤C.seam; have := C.head_increases; have := C.third_increases; have := C.parent_large; have := C.parent_before; omega) (unnamed_odd_seam C a c anc ac) size

theorem after_spine {k : ℕ} (B : HeadSite (k+3)) :
    B.next.next.spine=selectedSpine B true := by
  simp [HeadSite.next,HeadSite.middleSpine,selectedSpine,List.append_assoc,HeadSite.endZ]

theorem after_parent {k : ℕ} (B : HeadSite (k+3)) :
    B.next.next.parent=B.next.middleSeam := rfl

theorem after_pair_rows {k : ℕ} (B : HeadSite (k+3)) (P : Pat) (a c : ℕ) :
    P++evens [B.u,B.v,B.q] (B.next.next.spine++[B.next.next.parent]) a c =
      current B true P a c++[tallRequest B.u B.v B.q (selectedSpine B.next false) a c 1] := by
  have e₀ : B.next.next.spine=selectedSpine B false++[B.next.start] := by
    rw [after_spine]
    simp [selectedSpine,List.append_assoc]
  have e₁ : B.next.next.spine++[B.next.next.parent]=selectedSpine B.next false := by
    simp [HeadSite.next,HeadSite.middleSpine,selectedSpine,List.append_assoc]
  rw [evens_extend_public]
  have h₁ : B.next.next.spine.length+1=(B.next.next.spine++[B.next.next.parent]).length := by simp
  rw [h₁,even_last_request,e₁]
  have F : P++evens [B.u,B.v,B.q] B.next.next.spine a c=current B true P a c := by
    rw [e₀,evens_extend_public]
    have h₂ : (selectedSpine B false).length+1=(selectedSpine B true).length := by simp [selectedSpine]
    have eq : selectedSpine B false++[B.next.start]=selectedSpine B true := by
      simp [selectedSpine,List.append_assoc]
    rw [h₂,eq,even_last_request]
    simp [current,currentRows,parityPad,List.append_assoc]
  rw [←List.append_assoc,F]

theorem reopen_archived {k : ℕ} (B : HeadSite (k+3)) (P : Pat) (a c : ℕ)
    (carry : (oddSlice B.next).Present P)
    (anc : B.next.middleSeam≤a) (ac : a<c) :
    Replay 1 (P++evens [B.u,B.v,B.q] (B.next.next.spine++[B.next.next.parent]) a c)
      (current B true P a c) := by
  rw [after_pair_rows]
  have incl : P<+:current B true P a c :=
    (List.prefix_append P _).trans (List.prefix_append _ _)
  have h := tall_reads_odd_delete B.next (current B true P a c) a c anc ac (carry.extend incl)
  exact .remove h (by simpa using Replay.done (current B true P a c))

end LogicUnity.CrossRepo.WideWarmPortPop

#print axioms LogicUnity.CrossRepo.WideWarmPortPop.reopen_archived
