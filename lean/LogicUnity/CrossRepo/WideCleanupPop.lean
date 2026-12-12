import LogicUnity.CrossRepo.WideCleanupPair

/-! The reverse archive step: after two long moves, the
intervening odd slice fails at its unnamed seam. Removing
the terminal row reopens the even caller two historical
sites earlier. -/
namespace LogicUnity.CrossRepo.WideCleanupPop

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionRibbon WideAlternatingSeam WideAlternatingRun
open LogicUnity.CrossRepo.WideArchive WideCleanupLong WideArchiveEven
open LogicUnity.CrossRepo.WideCleanupPair WideNormalizationTrace WideCleanupLocal

theorem even_last_request (w : List ℕ) (a c : ℕ) :
    evenRow w a c w.length=tallRequest w a c 1 := by
  simp [evenRow,tallRequest,tall,step,List.take_length]

private theorem unnamed_odd_seam {k : ℕ} (C : Site (k+1)) (a c : ℕ)
    (anc : C.middleSeam≤a) (ac : a<c) :
    C.seam∉tall (selectedSpine C false) a c 1 := by
  intro mem
  have p := C.parent_before
  have b := C.seam_before
  have e := C.parent_before'
  have large := C.parent_large
  simp only [tall,head,selectedSpine,Bool.false_eq_true,if_false,List.append_nil,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_range',Nat.one_mul] at mem
  rcases mem with ((((h|h|h)|(hh|h|h|h))|h))|⟨j,hj,hj'⟩
  all_goals try omega
  · have := C.older _ hh
    omega

theorem tall_reads_odd_delete {k : ℕ} (C : Site (k+1)) (Q : Pat) (a c : ℕ)
    (anc : C.middleSeam≤a) (ac : a<c)
    (carry : (oddSlice C).Present Q) :
    case (Q++[tallRequest (selectedSpine C false) a c 1])=.del := by
  let w := selectedSpine C false
  let t := tall w a c 1
  have eq : w=(C.spine++[C.parent])++[C.start,C.middleSeam] := by
    simp [w,selectedSpine,List.append_assoc]
  have cuts : fromEnd t (step w+2)=C.start ∧ fromEnd t (step w+1)=C.middleSeam := by
    simpa only [t,eq] using
      even_read_cuts (C.spine++[C.parent]) C.start C.middleSeam a c
  have hl : step w+2≤t.length := by
    change step w+2≤(tall w a c 1).length
    rw [tall_length]
    have : 3≤step w := by simp [step]
    omega
  obtain ⟨H,T,st,rfl⟩ := carry
  have size : H.length+(oddSlice C).rows.length+T.length≠1 := by
    rw [odd_width]
    omega
  exact odd_slice_delete C hl st cuts.1 (cuts.2.trans (odd_stop C).symm)
    (by change 0≤C.seam; omega) (unnamed_odd_seam C a c anc ac) size

theorem after_spine {k : ℕ} (B : Site (k+3)) :
    B.next.next.spine=selectedSpine B true := by
  simp [Site.next,Site.middleSpine,selectedSpine,List.append_assoc,Site.endZ]

theorem after_parent {k : ℕ} (B : Site (k+3)) :
    B.next.next.parent=B.next.middleSeam := rfl

theorem after_pair_rows {k : ℕ} (B : Site (k+3)) (P : Pat) (a c : ℕ) :
    P++evenRows (B.next.next.spine++[B.next.next.parent]) a c =
      current B true P a c++[tallRequest (selectedSpine B.next false) a c 1] := by
  have e₀ : B.next.next.spine=selectedSpine B false++[B.next.start] := by
    rw [after_spine]
    simp [selectedSpine,List.append_assoc]
  have e₁ : B.next.next.spine++[B.next.next.parent]=selectedSpine B.next false := by
    simp [Site.next,Site.middleSpine,selectedSpine,List.append_assoc]
  rw [evenRows_extend]
  have h₁ : B.next.next.spine.length+1=(B.next.next.spine++[B.next.next.parent]).length := by simp
  rw [h₁,even_last_request,e₁]
  have F : P++evenRows B.next.next.spine a c=current B true P a c := by
    rw [e₀,evenRows_extend]
    have h₂ : (selectedSpine B false).length+1=(selectedSpine B true).length := by simp [selectedSpine]
    have eq : selectedSpine B false++[B.next.start]=selectedSpine B true := by
      simp [selectedSpine,List.append_assoc]
    rw [h₂,eq,even_last_request]
    simp [current,currentRows,parityPad,List.append_assoc]
  rw [←List.append_assoc,F]

theorem reopen_archived {k : ℕ} (B : Site (k+3)) (P : Pat) (a c : ℕ)
    (carry : (oddSlice B.next).Present P)
    (anc : B.next.middleSeam≤a) (ac : a<c) :
    Replay 1 (P++evenRows (B.next.next.spine++[B.next.next.parent]) a c)
      (current B true P a c) := by
  rw [after_pair_rows]
  have incl : P<+:current B true P a c :=
    (List.prefix_append P _).trans (List.prefix_append _ _)
  have h := tall_reads_odd_delete B.next (current B true P a c) a c anc ac (carry.extend incl)
  exact .remove h (by simpa using Replay.done (current B true P a c))

theorem short_end {k : ℕ} (C : Site (k+1)) (P : Pat) (a c : ℕ)
    (empty : C.spine=[]) (parent : C.parent=3) (pre : P.length+1=c)
    (lo : 2<a) (hi : a<c) (basePre : base<+:P) (stable : Stable P) :
    Replay 2 (P++evenRows (C.spine++[C.parent]) a c) (WideLimitPair.paired P a c) ∧
      case (WideLimitPair.paired P a c)=.limit := by
  rw [empty,List.nil_append,parent]
  have eq : P++evenRows [3] a c=shortInput P a c := by
    simp [evenRows,List.range_succ,evenRow,head,shortInput,short,nodeRow,show a≠0 by omega,List.append_assoc,List.range']
  rw [eq]
  exact short_cleanup pre lo hi basePre stable

end LogicUnity.CrossRepo.WideCleanupPop

#print axioms LogicUnity.CrossRepo.WideCleanupPop.reopen_archived
#print axioms LogicUnity.CrossRepo.WideCleanupPop.short_end
