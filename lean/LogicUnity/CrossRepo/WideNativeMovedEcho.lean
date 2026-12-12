import LogicUnity.CrossRepo.WideNativeMovedEchoSource

/-! The moved-port echo makes precisely the old high
completion, while leaving its separated third head in place. -/
namespace LogicUnity.CrossRepo.WideNativeMovedEcho

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeThirdTransfer (Frame cut cut_at cut_stable)
open LogicUnity.CrossRepo.WideNativeThirdComplete (out paired pred_root)
open LogicUnity.CrossRepo.WideNativeMovedEchoSource (out_eq tailRoot start start_at src src_len img out_shape echo_copy)
open LogicUnity.CrossRepo.WideNativeEchoSource (echoLo echoHi echoRequest bumped bumped_len bumped_last)
open LogicUnity.CrossRepo.WideNativeEchoCopy (echoRename)
open LogicUnity.CrossRepo.WideNativeEchoComplete (echoed)
open LogicUnity.CrossRepo.WideNativeEchoReplay (echoed_even)
open LogicUnity.CrossRepo.WideCompletionWord WideWarmExit WideNormalizationTrace
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)
open LogicUnity.CrossRepo.WideNativeRequest (one_pred)
open LogicUnity.CrossRepo.WideArchive (Slice)

def front (F : Frame) (n : ℕ) : Pat :=
  [([F.u,F.v,F.w,echoLo F.owner n,echoHi F.owner n,echoHi F.owner n+1],3),
   ([F.u,F.v,F.w,echoLo F.owner n,echoHi F.owner n+1,echoHi F.owner n+2],3)]

def oddRow (F : Frame) (n : ℕ) : Row×ℕ :=
  ([F.u,F.v,F.w,echoLo F.owner n,echoHi F.owner n+1,echoHi F.owner n+2,echoHi F.owner n+3],3)

def promoted (F : Frame) (n : ℕ) : Pat :=
  [([F.u,F.v,F.w,F.owner+1,echoLo F.owner n,echoHi F.owner n+1,echoHi F.owner n+2,echoHi F.owner n+3],4),
   ([F.u,F.v,F.w,F.owner+1,echoLo F.owner n,echoHi F.owner n+1,echoHi F.owner n+2,echoHi F.owner n+3,echoHi F.owner n+4],4)]

def next (F : Frame) (n : ℕ) : Pat :=
  ((out F n).dropLast++front F n++promoted F n)++
    (echoed F.u F.v F.owner n).map (mapRow (bump (echoHi F.owner n+2)))

theorem image_eq (F : Frame) (n : ℕ) :
    img F n=(front F n++[oddRow F n])++echoed F.u F.v F.owner n := by
  let a := F.owner
  have uv := F.uv
  have vw := F.vw
  have wa := F.wa
  have low (x : ℕ) (hx : x<a+1) : echoRename a n x=x := if_pos hx
  have atA : echoRename a n (a+1)=echoLo a n := by simp [echoRename]
  have high (i : ℕ) : echoRename a n (echoLo a n+i)=echoHi a n+i := by
    unfold echoRename
    rw [if_neg (by unfold echoLo; omega),if_neg (by unfold echoLo; omega)]
    omega
  have e0 : a+3+3*n=echoLo a n+1 := by unfold echoLo; omega
  have e1 : a+4+3*n=echoLo a n+2 := by unfold echoLo; omega
  have e2 : a+5+3*n=echoLo a n+3 := by unfold echoLo; omega
  change (src F n).map (mapRow (echoRename a n))=_
  dsimp only [a] at low atA high e0 e1 e2 ⊢
  simp only [src,List.map_append,List.map_singleton,WideNativeThirdComplete.paired,tailRoot,
    List.map_cons,List.map_nil,mapRow,e0,e1,e2,atA,low F.u (by omega),low F.v (by omega),
    low F.w (by omega),high 1,high 2,high 3,
    show echoRename F.owner n (echoLo F.owner n)=echoHi F.owner n by simpa using high 0]
  simp only [front,oddRow,echoed,List.append_assoc,List.cons_append,List.nil_append,a]

theorem cut_shape (F : Frame) {n : ℕ} (pos : 0<n) :
    (out F n).dropLast=cut F n++WideNativeThirdComplete.paired F n++(bumped F.u F.v F.owner n).dropLast := by
  rw [out_eq]
  conv_lhs => rw [bumped_last _ _ _ _ F.uv (by have := F.vw; have := F.wa; omega) pos]
  rw [←List.append_assoc,List.dropLast_concat]

theorem cut_ready (F : Frame) {n : ℕ} (pos : 0<n) : Stable (out F n).dropLast := by
  rw [cut_shape F pos,List.append_assoc]
  apply stable_append_local (cut_stable F n)
  intro r hr fit
  rcases List.mem_append.mp hr with p|b
  · simp only [WideNativeThirdComplete.paired,List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl
    · simp [suitable] at fit
    · change F.owner+1≤F.w ∨ (F.owner+1-1<(cut F n++_).length ∧
        completionPredecessor (cut F n++_) (F.owner+1)≤F.w)
      have atA := cut_at F n
      exact Or.inr ⟨by simp only [List.length_append]; omega,(pred_root F n _).le⟩
  · have b' := (bumped F.u F.v F.owner n).dropLast_prefix.mem b
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp b'
    have e := WideNativeTransferComplete.rest_even F.u F.v F.owner n s hs
    rw [show suitable (mapRow (bump (F.owner+3+3*n)) s).1=suitable s.1 by
      simp only [mapRow,suitable,List.length_map],e] at fit
    cases fit

theorem out_length (F : Frame) (n : ℕ) : (out F n).length=echoHi F.owner n := by
  have q := cut_at F n
  simp only [out_eq,List.length_append,WideNativeThirdComplete.paired,List.length_cons,List.length_nil,
    bumped_len,echoHi]
  omega

theorem lo_pred (F : Frame) {n : ℕ} (pos : 0<n) (D : Pat) :
    completionPredecessor ((out F n).dropLast++D) (echoLo F.owner n)=F.owner+1 := by
  have slot : (⟨echoLo F.owner n,[tailRoot F n]⟩ : Slice).Present ((out F n).dropLast++D) := by
    refine ⟨start F n,WideNativeThirdComplete.paired F n++(bumped F.u F.v F.owner n).dropLast++D,start_at F n,?_⟩
    rw [out_shape F pos,List.dropLast_concat]
    simp only [src,List.append_assoc]
  exact (one_pred slot).trans rfl

theorem chain (F : Frame) {n : ℕ} (pos : 0<n) (D : Pat) :
    chainXs ((out F n).dropLast++D) F.w (echoLo F.owner n) (echoLo F.owner n)=
      [echoLo F.owner n,F.owner+1,F.w] := by
  let Q := (out F n).dropLast++D
  have a : completionPredecessor Q (echoLo F.owner n)=F.owner+1 := lo_pred F pos D
  have b : completionPredecessor Q (F.owner+1)=F.w := by
    unfold Q
    rw [cut_shape F pos,List.append_assoc,List.append_assoc]
    exact pred_root F n _
  have wa := F.wa
  have less : F.w<echoLo F.owner n := by unfold echoLo; omega
  have H : echoLo F.owner n-1+1=echoLo F.owner n := by unfold echoLo; omega
  have K : (echoLo F.owner n-2)+1=echoLo F.owner n-1 := by unfold echoLo; omega
  have nxt := chainXs_follow_gap Q (fuel:=echoLo F.owner n-2) (show F.w<F.owner+1 by omega) b
  rw [K,chainXs_stop Q (lo:=F.w) (x:=F.w) (Nat.lt_irrefl _)] at nxt
  have fst := chainXs_follow_gap Q (fuel:=echoLo F.owner n-1) less a
  rw [H,nxt] at fst
  exact fst

theorem positions (F : Frame) (n : ℕ) :
    newPositions (img F n)=[2] := by
  let B := front F n++[oddRow F n]
  let D := echoed F.u F.v F.owner n
  rw [image_eq]
  change newPositions (B++D)=[2]
  unfold newPositions
  rw [List.length_append,List.range_add,List.reverse_append,List.filter_append,
    ←List.map_reverse,List.filter_map]
  have no : ((List.range D.length).reverse.filter
      ((fun k => suitable ((B++D).getD k ([],0)).1) ∘ (fun x => B.length+x))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    have lt : k<D.length := List.mem_range.mp (List.mem_reverse.mp hk)
    simp only [Function.comp_apply,List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ lt]
    rw [echoed_even _ _ _ _ _ (List.getElem_mem lt)]
    simp
  rw [no]
  simp [B,front,oddRow,suitable,List.range_succ]

theorem echo_comp (F : Frame) {n : ℕ} (pos : 0<n) :
    fullcomp ((out F n).dropLast++img F n) (echoHi F.owner n+2)=next F n := by
  let Q := (out F n).dropLast++front F n
  let R := oddRow F n
  let D := echoed F.u F.v F.owner n
  let A := (Q++[R])++D
  let i := echoHi F.owner n+2
  have shape : (out F n).dropLast++img F n=A := by
    rw [image_eq]
    simp only [A,Q,R,D,List.append_assoc]
  have place : Q.length+1=i := by
    have len := out_length F n
    have high : 0<echoHi F.owner n := by unfold echoHi; omega
    change ((out F n).dropLast++front F n).length+1=_
    simp only [List.length_append,List.length_dropLast,len,front,List.length_cons,List.length_nil]
    dsimp [i]
    omega
  have get : A[i-1]?=some R := by
    rw [show i-1=Q.length by omega]
    simp [A,List.append_assoc]
  have ch : chainXs A F.w (echoLo F.owner n) (echoLo F.owner n)=
      [echoLo F.owner n,F.owner+1,F.w] := by
    simpa [A,Q,List.append_assoc] using chain F pos (front F n++[R]++D)
  rw [shape,fullcomp,get]
  change comp A i ((chainXs A F.w (echoLo F.owner n) (echoLo F.owner n)).drop 1).dropLast=_
  rw [ch]
  change comp A i [F.owner+1]=_
  simp only [comp,get,List.insertionSort]
  have take : A.take (i-1)=Q := by
    rw [←place,Nat.add_sub_cancel]
    simp [A,List.append_assoc]
  have drop : A.drop i=D := by
    rw [←place]
    simpa only [A,List.length_append,List.length_singleton] using
      (List.drop_left : ((Q++[R])++D).drop (Q++[R]).length=D)
  rw [take,drop]
  simp [next,promoted,oddRow,Q,R,D,i,List.range',mapRow,bump,List.append_assoc,Nat.add_assoc]

theorem echo_M (F : Frame) {n : ℕ} (pos : 0<n) : M (out F n)=some (next F n) := by
  have slot : (out F n).dropLast.length+2+1=echoHi F.owner n+2 := by
    rw [List.length_dropLast,out_length]
    have h : 0<echoHi F.owner n := by unfold echoHi; omega
    omega
  unfold M
  rw [echo_copy F pos,Option.map_some,replay_complete_suffix_agrees _ _ (cut_ready F pos),
    replayCompleteSuffix,positions,List.foldl_cons,List.foldl_nil,slot,echo_comp F pos]

theorem echo_step (F : Frame) {n : ℕ} (pos : 0<n) : Replay 1 (out F n) (next F n) := by
  have sz : (start F n++src F n).length≠1 := by
    have e := start_at F n
    unfold echoLo at e
    simp only [List.length_append]
    omega
  have co := echo_copy F pos
  rw [out_shape F pos,List.dropLast_concat] at co
  have h := case_of_copy sz co (by simp [echoRequest]) (by simp [echoRequest])
  rw [←out_shape F pos] at h
  exact .transient h (echo_M F pos) (.done _)

end LogicUnity.CrossRepo.WideNativeMovedEcho

#print axioms LogicUnity.CrossRepo.WideNativeMovedEcho.echo_step
