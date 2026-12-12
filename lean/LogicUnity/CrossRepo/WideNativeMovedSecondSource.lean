import LogicUnity.CrossRepo.WideNativeMovedEcho

/-! The next long request has the same numerical cut as the
old second transfer. Its two promoted rows carry the moved
head, and the final ordinary word is unchanged. -/
namespace LogicUnity.CrossRepo.WideNativeMovedSecondSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeThirdTransfer (Frame)
open LogicUnity.CrossRepo.WideNativeThirdComplete (out)
open LogicUnity.CrossRepo.WideNativeMovedEcho (front promoted next out_length)
open LogicUnity.CrossRepo.WideNativeEchoSource (echoLo echoHi)
open LogicUnity.CrossRepo.WideNativeSecondSource (secondHi secondRequest echoShift echoed_len echoShift_snoc)
open LogicUnity.CrossRepo.WideNativeSecondCopy (secondRename second_entry old_word_names)
open LogicUnity.CrossRepo.WideNativeSecondComplete (T0 secondRest)
open LogicUnity.CrossRepo.WideArchive

def secondRoot (F : Frame) (n : ℕ) : Row×ℕ :=
  ([F.u,F.v,F.w,echoLo F.owner n,echoHi F.owner n+1,echoHi F.owner n+2],3)

def cutPrefix (F : Frame) (n : ℕ) : Pat :=
  (out F n).dropLast++[([F.u,F.v,F.w,echoLo F.owner n,echoHi F.owner n,echoHi F.owner n+1],3)]

def src (F : Frame) (n : ℕ) : Pat :=
  [secondRoot F n]++promoted F n++(echoShift F.u F.v F.owner n).dropLast.dropLast

def img (F : Frame) (n : ℕ) : Pat := (src F n).map (mapRow (secondRename F.owner n))

theorem next_form (F : Frame) (n : ℕ) :
    next F n=((out F n).dropLast++front F n++promoted F n)++echoShift F.u F.v F.owner n := rfl

theorem next_snoc (F : Frame) {n : ℕ} (pos : 0<n) :
    next F n=(next F n).dropLast++[secondRequest F.owner n] := by
  have va : F.v+1<F.owner := by have := F.vw; have := F.wa; omega
  have eq := echoShift_snoc F.uv va pos
  rw [next_form]
  conv_lhs => rw [eq]
  conv_rhs => rw [eq]
  rw [←List.append_assoc,List.dropLast_concat]

theorem next_drop (F : Frame) {n : ℕ} (pos : 0<n) :
    (next F n).dropLast=(out F n).dropLast++front F n++promoted F n++
      (echoShift F.u F.v F.owner n).dropLast := by
  rw [next_form]
  conv_lhs => rw [echoShift_snoc F.uv (by have := F.vw; have := F.wa; omega) pos]
  rw [←List.append_assoc,List.dropLast_concat]

theorem start_at (F : Frame) (n : ℕ) : (cutPrefix F n).length+1=echoHi F.owner n+1 := by
  have sz := out_length F n
  simp only [cutPrefix,List.length_append,List.length_dropLast,sz,List.length_singleton]
  unfold echoHi
  omega

private theorem last_split {R : Pat} (h : R≠[]) : ∃ r,R=R.dropLast++[r] := by
  induction R using List.reverseRecOn with
  | nil => exact (h rfl).elim
  | append_singleton l r _ => exact ⟨r,by simp⟩

theorem present (F : Frame) {n : ℕ} (pos : 0<n) :
    ∃ r,(next F n).dropLast=cutPrefix F n++src F n++[r] := by
  let R := (echoShift F.u F.v F.owner n).dropLast
  have h : R≠[] := by
    have len : R.length=3*n-2 := by
      simp [R,echoShift,echoed_len]
      omega
    intro e
    rw [e,List.length_nil] at len
    omega
  obtain ⟨r,e⟩ := last_split h
  refine ⟨r,?_⟩
  rw [next_drop F pos]
  change ((out F n).dropLast++front F n++promoted F n)++R=_
  conv_lhs => rw [e]
  simp only [cutPrefix,front,src,secondRoot,R,List.append_assoc,List.cons_append,List.nil_append]

theorem span (F : Frame) {n : ℕ} (pos : 0<n) :
    (src F n).length=secondHi F.owner n-(echoHi F.owner n+1) := by
  simp [src,promoted,echoShift,echoed_len,secondHi]
  omega

theorem names (F : Frame) {n : ℕ} (pos : 0<n) :
    ∀ r∈src F n,∀ x∈r.1,x≤secondHi F.owner n ∧
      (x<echoLo F.owner n ∨ x=echoLo F.owner n ∨ x=echoHi F.owner n ∨ echoHi F.owner n+1≤x) := by
  intro r hr x hx
  have uv := F.uv
  have vw := F.vw
  have wa := F.wa
  simp only [src,List.mem_append,List.mem_singleton] at hr
  rcases hr with (rfl|prom)|tail
  · simp [secondRoot] at hx
    unfold secondHi echoLo echoHi at *
    omega
  · simp only [promoted,List.mem_cons,List.not_mem_nil,or_false] at prom
    rcases prom with rfl|rfl
    all_goals simp at hx; unfold secondHi echoLo echoHi at *; omega
  · exact old_word_names uv (by omega) pos r tail x hx

theorem second_copy (F : Frame) {n : ℕ} (pos : 0<n) :
    copied (next F n)=some ((next F n).dropLast++img F n) := by
  obtain ⟨r,e⟩ := present F pos
  have shape := (next_snoc F pos).trans (congrArg (·++[secondRequest F.owner n]) e)
  have wide : 2+2≤(secondRequest F.owner n).1.length := by simp [secondRequest]
  have lo : (cutPrefix F n).length+1=fromEnd (secondRequest F.owner n).1 (2+2) := start_at F n
  have count : (src F n).length=fromEnd (secondRequest F.owner n).1 (2+1)-
      fromEnd (secondRequest F.owner n).1 (2+2) := span F pos
  have big : (cutPrefix F n).length+(src F n).length+([r] : Pat).length≠1 := by
    have a := start_at F n
    unfold echoHi at a
    simp only [List.length_singleton]
    omega
  have looked : optMap (fun r : Row×ℕ=>(ap r.1 (secondRequest F.owner n).1 2).map
      (fun s=>(s,r.2))) (src F n)=some (img F n) := by
    apply optMap_eq_map
    intro s hs
    have opts (x : ℕ) (hx : x∈s.1) := names F pos s hs x hx
    have a : ap s.1 (secondRequest F.owner n).1 2=some (s.1.map (secondRename F.owner n)) := by
      unfold ap
      rw [if_neg (by simp [secondRequest,fromEnd,echoHi])]
      exact optMap_eq_map (fun x hx=>second_entry (opts x hx).1 (opts x hx).2)
    rw [a]
    rfl
  have h : copied (cutPrefix F n++src F n++[r]++[secondRequest F.owner n])=
      some (cutPrefix F n++src F n++[r]++img F n) :=
    copied_block wide lo count big looked
  rw [shape,h,List.dropLast_concat]

end LogicUnity.CrossRepo.WideNativeMovedSecondSource

#print axioms LogicUnity.CrossRepo.WideNativeMovedSecondSource.second_copy
