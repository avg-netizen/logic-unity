import LogicUnity.CrossRepo.WideNativeCarrierTransfer
import LogicUnity.CrossRepo.WideNativeAlternating

/-! The transferred ordinary word is independent of the old third
address. Only the completed roots remember it; the echo indexes
and its short terminal request are unchanged. -/
namespace LogicUnity.CrossRepo.WideNativeMovedEchoSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeThirdTransfer WideNativeThirdPort WideNativeThirdComplete
open LogicUnity.CrossRepo.WideNativeTransfer (relocate)
open LogicUnity.CrossRepo.WideNativeColdCopy (nativeAt)
open LogicUnity.CrossRepo.WideCompletionWord WideWarmRibbon WideNativeAlternating
open LogicUnity.CrossRepo.WideNativeEchoSource (echoLo echoHi echoRequest bumped bumped_last bumped_len)
open LogicUnity.CrossRepo.WideNativeEchoCopy (bumped_drop_names echoRename echo_entry)
open LogicUnity.CrossRepo.WideArchive

theorem rest_eq (F : Frame) (n : ℕ) :
    rest F n=WideNativeTransferComplete.rest F.u F.v F.owner n := by
  have uv := F.uv
  have vw := F.vw
  have wa := F.wa
  have w : F.w-1+1=F.w := by omega
  have au : F.u<F.w := by omega
  have wu : F.u<F.v+1 := by omega
  have va : F.v+1<F.owner := by omega
  unfold rest WideNativeTransferComplete.rest
  simp only [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,mapRow,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,f]
  by_cases h0 : x=0
  · subst x
    simp [at3,nativeAt,relocate,w,au,wu]
  by_cases h1 : x=1
  · subst x
    simp [at3,nativeAt,relocate,w,F.vw]
  by_cases h2 : x=2
  · subst x
    simp [at3,nativeAt,relocate,w]
  have ha : F.owner≤F.owner+x-3 := by omega
  simp [at3,nativeAt,relocate,w,h0,h1,h2,
    show ¬F.owner+x-3<F.w by omega,show F.owner+x-3≠F.w by omega,
    show ¬F.owner+x-3<F.v+1 by omega,show F.owner+x-3≠F.v+1 by omega]

theorem out_eq (F : Frame) (n : ℕ) :
    out F n=(cut F n++WideNativeThirdComplete.paired F n)++bumped F.u F.v F.owner n := by
  rw [out,rest_eq,bumped]

def tailRoot (F : Frame) (n : ℕ) : Row×ℕ :=
  ([F.u,F.v,F.w,F.owner+1,echoLo F.owner n,echoLo F.owner n+1],3)

def start (F : Frame) (n : ℕ) : Pat :=
  F.older++(([nodeRow 0 3,nodeRow 0 4]++repeatWord n).map
    (mapRow (at3 F.u F.v F.w F.owner)))

theorem cut_eq (F : Frame) (n : ℕ) : cut F n=start F n++[tailRoot F n] := by
  unfold cut front start
  rw [List.map_append,←List.append_assoc,List.map_singleton]
  have aff (x : ℕ) (lo : 3 ≤ x) : at3 F.u F.v F.w F.owner x=F.owner+x-3 := by
    simp [at3,show x≠0 by omega,show x≠1 by omega,show x≠2 by omega]
  have h : mapRow (at3 F.u F.v F.w F.owner) (nodeRow 4 (5+3*n))=tailRoot F n := by
    simp only [tailRoot,nodeRow,mapRow,show (4:ℕ)≠0 by decide,if_false,List.map_cons,List.map_nil,
      aff 4 (by decide),aff (5+3*n) (by omega),aff (5+3*n+1) (by omega),echoLo,
      show at3 F.u F.v F.w F.owner 0=F.u by simp [at3],
      show at3 F.u F.v F.w F.owner 1=F.v by simp [at3],
      show at3 F.u F.v F.w F.owner 2=F.w by simp [at3]]
    rw [show F.owner+4-3=F.owner+1 by omega,
      show F.owner+(5+3*n)-3=F.owner+2+3*n by omega,
      show F.owner+(5+3*n+1)-3=F.owner+2+3*n+1 by omega]
  rw [h]

theorem start_at (F : Frame) (n : ℕ) : (start F n).length+1=echoLo F.owner n := by
  have h := cut_at F n
  rw [cut_eq,List.length_append,List.length_singleton] at h
  unfold echoLo
  omega

def src (F : Frame) (n : ℕ) : Pat :=
  [tailRoot F n]++WideNativeThirdComplete.paired F n++(bumped F.u F.v F.owner n).dropLast

def img (F : Frame) (n : ℕ) : Pat := (src F n).map (mapRow (echoRename F.owner n))

theorem out_shape (F : Frame) {n : ℕ} (pos : 0<n) :
    out F n=start F n++src F n++[echoRequest F.owner n] := by
  rw [out_eq,cut_eq]
  conv_lhs => rw [bumped_last _ _ _ _ F.uv (by have := F.vw; have := F.wa; omega) pos]
  simp only [src,List.append_assoc]

theorem src_len (F : Frame) {n : ℕ} (pos : 0<n) :
    (src F n).length=echoHi F.owner n-echoLo F.owner n := by
  simp only [src,WideNativeThirdComplete.paired,List.length_append,List.length_cons,List.length_nil,List.length_dropLast,
    bumped_len,echoHi,echoLo]
  omega

theorem src_names (F : Frame) {n : ℕ} (pos : 0<n) :
    ∀ r∈src F n,∀ x∈r.1,x≤echoHi F.owner n ∧
      (x<F.owner+1 ∨ x=F.owner+1 ∨ echoLo F.owner n≤x) := by
  intro r hr x hx
  have uv := F.uv
  have vw := F.vw
  have wa := F.wa
  simp only [src,List.mem_append,List.mem_singleton] at hr
  rcases hr with (rfl|pairs)|word
  · simp [tailRoot,echoLo] at hx
    unfold echoLo echoHi
    omega
  · simp only [WideNativeThirdComplete.paired,List.mem_cons,List.not_mem_nil,or_false] at pairs
    rcases pairs with rfl|rfl
    all_goals (simp at hx; unfold echoLo echoHi; omega)
  · exact bumped_drop_names uv (by omega) pos r word x hx

theorem echo_copy (F : Frame) {n : ℕ} (pos : 0<n) :
    copied (out F n)=some ((out F n).dropLast++img F n) := by
  have lo : (start F n).length+1=fromEnd (echoRequest F.owner n).1 (1+2) := start_at F n
  have sz : (src F n).length=fromEnd (echoRequest F.owner n).1 (1+1)-
      fromEnd (echoRequest F.owner n).1 (1+2) := src_len F pos
  have big : (start F n).length+(src F n).length+([] : Pat).length≠1 := by
    have e := start_at F n
    unfold echoLo at e
    simp only [List.length_nil,Nat.add_zero]
    omega
  have looked : optMap (fun r : Row×ℕ=>(ap r.1 (echoRequest F.owner n).1 1).map
      (fun s=>(s,r.2))) (src F n)=some (img F n) := by
    apply optMap_eq_map
    intro r hr
    have gets (x : ℕ) (hx : x∈r.1) := src_names F pos r hr x hx
    have a : ap r.1 (echoRequest F.owner n).1 1=some (r.1.map (echoRename F.owner n)) := by
      unfold ap
      rw [if_neg (by simp [echoRequest,fromEnd,echoLo])]
      exact optMap_eq_map (fun x hx=>echo_entry (gets x hx).1 (gets x hx).2)
    rw [a]
    rfl
  have h : copied (start F n++src F n++[echoRequest F.owner n])=
      some (start F n++src F n++img F n) := by
    change copied (start F n++src F n++[((echoRequest F.owner n).1,1)])=_
    simpa only [List.append_nil] using copied_block (mid:=[]) (by simp [echoRequest]) lo sz big looked
  rw [out_shape F pos,h,List.dropLast_concat]

end LogicUnity.CrossRepo.WideNativeMovedEchoSource

#print axioms LogicUnity.CrossRepo.WideNativeMovedEchoSource.rest_eq
#print axioms LogicUnity.CrossRepo.WideNativeMovedEchoSource.echo_copy
