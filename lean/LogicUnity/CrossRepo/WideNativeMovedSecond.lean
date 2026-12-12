import LogicUnity.CrossRepo.WideNativeMovedSecondSource
import LogicUnity.CrossRepo.RawSingleCompletion

/-! The two promoted rows now carry the moved head and a
two-marker warm spine. The one-row completion uses the
actual old echo owner, while the word continues unchanged. -/
namespace LogicUnity.CrossRepo.WideNativeMovedSecond

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeThirdTransfer (Frame)
open LogicUnity.CrossRepo.WideNativeThirdComplete (out)
open LogicUnity.CrossRepo.WideNativeMovedEcho (front promoted next out_length cut_ready lo_pred)
open LogicUnity.CrossRepo.WideNativeMovedSecondSource
open LogicUnity.CrossRepo.WideNativeEchoSource (echoLo echoHi)
open LogicUnity.CrossRepo.WideNativeEchoReplay (echoed_even)
open LogicUnity.CrossRepo.WideNativeSecondSource (secondHi secondRequest echoShift echoed_len)
open LogicUnity.CrossRepo.WideNativeSecondCopy (secondRename)
open LogicUnity.CrossRepo.WideNativeSecondComplete (T0 secondRest)
open LogicUnity.CrossRepo.WideNativeSecondReplay (second_rest_even)
open LogicUnity.CrossRepo.WideCompletionWord (bump)
open LogicUnity.CrossRepo.WideWarmExit WideNormalizationTrace
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)
open LogicUnity.CrossRepo.WideNativeRequest (one_pred)
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.RawSingleCompletion

def rear (F : Frame) (n : ℕ) : Pat :=
  [([F.u,F.v,F.w,echoHi F.owner n+1,T0 F.owner n,T0 F.owner n+1],3),
   ([F.u,F.v,F.w,F.owner+1,echoHi F.owner n+1,T0 F.owner n,T0 F.owner n+1,T0 F.owner n+2],4)]

def oddRow (F : Frame) (n : ℕ) : Row×ℕ :=
  ([F.u,F.v,F.w,F.owner+1,echoHi F.owner n+1,T0 F.owner n,T0 F.owner n+1,T0 F.owner n+2,T0 F.owner n+3],4)

def raised (F : Frame) (n : ℕ) : Pat :=
  [([F.u,F.v,F.w,F.owner+1,echoLo F.owner n,echoHi F.owner n+1,T0 F.owner n,T0 F.owner n+1,T0 F.owner n+2,T0 F.owner n+3],5),
   ([F.u,F.v,F.w,F.owner+1,echoLo F.owner n,echoHi F.owner n+1,T0 F.owner n,T0 F.owner n+1,T0 F.owner n+2,T0 F.owner n+3,T0 F.owner n+4],5)]

def landing (F : Frame) (n : ℕ) : Pat :=
  ((next F n).dropLast++rear F n++raised F n)++
    (secondRest F.u F.v F.owner n).map (mapRow (bump (T0 F.owner n+2)))

theorem image_eq (F : Frame) (n : ℕ) :
    img F n=(rear F n++[oddRow F n])++secondRest F.u F.v F.owner n := by
  let a := F.owner
  let H := echoLo a n
  let L := echoHi a n
  let T := T0 a n
  have uv := F.uv
  have vw := F.vw
  have wa := F.wa
  have h : a+1<H := by dsimp [H,echoLo]; omega
  have hl : H<L := by dsimp [H,L,echoHi,echoLo]; omega
  have low (x : ℕ) (hx : x<H) : secondRename a n x=x := if_pos hx
  have atH : secondRename a n H=L+1 := by
    unfold secondRename
    change (if H<H then H else if H=H then L+1 else _)=_
    simp
  have high (k : ℕ) : secondRename a n (L+1+k)=T+k := by
    unfold secondRename
    change (if L+1+k<H then _ else if L+1+k=H then _ else if L+1+k=L then _
      else T+(L+1+k)-(L+1))=_
    simp [show ¬L+1+k<H by omega,show L+1+k≠H by omega,show L+1+k≠L by omega]
    omega
  have f₀ : secondRename a n (L+1)=T := by simpa using high 0
  have f₁ : secondRename a n (L+2)=T+1 := high 1
  have f₂ : secondRename a n (L+3)=T+2 := high 2
  have f₃ : secondRename a n (L+4)=T+3 := high 3
  have f₄ : secondRename a n (L+5)=T+4 := high 4
  have uH : F.u<H := by omega
  have vH : F.v<H := by omega
  have wH : F.w<H := by omega
  dsimp only [a,H,L,T] at f₀ f₁ f₂ f₃ f₄ atH low h uH vH wH
  simp only [img,src,List.map_append,List.map_cons,List.map_nil,mapRow,secondRoot,
    promoted,low F.u uH,low F.v vH,low F.w wH,low (F.owner+1) h,atH,f₀,f₁,f₂,f₃,f₄,
    rear,oddRow,secondRest,List.append_assoc,List.cons_append,List.nil_append]

theorem next_length (F : Frame) {n : ℕ} (pos : 0<n) : (next F n).length=T0 F.owner n := by
  have old := out_length F n
  rw [next_form]
  simp [front,promoted,echoShift,echoed_len,T0,secondHi,old]
  have high : 0<echoHi F.owner n := by unfold echoHi; omega
  omega

theorem next_stable (F : Frame) {n : ℕ} (pos : 0<n) : Stable (next F n).dropLast := by
  rw [next_drop F pos,List.append_assoc,List.append_assoc]
  apply stable_append_local (cut_ready F pos)
  intro r hr fit
  rcases List.mem_append.mp hr with f|h
  · simp only [front,List.mem_cons,List.not_mem_nil,or_false] at f
    rcases f with rfl|rfl <;> simp [suitable] at fit
  rcases List.mem_append.mp h with p|tail
  · simp only [promoted,List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl
    · simp [suitable] at fit
    · change echoLo F.owner n≤F.owner+1 ∨
        (echoLo F.owner n-1<((out F n).dropLast++_).length ∧
          completionPredecessor ((out F n).dropLast++_) (echoLo F.owner n)≤F.owner+1)
      have place := out_length F n
      refine Or.inr ⟨?_,(lo_pred F pos _).le⟩
      simp only [List.length_append,List.length_dropLast,place]
      unfold echoLo echoHi
      omega
  · obtain ⟨r',mem,eq⟩ := List.mem_map.mp ((echoShift F.u F.v F.owner n).dropLast_prefix.mem tail)
    have odd : suitable r'.1=true := by rw [←eq] at fit; simpa [mapRow,suitable] using fit
    rw [echoed_even _ _ _ _ r' mem] at odd
    cases odd

theorem second_pred (F : Frame) {n : ℕ} (pos : 0<n) (D : Pat) :
    completionPredecessor ((next F n).dropLast++D) (echoHi F.owner n+1)=echoLo F.owner n := by
  obtain ⟨r,e⟩ := present F pos
  have loc : (⟨echoHi F.owner n+1,[secondRoot F n]⟩ : Slice).Present ((next F n).dropLast++D) := by
    refine ⟨cutPrefix F n,promoted F n++(echoShift F.u F.v F.owner n).dropLast.dropLast++[r]++D,start_at F n,?_⟩
    rw [e]
    simp only [src,List.append_assoc]
  exact (one_pred loc).trans rfl

theorem chain (F : Frame) {n : ℕ} (pos : 0<n) (D : Pat) :
    chainXs ((next F n).dropLast++D) (F.owner+1) (echoHi F.owner n+1) (echoHi F.owner n+1)=
      [echoHi F.owner n+1,echoLo F.owner n,F.owner+1] := by
  let Q := (next F n).dropLast++D
  have old : completionPredecessor Q (echoLo F.owner n)=F.owner+1 := by
    unfold Q
    rw [next_drop F pos,List.append_assoc,List.append_assoc,List.append_assoc]
    exact lo_pred F pos _
  have above : F.owner+1<echoLo F.owner n := by unfold echoLo; omega
  have further : F.owner+1<echoHi F.owner n+1 := by unfold echoHi; omega
  have g : echoHi F.owner n-1+1=echoHi F.owner n := by unfold echoHi; omega
  have e := chainXs_follow_gap Q (fuel:=echoHi F.owner n-1) above old
  rw [g,chainXs_stop Q (lo:=F.owner+1) (x:=F.owner+1) (Nat.lt_irrefl _)] at e
  have step := chainXs_follow_gap Q (fuel:=echoHi F.owner n) further (second_pred F pos D)
  rw [e] at step
  exact step

theorem second_M (F : Frame) {n : ℕ} (pos : 0<n) :
    M (next F n)=some (landing F n) := by
  let Q := (next F n).dropLast
  let B := rear F n
  let D := secondRest F.u F.v F.owner n
  let r := oddRow F n
  let i := T0 F.owner n+2
  have copy : copied (next F n)=some (Q++((B++[r])++D)) := by
    rw [second_copy F pos,image_eq]
  have left : ordinary B := by
    intro z hz
    simp only [B,rear,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> simp [suitable]
  have fit : suitable r.1=true := by simp [r,oddRow,suitable]
  have right : ordinary D := second_rest_even _ _ _ _
  have atP : (Q++B).length+1=i := by
    have high : 0<T0 F.owner n := by unfold T0 secondHi echoHi; omega
    have len := next_length F pos
    simp only [Q,B,List.length_append,List.length_dropLast,len,rear,List.length_cons,List.length_nil,i]
    omega
  have ch : ((chainXs (((Q++B)++[r])++D) (r.1.getD (r.2-1) 0)
      (r.1.getD r.2 0) (r.1.getD r.2 0)).drop 1).dropLast=[echoLo F.owner n] := by
    change ((chainXs (((Q++B)++[r])++D) (F.owner+1)
      (echoHi F.owner n+1) (echoHi F.owner n+1)).drop 1).dropLast=_
    have e := chain F pos ((B++[r])++D)
    have h : chainXs (((Q++B)++[r])++D) (F.owner+1) (echoHi F.owner n+1)
        (echoHi F.owner n+1)=[echoHi F.owner n+1,echoLo F.owner n,F.owner+1] := by
      simpa only [Q,List.append_assoc] using e
    rw [h]
    rfl
  have move := M_one _ Q B D r i (echoLo F.owner n) (next_stable F pos) copy left fit right atP ch
  simpa [landing,promoted,raised,inserted,Q,B,D,r,i,oddRow,List.range',List.append_assoc,Nat.add_assoc]
    using move

theorem second_step (F : Frame) {n : ℕ} (pos : 0<n) : Replay 1 (next F n) (landing F n) := by
  have sz : (next F n).dropLast.length≠1 := by
    rw [List.length_dropLast,next_length F pos]
    unfold T0 secondHi echoHi
    omega
  have c := second_copy F pos
  conv at c => lhs; rw [next_snoc F pos]
  have early := case_of_copy sz c (by simp [secondRequest]) (by simp [secondRequest])
  rw [←next_snoc F pos] at early
  exact .transient early (second_M F pos) (.done _)

end LogicUnity.CrossRepo.WideNativeMovedSecond

#print axioms LogicUnity.CrossRepo.WideNativeMovedSecond.second_step
