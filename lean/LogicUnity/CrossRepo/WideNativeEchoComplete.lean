import LogicUnity.CrossRepo.WideNativeEchoCopy

/-! The short echo incurs exactly one completion, at the
second promoted row. Its missing coordinate is the
previous second-root address. -/
namespace LogicUnity.CrossRepo.WideNativeEchoComplete

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeTransferComplete WideNativeTransferReplay
open LogicUnity.CrossRepo.WideNativeEchoSource WideNativeEchoCopy WideNativeRequest WideXDrain
open LogicUnity.CrossRepo.WideCompletionWord WideWarmExit WideArchive
open LogicUnity.CrossRepo.WideCleanupPair WideNormalizationTrace

def echoFront (u v a n : ℕ) : Pat :=
  [firstRow u v (echoLo a n) (echoHi a n),firstRow u v (echoLo a n) (echoHi a n+1)]

def echoOdd (u v a n : ℕ) : Row×ℕ :=
  ([u,v,v+1,echoLo a n,echoHi a n+1,echoHi a n+2,echoHi a n+3],3)

def echoed (u v a n : ℕ) : Pat :=
  ((bumped u v a n).dropLast).map (mapRow (echoRename a n))

def echoPromoted (u v a n : ℕ) : Pat :=
  [([u,v,v+1,a+1,echoLo a n,echoHi a n+1,echoHi a n+2,echoHi a n+3],4),
   ([u,v,v+1,a+1,echoLo a n,echoHi a n+1,echoHi a n+2,echoHi a n+3,echoHi a n+4],4)]

theorem echo_image_split {u v : ℕ} (F : XFrame u v 0) {n : ℕ} (positive : 0<n) :
    echoImage F n=(echoFront u v F.owner n++[echoOdd u v F.owner n])++echoed u v F.owner n := by
  let a := F.owner
  have uv := F.head_order
  have va : v+1<a := F.owner_lo
  change ([mapRow (nativeAt u v a) (nodeRow 4 (5+3*n))]++promotedTransfer u v a n++
      (bumped u v a n).dropLast).map (mapRow (echoRename a n))=_
  have renameSmall (x : ℕ) (lo : x<a+1) : echoRename a n x=x := if_pos lo
  have renameAt : echoRename a n (a+1)=echoLo a n := by
    simp [echoRename]
  have renameHi (i : ℕ) : echoRename a n (echoLo a n+i)=echoHi a n+i := by
    unfold echoRename
    rw [if_neg (by unfold echoLo; omega),if_neg (by unfold echoLo; omega)]
    omega
  have e₀ : a+2+3*n=echoLo a n := rfl
  have e₁ : a+3+3*n=echoLo a n+1 := by unfold echoLo; omega
  have e₂ : a+4+3*n=echoLo a n+2 := by unfold echoLo; omega
  have e₃ : a+5+3*n=echoLo a n+3 := by unfold echoLo; omega
  have raw (x : ℕ) (lo : 3 ≤ x) : nativeAt u v a x=a+x-3 := by
    simp [nativeAt,show x≠0 by omega,show x≠1 by omega,show x≠2 by omega]
  have d₀ : a+4-3=a+1 := by omega
  have d₁ : a+(5+3*n)-3=echoLo a n := by unfold echoLo; omega
  have d₂ : a+(5+3*n+1)-3=echoLo a n+1 := by unfold echoLo; omega
  simp only [List.map_append,List.map_singleton,promotedTransfer,List.map_cons,List.map_nil,mapRow,
    nodeRow,show (4:ℕ)≠0 by decide,if_false,
    raw 4 (by decide),raw (5+3*n) (by omega),raw (5+3*n+1) (by omega),d₀,d₁,d₂,
    show nativeAt u v a 0=u by simp [nativeAt],show nativeAt u v a 1=v by simp [nativeAt],
    show nativeAt u v a 2=v+1 by simp [nativeAt]]
  rw [e₁]
  simp only [e₂,e₃,renameAt,renameSmall u (by omega),renameSmall v (by omega),
    renameSmall (v+1) (by omega),renameHi 1,renameHi 2,renameHi 3,
    show echoRename a n (echoLo a n)=echoHi a n by simpa using renameHi 0]
  simp only [echoFront,firstRow,WideWarmRibbon.X_head,echoOdd,echoed,List.append_assoc,Nat.add_assoc,
    a,show (1:ℕ)+1=2 by decide,List.cons_append,List.nil_append]

theorem corrected_drop {u v : ℕ} (F : XFrame u v 0) {n : ℕ} (positive : 0<n) :
    (corrected F n).dropLast=F.prefixRows.dropLast++promotedTransfer u v F.owner n++
      (bumped u v F.owner n).dropLast := by
  change ((F.prefixRows.dropLast++promotedTransfer u v F.owner n)++bumped u v F.owner n).dropLast=_
  conv_lhs => rw [bumped_last u v F.owner n F.head_order F.owner_lo positive]
  rw [←List.append_assoc,List.dropLast_concat]

theorem corrected_stable {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (positive : 0<n) :
    Stable (corrected F n).dropLast := by
  rw [corrected_drop F positive,List.append_assoc]
  apply stable_append_local (cut_stable F form)
  intro r hr fit
  rcases List.mem_append.mp hr with left|right
  · simp only [promotedTransfer,List.mem_cons,List.not_mem_nil,or_false] at left
    rcases left with rfl|rfl
    · simp [suitable] at fit
    · change F.owner+1≤v+1 ∨
        (F.owner+1-1<(F.prefixRows.dropLast++_).length ∧
          completionPredecessor (F.prefixRows.dropLast++_) (F.owner+1)≤v+1)
      have atF := F_head_location F form
      exact Or.inr ⟨by simp only [List.length_append]; omega,(copied_pred F form _).le⟩
  · have incl : (bumped u v F.owner n).dropLast<+:bumped u v F.owner n :=
      ⟨[echoRequest F.owner n],(bumped_last u v F.owner n F.head_order F.owner_lo positive).symm⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (incl.mem right)
    have no := rest_even u v F.owner n s hs
    have fit' : suitable s.1=true := by simpa [mapRow,suitable] using fit
    rw [no] at fit'
    contradiction

theorem echo_low_pred {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (positive : 0<n) (extra : Pat) :
    completionPredecessor ((corrected F n).dropLast++extra) (echoLo F.owner n)=F.owner+1 := by
  let r := mapRow (nativeAt u v F.owner) (nodeRow 4 (5+3*n))
  obtain ⟨Q,D,addr,e⟩ := echo_present F form positive
  have h : (⟨echoLo F.owner n,[r]⟩ : Slice).Present ((corrected F n).dropLast++extra) := by
    refine ⟨Q,((promotedTransfer u v F.owner n++(bumped u v F.owner n).dropLast)++D)++extra,addr,?_⟩
    rw [e]
    simp [echoSource,r,List.append_assoc]
  rw [one_pred h]
  change nativeAt u v F.owner 4=F.owner+1
  simp [nativeAt]

end LogicUnity.CrossRepo.WideNativeEchoComplete
