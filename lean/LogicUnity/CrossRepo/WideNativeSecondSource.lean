import LogicUnity.CrossRepo.WideNativeEchoReplay

/-! The echo creates a six-entry request at a known
position. Its new source begins at the second echo row
and ends just before the two final copied rows. -/
namespace LogicUnity.CrossRepo.WideNativeSecondSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeTransfer WideNativeTransferComplete
open LogicUnity.CrossRepo.WideNativeTransferReplay WideNativeEchoSource WideNativeEchoCopy
open LogicUnity.CrossRepo.WideNativeEchoComplete WideNativeEchoReplay
open LogicUnity.CrossRepo.WideCompletionWord WideWarmExit WideArchive WideXDrain

def secondHi (a n : ℕ) : ℕ := echoHi a n+1+3*n

def secondRequest (a n : ℕ) : Row×ℕ :=
  ([echoLo a n,echoHi a n,echoHi a n+1,secondHi a n,secondHi a n+1,secondHi a n+2],2)

def echoShift (u v a n : ℕ) : Pat :=
  (echoed u v a n).map (mapRow (bump (echoHi a n+2)))

theorem echoed_len (u v a n : ℕ) : (echoed u v a n).length=3*n-1 := by
  simp [echoed,bumped_len]

theorem word_snoc_pair (n : ℕ) :
    (repeatWord (n+1)).dropLast=
      (repeatWord n++[nodeRow 4 (5+3*n)])++[([2,3,4,5+3*n,6+3*n,7+3*n],2)] := by
  rw [repeatWord_succ,List.dropLast_concat,body]
  simp [List.append_assoc]

theorem echoShift_snoc {u v a n : ℕ} (uv : u<v) (va : v+1<a) (pos : 0<n) :
    echoShift u v a n=(echoShift u v a n).dropLast++[secondRequest a n] := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  subst n
  unfold echoShift echoed
  rw [bumped_drop,word_snoc_pair]
  simp only [List.map_append,List.map_singleton,List.dropLast_concat]
  congr 1
  let J := a+3+3*(k+1)
  let H := echoLo a (k+1)
  let L := echoHi a (k+1)
  let g (x : ℕ) := bump (L+2)
      (echoRename a (k+1) (bump J (relocate v a (k+1) (nativeAt u v a x))))
  apply congrArg (fun x : Row×ℕ=>[x])
  change ([g 2,g 3,g 4,g (5+3*k),g (6+3*k),g (7+3*k)],(2:ℕ))=_
  have hJ : J=H+1 := by dsimp [J,H,echoLo]; omega
  have ae : a+1<H := by dsimp [H,echoLo]; omega
  have HL : H<L := by dsimp [H,L,echoLo,echoHi]; omega
  have r₂ : relocate v a (k+1) (nativeAt u v a 2)=a+1 := by simp [nativeAt,relocate]
  have r₃ : relocate v a (k+1) (nativeAt u v a 3)=H := by
    simp [nativeAt,relocate,H,echoLo,show ¬a<v+1 by omega,show a≠v+1 by omega]
  have r₄ : relocate v a (k+1) (nativeAt u v a 4)=J := by
    simp [nativeAt,relocate,J,show ¬a+1<v+1 by omega,show a+1≠v+1 by omega,show a+1≠a by omega]
    omega
  have keep (p x : ℕ) (h : x≤p) : bump p x=x := if_neg (not_lt.mpr h)
  have bumpUp (p x : ℕ) (h : p<x) : bump p x=x+1 := if_pos h
  have nameAt : echoRename a (k+1) (a+1)=H := by simp [echoRename,H]
  have nameHigh (x : ℕ) (h : H≤x) : echoRename a (k+1) x=L+x-H := by
    unfold echoRename
    rw [if_neg (by omega),if_neg (by omega)]
  have g₂ : g 2=H := by
    unfold g
    rw [r₂,keep J _ (by omega),nameAt,keep _ _ (by omega)]
  have g₃ : g 3=L := by
    unfold g
    rw [r₃,keep J _ (by omega),nameHigh H le_rfl,Nat.add_sub_cancel,keep _ _ (by omega)]
  have g₄ : g 4=L+1 := by
    unfold g
    rw [r₄,keep J _ le_rfl,nameHigh J (by omega),
      show L+J-H=L+1 by omega,keep _ _ (by omega)]
  have gH (t : ℕ) : g (5+3*k+t)=secondHi a (k+1)+t := by
    let x := 5+3*k+t
    have source : nativeAt u v a x=a+2+3*k+t := by
      simp [nativeAt,show x≠0 by dsimp [x]; omega,show x≠1 by dsimp [x]; omega,
        show x≠2 by dsimp [x]; omega]
      dsimp [x]
      omega
    have reloc : relocate v a (k+1) (a+2+3*k+t)=J+1+3*k+t := by
      unfold relocate
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      dsimp [J]
      omega
    change g x=_
    unfold g
    rw [source,reloc,bumpUp J _ (by omega),nameHigh _ (by omega)]
    have num : L+(J+1+3*k+t+1)-H=L+3*(k+1)+t := by omega
    rw [num,bumpUp _ _ (by omega)]
    unfold secondHi
    dsimp [L]
    omega
  have t₀ : g (5+3*k)=secondHi a (k+1) := by simpa using gH 0
  have t₁ : g (6+3*k)=secondHi a (k+1)+1 := by rw [show 6+3*k=5+3*k+1 by omega]; exact gH 1
  have t₂ : g (7+3*k)=secondHi a (k+1)+2 := by rw [show 7+3*k=5+3*k+2 by omega]; exact gH 2
  rw [g₂,g₃,g₄,t₀,t₁,t₂]
  rfl

def secondSource (u v a n : ℕ) : Pat :=
  [firstRow u v (echoLo a n) (echoHi a n+1)]++
    echoPromoted u v a n++(echoShift u v a n).dropLast.dropLast

private theorem last_split {R : Pat} (h : R≠[]) : ∃ r,R=R.dropLast++[r] := by
  induction R using List.reverseRecOn with
  | nil => exact (h rfl).elim
  | append_singleton l r ih => exact ⟨r,by simp⟩

theorem second_present {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (positive : 0<n) :
    (⟨echoHi F.owner n+1,secondSource u v F.owner n⟩ : Slice).Present (echoOut F n).dropLast := by
  let a := F.owner
  let U := (corrected F n).dropLast++[firstRow u v (echoLo a n) (echoHi a n)]
  let R := (echoShift u v a n).dropLast
  have h : R≠[] := by
    have len : R.length=3*n-2 := by
      simp [R,echoShift,echoed_len]
      omega
    intro e
    rw [e,List.length_nil] at len
    omega
  obtain ⟨last,e⟩ := last_split h
  have addr : U.length+1=echoHi a n+1 := by
    have sz := corrected_length F form
    simp [U,sz]
    dsimp [a]
    unfold echoHi
    omega
  refine ⟨U,[last],addr,?_⟩
  change ((corrected F n).dropLast++echoFront u v a n++echoPromoted u v a n++echoShift u v a n).dropLast=_
  rw [echoShift_snoc F.head_order F.owner_lo positive,←List.append_assoc,List.dropLast_concat]
  change _++R=_
  rw [e]
  simp [echoFront,secondSource,R,U,a,List.append_assoc]

theorem second_span {u v : ℕ} (F : XFrame u v 0) {n : ℕ} (positive : 0<n) :
    (secondSource u v F.owner n).length=secondHi F.owner n-(echoHi F.owner n+1) := by
  simp [secondSource,echoPromoted,echoShift,echoed_len,secondHi]
  omega

end LogicUnity.CrossRepo.WideNativeSecondSource

#print axioms LogicUnity.CrossRepo.WideNativeSecondSource.second_present
#print axioms LogicUnity.CrossRepo.WideNativeSecondSource.second_span
