import LogicUnity.CrossRepo.WideNativeSecondCopy

/-! The second transfer again has exactly one missing
coordinate. It is the older echo owner. The new
promoted pair extends the retained spine. -/
namespace LogicUnity.CrossRepo.WideNativeSecondComplete

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeEchoComplete WideNativeEchoReplay
open LogicUnity.CrossRepo.WideNativeEchoSource WideNativeSecondSource WideNativeSecondCopy
open LogicUnity.CrossRepo.WideNativeTransferReplay WideNativeTransferComplete WideXDrain WideWarmExit WideArchive
open LogicUnity.CrossRepo.WideCompletionWord WideCleanupPair WideNativeRequest WideHeadHistory

def T0 (a n : ℕ) := secondHi a n+1

def secondFront (u v a n : ℕ) : Pat :=
  [firstRow u v (echoHi a n+1) (T0 a n),
   ([u,v,v+1,a+1,echoHi a n+1,T0 a n,T0 a n+1,T0 a n+2],4)]

def secondOdd (u v a n : ℕ) : Row×ℕ :=
  ([u,v,v+1,a+1,echoHi a n+1,T0 a n,T0 a n+1,T0 a n+2,T0 a n+3],4)

def secondRest (u v a n : ℕ) : Pat :=
  ((echoShift u v a n).dropLast.dropLast).map (mapRow (secondRename a n))

def secondPromoted (u v a n : ℕ) : Pat :=
  [([u,v,v+1,a+1,echoLo a n,echoHi a n+1,T0 a n,T0 a n+1,T0 a n+2,T0 a n+3],5),
   ([u,v,v+1,a+1,echoLo a n,echoHi a n+1,T0 a n,T0 a n+1,T0 a n+2,T0 a n+3,T0 a n+4],5)]

theorem second_image_split {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    : secondImage F n=(secondFront u v F.owner n++[secondOdd u v F.owner n])++secondRest u v F.owner n := by
  let a := F.owner
  let H := echoLo a n
  let L := echoHi a n
  let T := T0 a n
  have uv := F.head_order
  have va : v+1<a := F.owner_lo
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
  change ([firstRow u v H (L+1)]++echoPromoted u v a n++
    (echoShift u v a n).dropLast.dropLast).map (mapRow (secondRename a n))=_
  simp only [List.map_append,List.map_cons,List.map_nil,mapRow,firstRow,WideWarmRibbon.X_head,
    echoPromoted,low u (by omega),low v (by omega),low (v+1) (by omega),low (a+1) h,
    atH,high 0,high 1,high 2,high 3,high 4]
  have f₀ : secondRename a n (L+1)=T := by simpa using high 0
  have f₁ : secondRename a n (L+2)=T+1 := high 1
  have f₂ : secondRename a n (L+3)=T+2 := high 2
  have f₃ : secondRename a n (L+4)=T+3 := high 3
  have f₄ : secondRename a n (L+5)=T+4 := high 4
  dsimp only [a,H,L,T] at f₀ f₁ f₂ f₃ f₄ atH ⊢
  simp only [f₀,f₁,f₂,f₃,f₄,atH,secondFront,secondOdd,secondRest,firstRow,WideWarmRibbon.X_head,List.append_assoc,
    List.cons_append,List.nil_append,Nat.add_zero,Nat.add_assoc,
    show (1:ℕ)+1=2 by decide]

theorem echoOut_drop {u v : ℕ} (F : XFrame u v 0) {n : ℕ} (positive : 0<n) :
    (echoOut F n).dropLast=(corrected F n).dropLast++echoFront u v F.owner n++
      echoPromoted u v F.owner n++(echoShift u v F.owner n).dropLast := by
  change (((corrected F n).dropLast++echoFront u v F.owner n++echoPromoted u v F.owner n)++
    echoShift u v F.owner n).dropLast=_
  conv_lhs => rw [echoShift_snoc F.head_order F.owner_lo positive]
  rw [←List.append_assoc,List.dropLast_concat]

theorem echoOut_stable {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (positive : 0<n) : Stable (echoOut F n).dropLast := by
  rw [echoOut_drop F positive,List.append_assoc,List.append_assoc]
  apply stable_append_local (corrected_stable F form positive)
  intro r hr fit
  rcases List.mem_append.mp hr with front|h
  · simp only [echoFront,List.mem_cons,List.not_mem_nil,or_false] at front
    rcases front with rfl|rfl <;> simp [firstRow,WideWarmRibbon.X_head,suitable] at fit
  rcases List.mem_append.mp h with top|tail
  · simp only [echoPromoted,List.mem_cons,List.not_mem_nil,or_false] at top
    rcases top with rfl|rfl
    · simp [suitable] at fit
    · change echoLo F.owner n≤F.owner+1 ∨
        (echoLo F.owner n-1<((corrected F n).dropLast++_).length ∧
          completionPredecessor ((corrected F n).dropLast++_) (echoLo F.owner n)≤F.owner+1)
      have place := corrected_length F form
      have high : 0<echoHi F.owner n := by unfold echoHi; omega
      refine Or.inr ⟨?_,(echo_low_pred F form positive _).le⟩
      simp only [List.length_append,List.length_dropLast,place]
      unfold echoLo echoHi at *
      omega
  · obtain ⟨r',old,e⟩ := List.mem_map.mp ((echoShift u v F.owner n).dropLast_prefix.mem tail)
    have odd : suitable r'.1=true := by rw [←e] at fit; simpa [mapRow,suitable] using fit
    rw [echoed_even u v F.owner n r' old] at odd
    contradiction

theorem second_old_pred {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (pos : 0<n) (extra : Pat) :
    completionPredecessor ((echoOut F n).dropLast++extra) (echoLo F.owner n)=F.owner+1 := by
  rw [echoOut_drop F pos,List.append_assoc,List.append_assoc,List.append_assoc]
  exact echo_low_pred F form pos _

theorem second_front_pred {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (pos : 0<n) (extra : Pat) :
    completionPredecessor ((echoOut F n).dropLast++extra) (echoHi F.owner n+1)=echoLo F.owner n := by
  let r := firstRow u v (echoLo F.owner n) (echoHi F.owner n+1)
  obtain ⟨U,D,addr,shape⟩ := second_present F form pos
  have appears : (⟨echoHi F.owner n+1,[r]⟩ : Slice).Present ((echoOut F n).dropLast++extra) := by
    refine ⟨U,(echoPromoted u v F.owner n++(echoShift u v F.owner n).dropLast.dropLast)++D++extra,addr,?_⟩
    rw [shape]
    simp [secondSource,r,List.append_assoc]
  rw [one_pred appears]
  rfl

theorem second_chain {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (pos : 0<n) (extra : Pat) :
    chainXs ((echoOut F n).dropLast++extra) (F.owner+1) (echoHi F.owner n+1) (echoHi F.owner n+1)=
      [echoHi F.owner n+1,echoLo F.owner n,F.owner+1] := by
  let Q := (echoOut F n).dropLast++extra
  have above : F.owner+1<echoLo F.owner n := by unfold echoLo; omega
  have further : F.owner+1<echoHi F.owner n+1 := by unfold echoHi; omega
  have f : echoHi F.owner n-1+1=echoHi F.owner n := by unfold echoHi; omega
  have e := chainXs_follow_gap Q (fuel:=echoHi F.owner n-1) above (second_old_pred F form pos extra)
  rw [f,chainXs_stop Q (lo:=F.owner+1) (x:=F.owner+1) (Nat.lt_irrefl _)] at e
  have next := chainXs_follow_gap Q (fuel:=echoHi F.owner n) further (second_front_pred F form pos extra)
  rw [e] at next
  exact next

end LogicUnity.CrossRepo.WideNativeSecondComplete

#print axioms LogicUnity.CrossRepo.WideNativeSecondComplete.second_image_split
#print axioms LogicUnity.CrossRepo.WideNativeSecondComplete.second_chain
