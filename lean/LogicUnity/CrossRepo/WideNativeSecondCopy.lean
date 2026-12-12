import LogicUnity.CrossRepo.WideNativeSecondSource

/-! The second transfer copies exactly the three leading
echo rows and the earlier whole words. Removing the
last word before this read gives its sharp upper cut. -/
namespace LogicUnity.CrossRepo.WideNativeSecondCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeTransfer WideNativeTransferComplete
open LogicUnity.CrossRepo.WideNativeTransferReplay WideNativeEchoSource WideNativeEchoCopy
open LogicUnity.CrossRepo.WideNativeEchoComplete WideNativeEchoReplay WideNativeSecondSource
open LogicUnity.CrossRepo.WideCompletionWord WideWarmExit WideArchive WideXDrain

def secondRename (a n x : ℕ) : ℕ :=
  if x<echoLo a n then x else if x=echoLo a n then echoHi a n+1 else
  if x=echoHi a n then secondHi a n else secondHi a n+1+x-(echoHi a n+1)

theorem triple_drop {n : ℕ} (positive : 0<n) :
    (repeatWord n).dropLast.dropLast.dropLast=repeatWord (n-1) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  subst n
  rw [word_snoc_pair,List.dropLast_concat,List.dropLast_concat]
  simp

theorem shift_cut {u v a n : ℕ} (pos : 0<n) :
    (echoShift u v a n).dropLast.dropLast=
      ((((repeatWord (n-1)).map (mapRow (nativeAt u v a))).map (mapRow (relocate v a n))).map
        (mapRow (bump (a+3+3*n)))).map
          (mapRow (fun x=>bump (echoHi a n+2) (echoRename a n x))) := by
  unfold echoShift echoed
  rw [bumped_drop]
  simp only [map_dropLast,List.map_map,triple_drop pos]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,mapRow,List.map_map]
  rfl

theorem old_word_names {u v a n : ℕ} (uv : u<v) (va : v+1<a) (positive : 0<n) :
    ∀ r∈(echoShift u v a n).dropLast.dropLast,∀ z∈r.1,
      z≤secondHi a n ∧ (z<echoLo a n ∨ z=echoLo a n ∨ z=echoHi a n ∨ echoHi a n+1≤z) := by
  intro r hr z hz
  rw [shift_cut positive] at hr
  obtain ⟨r₁,h₁,rfl⟩ := List.mem_map.mp hr
  obtain ⟨r₂,h₂,rfl⟩ := List.mem_map.mp h₁
  obtain ⟨r₃,h₃,rfl⟩ := List.mem_map.mp h₂
  obtain ⟨row,src,rfl⟩ := List.mem_map.mp h₃
  obtain ⟨x₁,k₁,rfl⟩ := List.mem_map.mp hz
  obtain ⟨x₂,k₂,rfl⟩ := List.mem_map.mp k₁
  obtain ⟨x₃,k₃,rfl⟩ := List.mem_map.mp k₂
  obtain ⟨x,k₀,rfl⟩ := List.mem_map.mp k₃
  have bound := repeatWord_bound (n-1) row src x k₀
  let H := echoLo a n
  let L := echoHi a n
  let J := a+3+3*n
  let t := nativeAt u v a x
  let w := bump J (relocate v a n t)
  have h₁ : t≤H-3 ∧ (t<v+1 ∨ t=v+1 ∨ t=a ∨ a+1≤t) := by
    dsimp [t,H,echoLo,nativeAt]
    split_ifs <;> omega
  have Hdef : H=a+2+3*n := rfl
  have Ldef : L=a+4+6*n := rfl
  have Jdef : J=a+3+3*n := rfl
  have Tdef : secondHi a n=L+1+3*n := rfl
  have h₂ : w≤L-2 ∧ (w<a+1 ∨ w=a+1 ∨ H≤w) := by
    have lim := h₁.1
    rcases h₁.2 with low|one|two|high
    · have h : w=t := by
        simp [w,bump,relocate,low,J,show ¬a+3+3*n<t by omega]
      rw [h]
      dsimp [L,echoHi]
      exact ⟨by omega,Or.inl (by omega)⟩
    · have h : w=a+1 := by simp [w,bump,relocate,one,J,show ¬a+3+3*n<a+1 by omega]
      rw [h]
      exact ⟨by dsimp [L,echoHi]; omega,Or.inr (Or.inl rfl)⟩
    · have h : w=H := by
        simp [w,bump,relocate,two,J,H,echoLo,show ¬a<v+1 by omega,show a≠v+1 by omega,
          show ¬(a+3+3*n<a+2+3*n) by omega]
      rw [h]
      exact ⟨by dsimp [L,H,echoHi,echoLo]; omega,Or.inr (Or.inr le_rfl)⟩
    · have value : relocate v a (n) t=J+t-(a+1) := by
        simp [relocate,J,show ¬t<v+1 by omega,show t≠v+1 by omega,show t≠a by omega]
      have eqw : w=bump J (J+t-(a+1)) := congrArg (bump J) value
      rw [eqw]
      unfold bump
      split_ifs <;> omega
  change bump (L+2) (echoRename a n w)≤secondHi a n ∧
    (bump (L+2) (echoRename a n w)<H ∨ bump (L+2) (echoRename a n w)=H ∨
      bump (L+2) (echoRename a n w)=L ∨ L+1≤bump (L+2) (echoRename a n w))
  have lim := h₂.1
  rcases h₂.2 with low|eq|high
  · have h : bump (L+2) (echoRename a n w)=w := by
      simp [bump,echoRename,low,show ¬L+2<w by omega]
    rw [h]
    change w≤secondHi a n ∧ (w<H ∨ w=H ∨ w=L ∨ L+1≤w)
    exact ⟨by omega, Or.inl (by omega)⟩
  · rw [eq]
    have h : bump (L+2) (echoRename a n (a+1))=H := by
      simp [bump,echoRename,H,show ¬L+2<echoLo a n by dsimp [L,echoLo,echoHi]; omega]
    rw [h]
    change H≤secondHi a n ∧ (H<H ∨ H=H ∨ H=L ∨ L+1≤H)
    exact ⟨by omega, Or.inr (Or.inl rfl)⟩
  · have h : echoRename a n w=L+w-H := by
      unfold echoRename
      rw [if_neg (by dsimp [H,echoLo] at high; omega),
        if_neg (by dsimp [H,echoLo] at high; omega)]
    rw [h]
    change bump (L+2) (L+w-H)≤secondHi a n ∧
      (_<H ∨ _=H ∨ _=L ∨ L+1≤bump (L+2) (L+w-H))
    unfold bump
    split_ifs <;> omega

theorem second_names {u v : ℕ} (F : XFrame u v 0) {n : ℕ} (positive : 0<n) :
    ∀ r∈secondSource u v F.owner n,∀ z∈r.1,
      z≤secondHi F.owner n ∧
        (z<echoLo F.owner n ∨ z=echoLo F.owner n ∨ z=echoHi F.owner n ∨ echoHi F.owner n+1≤z) := by
  intro r hr z hz
  have uv := F.head_order
  have va := F.owner_lo
  simp only [secondSource,List.mem_append,List.mem_singleton] at hr
  rcases hr with (rfl|promoted)|word
  · simp [firstRow,WideWarmRibbon.X_head] at hz
    unfold secondHi echoLo echoHi at *
    omega
  · simp only [echoPromoted,List.mem_cons,List.not_mem_nil,or_false] at promoted
    rcases promoted with rfl|rfl
    all_goals simp at hz; unfold secondHi echoLo echoHi at *; omega
  · exact old_word_names uv va positive r word z hz

theorem second_entry {a n x : ℕ} (upper : x≤secondHi a n)
    (allowed : x<echoLo a n ∨ x=echoLo a n ∨ x=echoHi a n ∨ echoHi a n+1≤x) :
    apEntry (secondRequest a n).1 2 x=some (secondRename a n x) := by
  rcases allowed with lo|atH|atL|ge
  · simp [apEntry,secondRequest,fromEnd,secondRename,not_lt.mpr upper,lo]
  · subst x
    simp [secondRequest,apEntry,fromEnd,secondRename,
      show ¬secondHi a n<echoLo a n by unfold secondHi echoHi echoLo; omega,
      show echoLo a n<echoHi a n+1 by unfold echoHi echoLo; omega]
  · subst x
    simp [secondRequest,apEntry,fromEnd,secondRename,List.idxOf_cons,
      show ¬secondHi a n<echoHi a n by unfold secondHi; omega,
      show ¬echoHi a n<echoLo a n by unfold echoHi echoLo; omega,
      show echoHi a n≠echoLo a n by unfold echoHi echoLo; omega,
      show echoLo a n≠echoHi a n by unfold echoHi echoLo; omega]
  · simp [secondRequest,apEntry,fromEnd,secondRename,not_lt.mpr upper,not_lt.mpr ge,
      show ¬x<echoLo a n by unfold echoLo echoHi at *; omega,
      show x≠echoLo a n by unfold echoLo echoHi at *; omega,
      show x≠echoHi a n by omega]

def secondImage {u v : ℕ} (F : XFrame u v 0) (n : ℕ) : Pat :=
  (secondSource u v F.owner n).map (mapRow (secondRename F.owner n))

theorem second_copied {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (positive : 0<n) :
    copied (echoOut F n)=some ((echoOut F n).dropLast++secondImage F n) := by
  let a := F.owner
  obtain ⟨U,D,addr,haveSource⟩ := second_present F form positive
  have shaped : echoOut F n=(echoOut F n).dropLast++[secondRequest a n] := by
    unfold echoOut
    change ((corrected F n).dropLast++echoFront u v a n++echoPromoted u v a n++echoShift u v a n)=
      ((corrected F n).dropLast++echoFront u v a n++echoPromoted u v a n++echoShift u v a n).dropLast++
        [secondRequest a n]
    conv_lhs => rw [echoShift_snoc F.head_order F.owner_lo positive]
    conv_rhs => rw [echoShift_snoc F.head_order F.owner_lo positive]
    rw [←List.append_assoc,List.dropLast_concat]
  have wide : 2+2≤(secondRequest a n).1.length := by simp [secondRequest]
  have low : U.length+1=fromEnd (secondRequest a n).1 (2+2) := addr
  have count : (secondSource u v a n).length=
      fromEnd (secondRequest a n).1 (2+1)-fromEnd (secondRequest a n).1 (2+2) :=
    second_span F positive
  have large : U.length+(secondSource u v a n).length+D.length≠1 := by
    change U.length+1=echoHi a n+1 at addr
    unfold echoHi at addr
    omega
  have looked : optMap (fun r : Row×ℕ=>(ap r.1 (secondRequest a n).1 2).map (fun s=>(s,r.2)))
      (secondSource u v a n)=some (secondImage F n) := by
    apply optMap_eq_map
    intro r hr
    have opts (x : ℕ) (hx : x∈r.1) := second_names F positive r hr x hx
    have e : ap r.1 (secondRequest a n).1 2=some (r.1.map (secondRename a n)) := by
      unfold ap
      rw [if_neg (by simp [secondRequest,fromEnd,echoHi])]
      exact optMap_eq_map (fun x hx=>second_entry (opts x hx).1 (opts x hx).2)
    rw [e]
    rfl
  have raw : copied (U++secondSource u v a n++D++[secondRequest a n])=
      some (U++secondSource u v a n++D++secondImage F n) :=
    copied_block wide low count large looked
  have e : echoOut F n=U++secondSource u v a n++D++[secondRequest a n] := shaped.trans
    (congrArg (·++[secondRequest a n]) haveSource)
  rw [e,raw,List.dropLast_concat]

end LogicUnity.CrossRepo.WideNativeSecondCopy

#print axioms LogicUnity.CrossRepo.WideNativeSecondCopy.second_copied
