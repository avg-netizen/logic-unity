import LogicUnity.CrossRepo.WideNativePortBottomSource
import LogicUnity.CrossRepo.WideWarmPortSweep
import LogicUnity.CrossRepo.WideNativeBottomCopy

/-! Both bottom parities read the literal port-parametric
source. The result has a fresh adjacent head and a retained
request at the old separated port, rather than a rank claim. -/
namespace LogicUnity.CrossRepo.WideNativePortBottomCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeThirdTransfer (Frame)
open LogicUnity.CrossRepo.WideNativeMovedRun (preRows site)
open LogicUnity.CrossRepo.WideNativePortBottomSource
open LogicUnity.CrossRepo.WideNativeBottomSource (bareWarm bareWarm_only_odd)
open LogicUnity.CrossRepo.WideNativeBottomCopy (spine endAddress)
open LogicUnity.CrossRepo.WideNativeEchoSource (echoLo echoHi)
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmExit WideWarmPortRun WideWarmPortTall WideWarmPortSweep
open LogicUnity.CrossRepo.WideHeadCompletion WideWarmPortEven WideNormalizationTrace WideCompletionWord
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.WideCompletionRibbon (ranges_map)
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)

theorem address_cuts (u v q₀ p H L a c : ℕ) (e : Bool) (early : e=false → a=L+1) :
    let w := spine p H L e
    let t := tall u v q₀ w a c (parityPad e)
    fromEnd t (step w+2)=H ∧ fromEnd t (step w+1)=L+1 ∧ fromEnd t 2=c+3 := by
  cases e with
  | false =>
    dsimp only
    rw [early rfl]
    obtain ⟨lo,hi⟩ := odd_read_cuts u v q₀ [p] H (L+1) c
    exact ⟨lo,hi,by
      simpa [spine,parityPad,step] using at_own u v q₀ [p,H] (L+1) c 0 (by decide)⟩
  | true =>
    obtain ⟨lo,hi⟩ := even_read_cuts u v q₀ [p] H (L+1) a c
    exact ⟨lo,hi,by
      simpa [spine,parityPad,step] using at_own u v q₀ [p,H,L+1] a c 1 (by decide)⟩

theorem address_order {u v q₀ p H L a c : ℕ} (e : Bool) (uv : u<v) (vq : v<q₀) (vp : q₀<p)
    (pH : p<H) (HL : H<L) (early : e=false → a=L+1) (late : e=true → L+1<a)
    (ac : a<c) : (tall u v q₀ (spine p H L e) a c (parityPad e)).Pairwise (·<·) := by
  have aL : L+1≤a := by cases e; exact (early rfl).ge; exact (late rfl).le
  apply tall_ordered uv vq _ _ _ (by omega) ac
  · cases e <;> simp [spine,pH,show p<L+1 by omega,show H<L+1 by omega]
  · intro z hz
    cases e <;> simp [spine] at hz <;> omega
  · intro z hz
    cases e
    · simp [spine] at hz; omega
    · simp [spine] at hz
      have := late rfl
      omega

theorem address_images {u v q₀ p H L a c : ℕ} (e : Bool)
    (ord : (tall u v q₀ (spine p H L e) a c (parityPad e)).Pairwise (·<·)) :
    let f := relocate u v q₀ (spine p H L e) a c (parityPad e)
    f u=a ∧ f v=c ∧ f q₀=c+1 ∧ f p=c+2 := by
  have small : parityPad e≤1 := by cases e <;> decide
  have before : ∀ i≤3,i<step (spine p H L e)-1-parityPad e := by
    intro i h
    cases e <;> simp [step,spine,parityPad] <;> omega
  have hh (i : ℕ) (hi : i≤3) :
      (head u v q₀ (spine p H L e)).getD i 0=([u,v,q₀,p] : Row).getD i 0 := by
    cases e <;> interval_cases i <;> rfl
  have x (i : ℕ) (hi : i≤3) := (hh i hi) ▸ relocate_head_at small ord (before i hi)
  have x0 := x 0 (by decide)
  have x1 := x 1 (by decide)
  have x2 := x 2 (by decide)
  have x3 := x 3 (by decide)
  change relocate u v q₀ (spine p H L e) a c (parityPad e) u=a at x0
  change relocate u v q₀ (spine p H L e) a c (parityPad e) v=c+1-1 at x1
  change relocate u v q₀ (spine p H L e) a c (parityPad e) q₀=c+2-1 at x2
  change relocate u v q₀ (spine p H L e) a c (parityPad e) p=c+3-1 at x3
  exact ⟨x0,by omega,by omega,by omega⟩

theorem map_bareWarm {u v q₀ p H a c J k : ℕ} {f : ℕ→ℕ}
    (fu : f u=a) (fv : f v=c) (f1 : f q₀=c+1) (fp : f p=c+2)
    (aff : ∀ i, f (H+i)=J+i) :
    (bareWarm3 u v q₀ p H k).map (mapRow f)=bareWarm a c (c+2) J k := by
  have fH : f H=J := by simpa only [Nat.add_zero] using aff 0
  unfold bareWarm3 bareWarm
  simp only [List.map_append,List.map_singleton]
  rw [ribbonHead_map (c':=J+1) (fun i _=>by simpa only [Nat.add_assoc] using aff (1+i))]
  rw [tape_head_map (j':=J+3) (fun i _=>by simpa only [Nat.add_assoc] using aff (3+i))]
  rw [pair_head_map (j':=J+3+3*k) (fun i _=>by simpa only [Nat.add_assoc] using aff (3+3*k+i))]
  simp only [X_head,mapRow,List.map_cons,List.map_nil,fu,fv,f1,fp,fH,aff]

theorem prior_even_pred (P D : Pat) (u v q₀ p H a c : ℕ) (len : P.length+1=c) :
    completionPredecessor ((P++evens [u,v,q₀] [p,H] a c)++D) (c+2)=c+1 := by
  unfold completionPredecessor
  rw [List.append_assoc P,List.getD_append_right _ _ _ _ (by omega),
    show c+2-1-P.length=2 by omega]
  simp [evens,evenHead,fromEnd,List.range_succ,List.range']

theorem mapped_local (P : Pat) (u v q₀ p H a c k : ℕ) (len : P.length+1=c) :
    let Q := P++evens [u,v,q₀] [p,H] a c
    let R := bareWarm a c (c+2) (c+3) k
    ∀ D : Pat,∀ r ∈ R,suitable r.1=true → Local ((Q++R)++D) r := by
  dsimp only
  intro D r hr fit
  obtain rfl := bareWarm_only_odd a c (c+2) (c+3) k r hr fit
  change (c+2≤c+1) ∨ (c+2-1<((P++evens [u,v,q₀] [p,H] a c)++_++_).length ∧
    completionPredecessor ((P++evens [u,v,q₀] [p,H] a c)++_++_) (c+2)≤c+1)
  rw [List.append_assoc (P++evens [u,v,q₀] [p,H] a c),prior_even_pred _ _ _ _ _ _ _ _ _ len]
  simp only [List.length_append,evens_length,List.length_cons,List.length_nil]
  omega

theorem bottom_copy (F : Frame) (k : ℕ)
    (e : Bool) (P : Pat) (a c : ℕ)
    (early : e=false → a=echoHi F.owner (k+1)+1)
    (late : e=true → echoHi F.owner (k+1)+1<a)
    (len : P.length+1=c) (ac : a<c) (st : Stable P) (keep : (preRows F (k+1))<+:P) :
    let Q := P++evens [F.u,F.v,F.w] [F.owner+1,echoLo F.owner (k+1)] a c
    let R := bareWarm a c (c+2) (c+3) k
    Replay 1 (bottom (site F k) e P a c)
      ((Q++R)++[firstRow a c (c+3) (endAddress c k)]) ∧ Stable (Q++R) := by
  let p := F.owner+1
  let H := echoLo F.owner (k+1)
  let L := echoHi F.owner (k+1)
  let w := spine p H L e
  let pad := parityPad e
  let f := relocate F.u F.v F.w w a c pad
  let Q := P++evens [F.u,F.v,F.w] [p,H] a c
  let R := bareWarm a c (c+2) (c+3) k
  have uv := F.uv
  have vq := F.vw
  have va := F.wa
  have pH : p<H := by unfold p H echoLo; omega
  have HL : H<L := by unfold H L echoLo echoHi; omega
  have small : pad≤1 := by cases e <;> decide
  have ord := address_order e uv vq (show F.w<p by dsimp [p]; omega) pH HL early late ac
  obtain ⟨lo,hi,own⟩ := address_cuts F.u F.v F.w p H L a c e early
  obtain ⟨fu,fv,f1,fp⟩ := address_images e ord
  change f F.u=a at fu
  change f F.v=c at fv
  change f F.w=c+1 at f1
  change f p=c+2 at fp
  have affine (i : ℕ) : f (H+i)=c+3+i := by
    unfold f relocate
    dsimp only
    rw [if_neg (by omega),lo,if_neg (by omega),own]
    omega
  have fH : f H=c+3 := by simpa only [Nat.add_zero] using affine 0
  have eqL : L=H+(3*k+5) := by unfold L H echoLo echoHi; omega
  have fL : f L=endAddress c k := by rw [eqL,affine,endAddress]; omega
  have fL1 : f (L+1)=endAddress c k+1 := by
    rw [show L+1=H+(3*k+6) by omega,affine,endAddress]; omega
  have image : (source F k).rows.map (mapRow f)=R++[firstRow a c (c+3) (endAddress c k)] := by
    change (bareWarm3 F.u F.v F.w p H k++[firstRow3 F.u F.v F.w H L]).map (mapRow f)=_
    rw [List.map_append,map_bareWarm fu fv f1 fp affine,List.map_singleton]
    simp only [R,firstRow3,firstRow,X_head,mapRow,List.map_cons,List.map_nil,fu,fv,f1,fH,fL,fL1]
  have src : (source F k).Present Q := (source_present F k).extend (keep.trans (List.prefix_append ..))
  have large : Q.length≠1 := by
    simp [Q,evens_length]
  have bounds : ∀ r∈(source F k).rows,∀ x∈r.1,
      x≤(source F k).stop ∧ (F.u≤x → x<(source F k).start → x∈tall F.u F.v F.w w a c pad) := by
    intro r hr x hx
    have h := source_entries F k r hr x hx
    refine ⟨h.1,fun _ low=>?_⟩
    change x<H at low
    have opts : x=F.u ∨ x=F.v ∨ x=F.w ∨ x=p := h.2.2 low
    rcases opts with rfl|rfl|rfl|rfl <;> simp [tall,head,w,spine]
  have sQ : Stable Q := stable_even_suffix st (evens_unsuitable _ _ _ _ rfl)
  have loc : ∀ r∈(source F k).rows.map (mapRow f),suitable r.1=true →
      Local (Q++(source F k).rows.map (mapRow f)) r := by
    rw [image]
    intro r hr fit
    rcases List.mem_append.mp hr with inR|last
    · rw [←List.append_assoc]
      exact mapped_local P F.u F.v F.w p H a c k len _ r inR fit
    · obtain rfl := List.mem_singleton.mp last
      simp [firstRow,X_head,suitable] at fit
  have mv := tall_slice_M Q (source F k) F.u F.v F.w w a c pad small ord src lo.symm
    ((source_stop F k).trans hi.symm) large bounds sQ loc
  have cp := tall_slice_copied Q (source F k) F.u F.v F.w w a c pad small ord src lo.symm
    ((source_stop F k).trans hi.symm) large bounds
  have length : (tall F.u F.v F.w w a c pad).length≠6 ∧ (tall F.u F.v F.w w a c pad).length≠5 := by
    cases e <;> simp [tall_length,step,w,spine,pad,parityPad]
  have dispatch := case_of_copy large cp
    (by intro h; exact length.1 h.2.1) (by exact length.2)
  have shape : bottom (site F k) e P a c=Q++[tallRequest F.u F.v F.w w a c pad] := by
    simp [bottom,bottomSpine,site,Q,spine,w,pad,p,H,L,List.append_assoc]
  rw [image,←List.append_assoc] at mv
  refine ⟨shape.symm ▸ Replay.transient dispatch mv (.done _),?_⟩
  exact stable_append_local sQ (by simpa only [List.append_nil] using mapped_local P F.u F.v F.w p H a c k len [])

end LogicUnity.CrossRepo.WideNativePortBottomCopy

#print axioms LogicUnity.CrossRepo.WideNativePortBottomCopy.bottom_copy
