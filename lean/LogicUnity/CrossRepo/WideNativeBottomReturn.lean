import LogicUnity.CrossRepo.WideNativeBottomCopy

/-! The bottom copy exposes a single short head request.
It visits the new first row of the retained ribbon, then
follows the original head history to a genuine limit. -/
namespace LogicUnity.CrossRepo.WideNativeBottomReturn

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeBottomCopy WideNativeBottomSource WideNativeAlternating
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeEchoSource WideNativeTransferReplay WideXDrain
open LogicUnity.CrossRepo.WideHeadHistory WideHeadCompletion WideCompletionWord
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmExit WideWarmSweep WideWarmRun WideNormalizationTrace
open LogicUnity.CrossRepo.WideArchive (Slice)

def restPrefix (P : Pat) (u v p H a c : ℕ) : Pat := P++evens [u,v,v+1] [p,H] a c

def limit (P : Pat) (u v p H a c k : ℕ) : Pat :=
  (restPrefix P u v p H a c++bareWarm a c (c+2) (c+3) k)++
    [nodeRow (c+3) (endAddress c k)]

theorem older_retained {u v : ℕ} (F : XFrame u v 0) {k : ℕ}
    (form : F.window=bodyAt u v F.owner (k+1)) : F.older<+:preRows F (k+1) := by
  unfold preRows
  rw [echo_shape F form (show 0<k+1 by omega),List.dropLast_concat]
  exact ((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)

theorem first_ribbon {P : Pat} {u v p H a c : ℕ} (position : P.length+1=c) :
    (⟨c,[firstRow u v a c]⟩ : Slice).Present (restPrefix P u v p H a c) := by
  refine ⟨P,[evenHead [u,v,v+1] [p,H] a c 1,evenHead [u,v,v+1] [p,H] a c 2],position,?_⟩
  simp [restPrefix,evens,evenHead,firstRow,X_head,List.range_succ,List.range']

theorem returned {u v : ℕ} (F : XFrame u v 0) {k : ℕ}
    (form : F.window=bodyAt u v F.owner (k+1))
    (e : Bool) (P : Pat) (a c : ℕ)
    (early : e=false → a=echoHi F.owner (k+1)+1)
    (late : e=true → echoHi F.owner (k+1)+1<a)
    (len : P.length+1=c) (ac : a<c) (st : Stable P) (keep : preRows F (k+1)<+:P) :
    let B := limit P u v (F.owner+1) (echoLo F.owner (k+1)) a c k
    Replay (F.headDepth+3) (bottom (site F form) e P a c) B ∧
      case B=.limit ∧ Stable B.dropLast := by
  let p := F.owner+1
  let H := echoLo F.owner (k+1)
  let L := echoHi F.owner (k+1)
  let J := c+3
  let E := endAddress c k
  let Q := restPrefix P u v p H a c
  let R := bareWarm a c (c+2) J k
  let A := Q++R
  let B := limit P u v p H a c k
  have old : F.older<+:A := (older_retained F form).trans (keep.trans ((List.prefix_append ..).trans (List.prefix_append ..)))
  change F.older<+:A at old
  have hist := F.history.extend old
  have baseA := F.base_in_older.trans old
  have big : A.length≠1 := by have b := baseA.length_le; simp [base] at b; omega
  have va : v+2<a := by
    have low := F.owner_lo
    have Hdef : H=F.owner+2+3*(k+1) := rfl
    have Ldef : L=F.owner+4+6*(k+1) := rfl
    have late' : L+1≤a := by cases e; exact (early rfl).ge; exact (late rfl).le
    omega
  obtain ⟨move,sA⟩ := bottom_copy F form e P a c early late len ac st keep
  change Replay 1 _ (A++[firstRow a c J E]) at move
  change Stable A at sA
  have first : (⟨c,[firstRow u v a c]⟩ : Slice).Present A :=
    (first_ribbon len).extend (List.prefix_append ..)
  have copy : copied (A++[firstRow a c J E])=some (A++[firstRow u v J E]) := by
    exact one_copy (i:=c) rfl rfl (by decide : 5≤6) big first
      (first_peel F.head_order va ac) rfl
  have peel := step_from_copy big sA copy (by simp [firstRow,X_head,suitable])
    (by simp [firstRow,X_head,show a≠0 by omega]) (by simp [firstRow,X_head])
  have final := hist.first_return J E (by dsimp [J]; omega) big sA
  have steps := (move.append peel).append final
  have lim : case B=.limit := by
    obtain ⟨D,eq⟩ := baseA
    change case (A++[nodeRow J E])=.limit
    rw [←eq,case_node]
    simp [J]
  change Replay (F.headDepth+3) _ B ∧ case B=.limit ∧ Stable B.dropLast
  refine ⟨?_,lim,?_⟩
  · rw [show F.headDepth+3=1+1+(F.headDepth+1) by omega]
    exact steps
  · change Stable (A++[nodeRow J E]).dropLast
    simpa only [List.dropLast_concat] using sA

theorem native_warm_limit {u v : ℕ} (F : XFrame u v 0) {r : ℕ}
    (form : F.window=bodyAt u v F.owner (2*r+1)) :
    ∃ P a c, let B := limit P u v (F.owner+1) (echoLo F.owner (2*r+1)) a c (2*r)
      Replay (7*r+F.headDepth+6) F.prefixRows B ∧
      case B=.limit ∧ Stable B.dropLast ∧ P.length+1=c ∧ a<c ∧
      preRows F (2*r+1)<+:P ∧ Stable P ∧ v+2<a ∧ echoHi F.owner (2*r+1)+1≤a := by
  obtain ⟨e,P,a,c,h,st,len,ac,keep,replay⟩ := site_sweep F form
  have early : e=false → a=echoHi F.owner (2*r+1)+1 := h.1
  have late : e=true → echoHi F.owner (2*r+1)+1<a := h.2
  obtain ⟨finish,cl,stable⟩ := returned F form e P a c early late len ac st keep
  have all := replay.append finish
  rw [show 7*r+3+(F.headDepth+3)=7*r+F.headDepth+6 by omega] at all
  have large : echoHi F.owner (2*r+1)+1≤a := by
    cases e
    · exact (early rfl).ge
    · exact (late rfl).le
  have low : v+2<a := by
    have old := F.owner_lo
    have high := large
    unfold echoHi at high
    omega
  exact ⟨P,a,c,all,cl,stable,len,ac,keep,st,low,large⟩

end LogicUnity.CrossRepo.WideNativeBottomReturn

#print axioms LogicUnity.CrossRepo.WideNativeBottomReturn.returned
#print axioms LogicUnity.CrossRepo.WideNativeBottomReturn.native_warm_limit
