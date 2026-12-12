import LogicUnity.CrossRepo.WideNativePortBottomCopy

/-! At the separated-port bottom, the first peel exposes a
genuine wide read of [v,w). No one-row head history is
substituted for this interval. -/
namespace LogicUnity.CrossRepo.WideNativePortBottomReturn

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeThirdTransfer (Frame physical)
open LogicUnity.CrossRepo.WideNativeThirdComplete (out)
open LogicUnity.CrossRepo.WideNativeMovedEchoSource (out_shape start)
open LogicUnity.CrossRepo.WideNativeMovedRun (preRows site carrier_alternate)
open LogicUnity.CrossRepo.WideNativePortBottomSource (firstRow3)
open LogicUnity.CrossRepo.WideNativePortBottomCopy (bottom_copy)
open LogicUnity.CrossRepo.WideNativeBottomCopy (endAddress)
open LogicUnity.CrossRepo.WideNativeBottomSource (bareWarm)
open LogicUnity.CrossRepo.WideNativeEchoSource (echoLo echoHi)
open LogicUnity.CrossRepo.WideWarmRibbon WideWarmExit WideWarmPortRun WideWarmPortSweep WideNormalizationTrace
open LogicUnity.CrossRepo.WideHeadHistory (first_access step_from_copy)
open LogicUnity.CrossRepo.WideHeadCompletion (evens_length)
open LogicUnity.CrossRepo.WideArchive (Slice)

def rest (F : Frame) (P : Pat) (a c k : ℕ) : Pat :=
  (P++evens [F.u,F.v,F.w] [F.owner+1,echoLo F.owner (k+1)] a c)++
    bareWarm a c (c+2) (c+3) k

def returned (F : Frame) (P : Pat) (a c k : ℕ) : Pat :=
  rest F P a c k++[firstRow3 F.u F.v F.w (c+3) (endAddress c k)]

theorem older_in_pre (F : Frame) {n : ℕ} (pos : 0<n) : F.older<+:preRows F n := by
  unfold preRows
  rw [out_shape F pos,List.dropLast_concat]
  unfold start
  rw [List.append_assoc F.older,List.append_assoc F.older]
  exact List.prefix_append ..

theorem first_seen (F : Frame) (P : Pat) (a c k : ℕ) (len : P.length+1=c) :
    (⟨c,[firstRow3 F.u F.v F.w a c]⟩ : Slice).Present (rest F P a c k) := by
  let w := [F.owner+1,echoLo F.owner (k+1)]
  refine ⟨P,[evenHead [F.u,F.v,F.w] w a c 1,evenHead [F.u,F.v,F.w] w a c 2]++
    bareWarm a c (c+2) (c+3) k,len,?_⟩
  simp [rest,w,evens,evenHead,firstRow3,List.range_succ,List.range',List.append_assoc]

theorem peel_map {u v w a c j e : ℕ} (uw : u<a) (vw : v<a) (ww : w<a) (ac : a<c) :
    ap (firstRow3 u v w a c).1 (firstRow a c j e).1 3=some (firstRow3 u v w j e).1 := by
  obtain ⟨fixed,hu,hv,h1⟩ := first_access (a:=j) (c:=e) ac
  rw [ap,if_neg (by simp [firstRow,X_head,fromEnd,show c≠0 by omega])]
  change optMap (apEntry (firstRow a c j e).1 3) [u,v,w,a,c,c+1]=some [u,v,w,j,e,e+1]
  simp only [optMap,fixed _ uw,fixed _ vw,fixed _ ww,hu,hv,h1]

theorem bottom_peel (F : Frame) (k : ℕ) (e : Bool) (P : Pat) (a c : ℕ)
    (anchor : AnchorBottom (site F k) e a) (st : Stable P)
    (len : P.length+1=c) (ac : a<c) (keep : preRows F (k+1)<+:P) :
    Replay 2 (bottom (site F k) e P a c) (returned F P a c k) ∧
      Stable (rest F P a c k) ∧ F.older<+:rest F P a c k := by
  let Q := rest F P a c k
  let j := c+3
  let i := endAddress c k
  have wide : F.w<a := by
    have wa := F.wa
    have ea : echoHi F.owner (k+1)+1≤a := by
      cases e
      · exact (anchor.1 rfl).ge
      · exact (anchor.2 rfl).le
    unfold echoHi at ea
    omega
  have early : e=false → a=echoHi F.owner (k+1)+1 := anchor.1
  have late : e=true → echoHi F.owner (k+1)+1<a := anchor.2
  obtain ⟨move,sQ⟩ := bottom_copy F k e P a c early late len ac st keep
  change Replay 1 _ (Q++[firstRow a c j i]) at move
  change Stable Q at sQ
  have big : Q.length≠1 := by simp [Q,rest,evens_length]; omega
  have cp : copied (Q++[firstRow a c j i])=
      some (Q++[firstRow3 F.u F.v F.w j i]) := by
    have uv := F.uv
    have vw := F.vw
    exact one_copy (i:=c) rfl rfl (by decide : 5≤6) big (first_seen F P a c k len)
      (peel_map (by omega) (by omega) wide ac) rfl
  have peel := step_from_copy big sQ cp (by simp [firstRow3,suitable])
    (by simp [firstRow,X_head,show a≠0 by omega]) (by simp [firstRow,X_head])
  refine ⟨move.append peel,sQ,?_⟩
  exact (older_in_pre F (show 0<k+1 by omega)).trans (keep.trans
    ((List.prefix_append ..).trans (List.prefix_append ..)))

theorem native_port_bottom_detailed (F : Frame) (r : ℕ) :
    ∃ P a c, Replay (7*r+5) (physical F (2*r+1)) (returned F P a c (2*r)) ∧
      Stable (rest F P a c (2*r)) ∧ F.older<+:rest F P a c (2*r) ∧
      P.length+1=c ∧ a<c ∧ preRows F (2*r+1)<+:P ∧ Stable P ∧ echoHi F.owner (2*r+1)+1≤a := by
  let S := site F (2*r)
  have order : S.spine.Pairwise (·<·) := by simp [S,site]
  have above : ∀ x∈S.spine,S.q<x := by
    intro x hx
    have h : x=F.owner+1 := List.mem_singleton.mp hx
    have wa := F.wa
    change F.w<x
    omega
  obtain ⟨e,P,a,c,anchor,st,len,ac,keep,back⟩ := even_sweep_to_bottom r S order above
  obtain ⟨peel,sQ,pref⟩ := bottom_peel F (2*r) e P a c anchor st len ac keep
  have first := carrier_alternate F (2*r)
  have steps := (first.append back).append peel
  rw [show 2*(2*r)+3+3*r+2=7*r+5 by omega] at steps
  refine ⟨P,a,c,steps,sQ,pref,len,ac,keep,st,?_⟩
  cases e
  · exact (anchor.1 rfl).ge
  · exact (anchor.2 rfl).le

theorem native_port_bottom (F : Frame) (r : ℕ) :
    ∃ P a c, Replay (7*r+5) (physical F (2*r+1)) (returned F P a c (2*r)) ∧
      Stable (rest F P a c (2*r)) ∧ F.older<+:rest F P a c (2*r) ∧
      P.length+1=c ∧ a<c ∧ preRows F (2*r+1)<+:P := by
  obtain ⟨P,a,c,run,stable,retained,len,gap,keep,_,_⟩ := native_port_bottom_detailed F r
  exact ⟨P,a,c,run,stable,retained,len,gap,keep⟩

end LogicUnity.CrossRepo.WideNativePortBottomReturn

#print axioms LogicUnity.CrossRepo.WideNativePortBottomReturn.native_port_bottom
