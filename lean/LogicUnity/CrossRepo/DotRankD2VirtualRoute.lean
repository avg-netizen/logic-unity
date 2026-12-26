import LogicUnity.CrossRepo.DotRankD2OuterFourthRoute

/-! Relative virtual-header stages. The copy at their cap and at
their even face is a one-row, arbitrary-donor read, not an
enumeration of the concrete prefix19. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawCompletionPrefix RawReplicaSweep RawPersistentPrefix RawSpineCompletion
open LogicUnity.Lanes.AstraA
open Packets Band

def virtualFace (c i : ℕ) : Row×ℕ := ([c,i,i+1,i+2,i+3,i+4],3)
def virtualCap (c i : ℕ) : Row×ℕ := ([c,i,i+1,i+2,i+3,i+4,i+5],3)
def virtualMovedFace (c i : ℕ) : Row×ℕ := ([c,i,i+1,i+3,i+4,i+5],3)

def capMove (c i : ℕ) (x : ℕ) : ℕ :=
  if x<c then x else if x=c then i+2 else if x=i then i+3 else x+3

def faceMove (c i : ℕ) (x : ℕ) : ℕ :=
  if x<c then x else if x=c then i+3 else x+4

theorem virtualStage (c i : ℕ) :
    Stages.block [c,i,i+1] (i+2) (i+3) 1 0=[virtualFace c i,virtualCap c i] := by
  simp [Stages.block,Stages.evens,Stages.face,Stages.cap,Stages.pairs,virtualFace,virtualCap,
    List.range'_succ,Nat.add_assoc]

theorem cap_entry {c i x : ℕ} (ci : c< i) (bound : x≤ i+2)
    (fit : x<c ∨ x=c ∨ x=i ∨ i+1≤x) :
    apEntry (virtualCap c i).1 3 x=some (capMove c i x) := by
  change (if i+2<x then none else if x<c then some x else
    if x< i+1 then (if x∈[c,i,i+1,i+2,i+3,i+4,i+5] then
       some ([c,i,i+1,i+2,i+3,i+4,i+5].getD
        ([c,i,i+1,i+2,i+3,i+4,i+5].idxOf x+3) 0) else none)
    else some (i+4+x-(i+1)))=_
  rw [if_neg (by omega)]
  rcases fit with lo|eq|eq|hi
  · simp [lo,capMove]
  · subst x
    simp [capMove,show ¬ c<c by omega,show c< i+1 by omega]
  · subst x
    simp [capMove,show ¬ i<c by omega,show i≠c by omega,show c≠i by omega,show i< i+1 by omega]
  · rw [if_neg (by omega),if_neg (by omega)]
    simp [capMove,show ¬ x<c by omega,show x≠c by omega,show x≠i by omega]
    omega

theorem face_entry {c i x : ℕ} (ci : c< i) (bound : x≤ i+1)
    (fit : x<c ∨ x=c ∨ i≤x) :
    apEntry (virtualMovedFace c i).1 3 x=some (faceMove c i x) := by
  change (if i+1<x then none else if x<c then some x else
    if x< i then (if x∈[c,i,i+1,i+3,i+4,i+5] then
       some ([c,i,i+1,i+3,i+4,i+5].getD
        ([c,i,i+1,i+3,i+4,i+5].idxOf x+3) 0) else none)
    else some (i+4+x-i))=_
  rw [if_neg (by omega)]
  rcases fit with lo|rfl|hi
  · simp [lo,faceMove]
  · simp [faceMove,ci]
  · rw [if_neg (by omega),if_neg (by omega)]
    simp [faceMove,show ¬ x<c by omega,show x≠c by omega]
    omega

/-- Read an even donor at any single-row span. Its map may carry
arbitrary other names; no completion is invoked on the donor. -/
theorem single_even_read {H mid : Pat} {r t : Row×ℕ} {g : ℕ→ℕ}
    (lo:H.length+1=cutLo t) (hi:cutHi t=cutLo t+1)
    (even:suitable r.1=false) (map:ap r.1 t.1 t.2=some (r.1.map g))
    (size:2≤(H++[r]++mid).length)
    (kindM:kind (H++[r]++mid++[t])=.M)
    (v:Valid (H++[r]++mid++[t])) (s:Stable (H++[r]++mid)) :
    Raw.case (H++[r]++mid++[t])=.M ∧
      M (H++[r]++mid++[t])=some (H++[r]++mid++[mapRow g r]) := by
  let Z:=H++[r]++mid
  have v' : Valid (Z++[t]) := v
  have row := rowAt_last v'
  have len : 2<(Z++[t]).length := by change 2≤Z.length at size; simp;omega
  have cp : copied (Z++[t])=some (Z++[mapRow g r]) := by
    obtain ⟨w,j⟩:=t
    apply copied_block (pre:=H) (blk:=[r]) (mid:=mid)
    · exact row.step_fits
    · exact lo
    · simp only [List.length_singleton]
      change 1=cutHi (w,j)-cutLo (w,j)
      omega
    · change H.length+[r].length+mid.length≠1
      simp only [List.length_singleton]
      change H.length+1+mid.length≠1
      simp only [Z,List.length_append,List.length_singleton] at len
      omega
    · simp [optMap,map,mapRow]
  have ca:Raw.case (Z++[t])=.M:=by
    unfold Raw.case
    rw [if_neg (by omega),cp,if_neg (by simp)]
    exact kindM
  refine ⟨ca,?_⟩
  rw [M_attach v' s cp]
  have su:suitable (mapRow g r).1=false:=by simpa [suitable,mapRow] using even
  simp [Packets.attach,su,Packets.faces,later_zero,Z,List.append_assoc]

#print axioms virtualStage
#print axioms cap_entry
#print axioms face_entry
#print axioms single_even_read
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
