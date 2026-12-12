import LogicUnity.CrossRepo.WideNativeMovedSecond
import LogicUnity.CrossRepo.WideWarmPortRun

/-! The moved native echo enters the complete port-parametric
alternating controller. Every step in this corridor is unpaid. -/
namespace LogicUnity.CrossRepo.WideNativeMovedRun

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeThirdTransfer (Frame physical)
open LogicUnity.CrossRepo.WideNativeThirdComplete (out transfer_step)
open LogicUnity.CrossRepo.WideNativeMovedEcho
open LogicUnity.CrossRepo.WideNativeMovedSecondSource (next_form)
open LogicUnity.CrossRepo.WideNativeEchoSource (echoLo echoHi)
open LogicUnity.CrossRepo.WideNativeAlternating (echo_tape)
open LogicUnity.CrossRepo.WideWarmPortRun WideWarmPortMoves
open LogicUnity.CrossRepo.WideWarmRibbon WideNormalizationTrace
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.WideHeadEven (endY)
open LogicUnity.CrossRepo.WideAlternatingSeam (Y)

def preRows (F : Frame) (n : ℕ) : Pat :=
  (out F n).dropLast++[([F.u,F.v,F.w,echoLo F.owner n,echoHi F.owner n,echoHi F.owner n+1],3)]

theorem pre_length (F : Frame) (n : ℕ) : (preRows F n).length=echoHi F.owner n := by
  simp [preRows,out_length]
  have h : 0<echoHi F.owner n := by unfold echoHi; omega
  omega

def site (F : Frame) (k : ℕ) : HeadSite k where
  u := F.u
  v := F.v
  q := F.w
  head_increases := F.uv
  third_increases := F.vw
  preRows := preRows F (k+1)
  spine := [F.owner+1]
  spine_ne := by simp
  parent := echoLo F.owner (k+1)
  seam := echoHi F.owner (k+1)
  start := echoHi F.owner (k+1)+1
  start_at := by rw [pre_length]
  parent_large := by have := F.wa; unfold echoLo; omega
  parent_before := by unfold echoLo echoHi; omega
  seam_before := Nat.lt_succ_self _
  older := by intro a ha; have := List.mem_singleton.mp ha; unfold echoLo; omega
  small := by change F.owner+1<echoLo F.owner (k+1); unfold echoLo; omega
  stable := stable_even_suffix (cut_ready F (by omega)) (by simp [suitable])
  pred := lo_pred F (by omega) _

theorem echo_as_site (F : Frame) (k : ℕ) : next F (k+1)=(site F k).pattern := by
  let a := F.owner
  let n := k+1
  let H := echoLo a n
  let L := echoHi a n
  let r : Row×ℕ := ([F.u,F.v,F.w,H,L,L+1],3)
  have ribbon : WideNativeMovedEcho.front F n++promoted F n=
      [r]++ribbonHead [F.u,F.v,F.w] [a+1] H (L+1) := by
    simp [WideNativeMovedEcho.front,promoted,r,ribbonHead,evens,evenHead,oddHead,
      List.range_succ,List.range',a,H,L,Nat.add_assoc]
  have va : F.v+1<F.owner := by have := F.vw; have := F.wa; omega
  have last : endY [a+1] (L+1) k=L+5+3*k := by simp [endY]; omega
  rw [next_form,List.append_assoc (List.dropLast _),ribbon,echo_tape F.uv va]
  unfold HeadSite.pattern HeadSite.cut cutY readY
  change _ = (preRows F n++(ribbonHead [F.u,F.v,F.w] [a+1] H (L+1)++
    tape_head F.u F.v H L (L+1) (L+1+[a+1].length+2) k)++[
       X_head F.u F.v H (L+1) (L+1+[a+1].length+2+3*k)])++
    [Y H L (L+1) (endY [a+1] (L+1) k)]
  simp only [preRows,pair_head,List.length_cons,List.length_nil,last,List.append_assoc,Nat.zero_add]
  have d : L+1+1+2=L+4 := by omega
  have e : L+4+3*k+1=L+5+3*k := by omega
  rw [d,e]
  rfl

theorem alternate (F : Frame) (k : ℕ) :
    Replay (2*k+1) (next F (k+1)) ((site F k).final k) := by
  rw [echo_as_site]
  exact HeadSite.run k (site F k)

theorem carrier_alternate (F : Frame) (k : ℕ) :
    Replay (2*k+3) (physical F (k+1)) ((site F k).final k) := by
  have run := ((transfer_step F (k+1)).append (echo_step F (by omega))).append (alternate F k)
  rwa [show 1+1+(2*k+1)=2*k+3 by omega] at run

end LogicUnity.CrossRepo.WideNativeMovedRun

#print axioms LogicUnity.CrossRepo.WideNativeMovedRun.carrier_alternate
