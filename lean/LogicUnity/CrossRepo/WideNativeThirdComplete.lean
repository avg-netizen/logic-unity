import LogicUnity.CrossRepo.WideNativeThirdTransfer
import LogicUnity.CrossRepo.WideNativeRequest

/-! The open carrier has the predecessor chain
new root -> the moved port -> the old second head.
Thus its transfer completion inserts exactly the
moved port, even when this address is far from v+1. -/
namespace LogicUnity.CrossRepo.WideNativeThirdComplete

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeThirdTransfer WideNativeThirdPort WideNativeArchiveCarrier
open LogicUnity.CrossRepo.WideNativeTransferComplete (lifted)
open LogicUnity.CrossRepo.WideNativeTransferReplay
open LogicUnity.CrossRepo.WideNativeTransfer (relocate)
open LogicUnity.CrossRepo.WideCompletionWord WideNormalizationTrace WideWarmExit
open LogicUnity.CrossRepo.WideNativeRequest (one_pred)
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)
open LogicUnity.CrossRepo.WideAlternatingSeam (predecessor_append)
open LogicUnity.CrossRepo.WideArchive (Slice)

def rest (F : Frame) (n : ℕ) : Pat :=
  ((repeatWord n).map (mapRow (at3 F.u F.v F.w F.owner))).map (mapRow (f F n))

def paired (F : Frame) (n : ℕ) : Pat :=
  [([F.u,F.v,F.w,F.owner+1,F.owner+3+3*n,F.owner+4+3*n],3),
   ([F.u,F.v,F.w,F.owner+1,F.owner+3+3*n,F.owner+4+3*n,F.owner+5+3*n],3)]

def out (F : Frame) (n : ℕ) : Pat :=
  (cut F n++paired F n)++(rest F n).map (mapRow (bump (F.owner+3+3*n)))

theorem translated_eq (F : Frame) (n : ℕ) :
    translated F n=[lifted F.u F.v F.owner n]++rest F n := by
  have w0 : 0<F.w := by have := F.vw; omega
  have w1 : F.w-1+1=F.w := by omega
  have uu : f F n F.u=F.u := by
    have h := F.uv
    have g := F.vw
    simp [f,relocate,w1,show F.u<F.w by omega]
  have vv : f F n F.v=F.v := by simp [f,relocate,w1,F.vw]
  have ww : f F n F.w=F.owner+1 := by simp [f,relocate,w1]
  have next1 (j : ℕ) : f F n (F.owner+1+j)=F.owner+3+3*n+j := by
    have e := F.wa
    simp [f,relocate,w1,show ¬F.owner+1+j<F.w by omega,show F.owner+1+j≠F.w by omega,
      show F.owner+1+j≠F.owner by omega]
    omega
  have e0 : at3 F.u F.v F.w F.owner 4=F.owner+1 := by simp [at3]
  have e1 : at3 F.u F.v F.w F.owner 5=F.owner+2 := by simp [at3]
  have n0 : f F n (F.owner+1)=F.owner+3+3*n := by simpa only [Nat.add_zero] using next1 0
  have n1 : f F n (F.owner+2)=F.owner+4+3*n := by
    rw [show F.owner+2=F.owner+1+1 by omega,next1]
    omega
  unfold translated src rest
  simp only [List.map_append,List.map_singleton,mapRow,nodeRow,show (0:ℕ)=0 by rfl,if_true,
    List.map_cons,List.map_nil,e0,e1]
  simp [at3,uu,vv,ww,n0,n1,lifted]

theorem rest_even (F : Frame) (n : ℕ) : ∀ r∈rest F n,suitable r.1=false := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  simpa only [mapRow,suitable,List.length_map] using repeatWord_even n t ht

theorem pred_port (F : Frame) (n : ℕ) (D : Pat) :
    completionPredecessor (cut F n++D) F.w=F.v := by
  have wa := F.wa
  have pre := F.addr
  have uv := F.uv
  have vw := F.vw
  unfold cut
  rw [List.append_assoc F.older,predecessor_append _ _ (by omega),F.pred]

theorem pred_root (F : Frame) (n : ℕ) (D : Pat) :
    completionPredecessor (cut F n++D) (F.owner+1)=F.w := by
  let r := mapRow (at3 F.u F.v F.w F.owner) (nodeRow 0 4)
  obtain ⟨L,R,addr,shape⟩ := present F n
  have eq : src F n=[r]++(repeatWord n).map (mapRow (at3 F.u F.v F.w F.owner)) := by
    simp [src,r]
  have single : (⟨F.owner+1,[r]⟩ : Slice).Present (cut F n++D) := by
    refine ⟨L,(repeatWord n).map (mapRow (at3 F.u F.v F.w F.owner))++R++D,addr,?_⟩
    change cut F n=L++src F n++R at shape
    rw [shape,eq]
    simp only [List.append_assoc]
  exact (one_pred single).trans (by rfl)

theorem transfer_fullcomp (F : Frame) (n : ℕ) :
    fullcomp (cut F n++translated F n) (F.owner+3+3*n)=out F n := by
  let i := F.owner+3+3*n
  let Q := cut F n
  let r := lifted F.u F.v F.owner n
  let D := rest F n
  let A := (Q++[r])++D
  have eq : cut F n++translated F n=A := by rw [translated_eq]; simp [A,Q,r,D,List.append_assoc]
  have addr : Q.length+1=i := cut_at F n
  have get : A[i-1]?=some r := by
    rw [show i-1=Q.length by omega]
    simp [A,List.append_assoc]
  have before : F.v<F.w := F.vw
  have order : F.w<F.owner := F.wa
  have pp : completionPredecessor A (F.owner+1)=F.w := by
    simpa only [A,Q,List.append_assoc] using pred_root F n ([r]++D)
  have wp : completionPredecessor A F.w=F.v := by
    simpa only [A,Q,List.append_assoc] using pred_port F n ([r]++D)
  have ch : chainXs A F.v (F.owner+1) (F.owner+1)=[F.owner+1,F.w,F.v] := by
    have first := chainXs_follow_gap A (fuel:=F.owner) (show F.v<F.owner+1 by omega) pp
    have next := chainXs_follow_gap A (fuel:=F.owner-1) before wp
    rw [show F.owner-1+1=F.owner by omega,chainXs_stop A (lo:=F.v) (x:=F.v) (Nat.lt_irrefl _)] at next
    rw [next] at first
    exact first
  rw [eq,fullcomp,get]
  change comp A i (((chainXs A F.v (F.owner+1) (F.owner+1)).drop 1).dropLast)=_
  rw [ch]
  change comp A i [F.w]=_
  simp only [comp,get,List.insertionSort]
  have take : A.take (i-1)=Q := by
    rw [←addr,Nat.add_sub_cancel]
    simp [A,List.append_assoc]
  have drop : A.drop i=D := by
    rw [←addr]
    simpa only [A,List.length_append,List.length_singleton] using
      (List.drop_left : ((Q++[r])++D).drop (Q++[r]).length=D)
  rw [take,drop]
  have e1 : F.owner+3+3*n+1=F.owner+4+3*n := by omega
  have e2 : F.owner+4+3*n+1=F.owner+5+3*n := by omega
  simp [out,paired,lifted,r,i,Q,D,List.range',mapRow,bump,List.append_assoc,e1,e2]

theorem transfer_M (F : Frame) (n : ℕ) : M (physical F n)=some (out F n) := by
  have cp := copied_port F n
  unfold M
  rw [cp,Option.map_some,replay_complete_suffix_agrees _ _ (cut_stable F n)]
  change some (replayCompleteSuffix (cut F n) (translated F n))=_
  have pos : newPositions (translated F n)=[0] := by
    rw [translated_eq]
    exact newPositions_one (by simp [lifted,suitable]) (rest_even F n)
  rw [replayCompleteSuffix,pos,List.foldl_cons,List.foldl_nil,Nat.add_zero,cut_at]
  exact congrArg some (transfer_fullcomp F n)

theorem transfer_step (F : Frame) (n : ℕ) : Replay 1 (physical F n) (out F n) := by
  have sz : (cut F n).length≠1 := by have := F.wa; have := cut_at F n; omega
  have cp := copied_port F n
  rw [physical_eq] at cp
  have ca := case_of_copy sz cp (by simp [tag]) (by simp [tag])
  rw [←physical_eq] at ca
  exact .transient ca (transfer_M F n) (.done _)

end LogicUnity.CrossRepo.WideNativeThirdComplete

#print axioms LogicUnity.CrossRepo.WideNativeThirdComplete.transfer_step
