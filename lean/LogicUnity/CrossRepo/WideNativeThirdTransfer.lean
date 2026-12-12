import LogicUnity.CrossRepo.WideNativeCarrierLink
import LogicUnity.CrossRepo.WideNativeTransferComplete

/-! The native transfer continues to work after the third
port has moved away from v+1. Its single nonempty completion
inserts that actual moved port. -/
namespace LogicUnity.CrossRepo.WideNativeThirdTransfer

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeThirdPort WideNativeArchiveCarrier WideNativeCarrierLink
open LogicUnity.CrossRepo.WideNativeTransfer WideNativeTransferComplete WideCompletionWord
open LogicUnity.CrossRepo.WideNativeCompanionSource (rootRow)
open LogicUnity.CrossRepo.WideNormalizationTrace WideWarmExit
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)
open LogicUnity.CrossRepo.WideAlternatingSeam (predecessor_append)
open LogicUnity.CrossRepo.WideArchive (Slice)

structure Frame where
  older : Pat
  u : ℕ
  v : ℕ
  w : ℕ
  owner : ℕ
  uv : u<v
  vw : v<w
  wa : w<owner
  addr : older.length+1=owner
  stable : Stable older
  pred : completionPredecessor older w=v

def front (F : Frame) (n : ℕ) : Pat :=
  ([nodeRow 0 3,nodeRow 0 4]++repeatWord n++[nodeRow 4 (5+3*n)]).map
    (mapRow (at3 F.u F.v F.w F.owner))

def tag (F : Frame) (n : ℕ) : Row×ℕ :=
  ([F.w,F.owner,F.owner+1,F.owner+2+3*n,F.owner+3+3*n,F.owner+4+3*n],2)

def cut (F : Frame) (n : ℕ) : Pat := F.older++front F n

def physical (F : Frame) (n : ℕ) : Pat := F.older++body3 F.u F.v F.w F.owner n

theorem physical_eq (F : Frame) (n : ℕ) :
    physical F n=cut F n++[tag F n] := by
  unfold physical cut front body3 WideCompletionWord.body
  simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
  have low : at3 F.u F.v F.w F.owner 2=F.w := by simp [at3]
  have a : at3 F.u F.v F.w F.owner 3=F.owner := by simp [at3]
  have a1 : at3 F.u F.v F.w F.owner 4=F.owner+1 := by simp [at3]
  have aff (i : ℕ) (lo : 3 ≤ i) : at3 F.u F.v F.w F.owner i=F.owner+i-3 := by
    simp [at3,show i≠0 by omega,show i≠1 by omega,show i≠2 by omega]
  simp only [tag,mapRow,List.map_cons,List.map_nil,low,a,a1,
    aff (5+3*n) (by omega),aff (6+3*n) (by omega),aff (7+3*n) (by omega)]
  rw [show F.owner+(5+3*n)-3=F.owner+2+3*n by omega,
    show F.owner+(6+3*n)-3=F.owner+3+3*n by omega,
    show F.owner+(7+3*n)-3=F.owner+4+3*n by omega]

theorem cut_at (F : Frame) (n : ℕ) : (cut F n).length+1=F.owner+3+3*n := by
  have a := F.addr
  simp only [cut,front,List.length_append,List.length_map,List.length_cons,List.length_nil,
    repeatWord_length]
  omega

theorem cut_stable (F : Frame) (n : ℕ) : Stable (cut F n) := by
  let P := F.older
  have step : ∀ r∈front F n,suitable r.1=true → Local (P++front F n) r := by
    intro r hr fit
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have hs0 : suitable s.1=true := by simpa [mapRow,suitable] using fit
    have eff (x : ℕ) (lo : 3≤x) :
        Local (P++front F n) (mapRow (at3 F.u F.v F.w F.owner) (nodeRow 0 x)) := by
      have eq : mapRow (at3 F.u F.v F.w F.owner) (nodeRow 0 x)=
        ([F.u,F.v,F.w,F.owner+x-3,F.owner+(x+1)-3],2) := by
        simp [mapRow,nodeRow,at3,show x≠0 by omega,show x≠1 by omega,show x≠2 by omega,
          show x+1≠0 by omega,show x+1≠1 by omega,show x+1≠2 by omega]
      rw [eq]
      change F.w≤F.v ∨ (F.w-1<(P++front F n).length ∧ completionPredecessor (P++front F n) F.w≤F.v)
      have len := F.addr
      have gap := F.wa
      have positive := F.vw
      rw [predecessor_append _ _ (by dsimp [P]; omega),F.pred]
      exact Or.inr ⟨by simp only [List.length_append,P]; omega,le_rfl⟩
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with ((rfl|rfl)|old)|rfl
    · exact eff 3 (by decide)
    · exact eff 4 (by decide)
    · rw [repeatWord_even n s old] at hs0
      cases hs0
    · simp [nodeRow,suitable] at hs0
  exact stable_append_local F.stable step

def src (F : Frame) (n : ℕ) : Pat :=
  ([nodeRow 0 4]++repeatWord n).map (mapRow (at3 F.u F.v F.w F.owner))

theorem present (F : Frame) (n : ℕ) :
    (⟨F.owner+1,src F n⟩ : Slice).Present (cut F n) := by
  refine ⟨F.older++[mapRow (at3 F.u F.v F.w F.owner) (nodeRow 0 3)],
      [mapRow (at3 F.u F.v F.w F.owner) (nodeRow 4 (5+3*n))],by simp [F.addr],?_⟩
  simp [cut,front,src,List.map_append,List.append_assoc]

def f (F : Frame) (n : ℕ) : ℕ→ℕ := relocate (F.w-1) F.owner n

def translated (F : Frame) (n : ℕ) : Pat := (src F n).map (mapRow (f F n))

theorem named (F : Frame) (n : ℕ) :
    ∀ r∈src F n,∀ x∈r.1,x≤F.owner+2+3*n ∧ (x<F.w ∨ x=F.w ∨ x=F.owner ∨ F.owner+1≤x) := by
  intro r hr x hx
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have bd : y≤5+3*n := by
    simp only [List.mem_append,List.mem_singleton] at hs
    rcases hs with rfl|old
    · simp [nodeRow] at hy; omega
    · exact repeatWord_bound _ _ old _ hy
  have uv := F.uv
  have vw := F.vw
  have wa := F.wa
  unfold at3
  split_ifs <;> omega

theorem copied_port (F : Frame) (n : ℕ) :
    copied (physical F n)=some (cut F n++translated F n) := by
  have w0 : 0<F.w := by have := F.vw; omega
  have w1 : F.w-1+1=F.w := by omega
  have same : WideNativeColdCopy.transfer (F.w-1) F.owner n=tag F n := by
    unfold WideNativeColdCopy.transfer tag
    rw [w1]
  have entry' (x : ℕ) (bound : x≤F.owner+2+3*n)
      (nm : x<F.w ∨ x=F.w ∨ x=F.owner ∨ F.owner+1≤x) :
      apEntry (tag F n).1 2 x=some (f F n x) := by
    rw [←same]
    apply entry (by rw [w1]; exact F.wa) bound
    rwa [w1]
  have map : optMap (fun r : Row×ℕ=>(ap r.1 (tag F n).1 2).map (fun s=>(s,r.2)))
      (src F n)=some (translated F n) := by
    apply optMap_eq_map
    intro r hr
    have e := ap_of_entries (s:=r.1) (t:=(tag F n).1) (l:=2) (g:=f F n)
      (by simp [tag,fromEnd])
      (fun x hx=>entry' x (named F n r hr x hx).1 (named F n r hr x hx).2)
    rw [e]
    rfl
  obtain ⟨P,D,atP,shape⟩ := present F n
  change P.length+1=F.owner+1 at atP
  have len : (src F n).length=F.owner+2+3*n-(F.owner+1) := by
    simp [src,repeatWord_length]
    omega
  have sz : P.length+(src F n).length+D.length≠1 := by
    unfold src
    have uv := F.uv
    have vw := F.vw
    have wa := F.wa
    simp only [List.length_map,List.length_append,List.length_singleton,repeatWord_length]
    omega
  rw [physical_eq,shape]
  exact copied_block (by decide : 2+2≤6) atP len sz map

end LogicUnity.CrossRepo.WideNativeThirdTransfer

#print axioms LogicUnity.CrossRepo.WideNativeThirdTransfer.copied_port
