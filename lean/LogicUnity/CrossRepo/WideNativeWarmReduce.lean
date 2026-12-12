import LogicUnity.CrossRepo.WideNativeBottomReturn
import LogicUnity.CrossRepo.WideSeedNativeExit

/-! Every actual native leaf has odd source width. Its
two limit fans and finite X drains reduce exactly to the
ranks of the returned warm-only limits. -/
namespace LogicUnity.CrossRepo.WideNativeWarmReduce

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideReadChart WideArchiveStore WideNativeX WideNativeColdCopy
open LogicUnity.CrossRepo.WideXDrain WideXSup WideNativeBottomReturn WideNativeEchoSource
open LogicUnity.CrossRepo.WideNormalizationTrace WideNativeAlternating
open LogicUnity.CrossRepo.WideStoreMachine WideSeedNativeExit
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves

abbrev depth (m : ℕ) : ℕ := 2^(m+1)-1

def drained {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    (m : ℕ) (x : Choices (depth m)) : XFrame C.anchor C.site 0 :=
  xDrain (depth m) (nativeFrame C N _) x

def cold {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    (m : ℕ) (x : Choices (depth m)) (j : ℕ) : XFrame C.anchor C.site 0 :=
  nativeOuter (drained C N m x) j

abbrev Args := Σ m : ℕ,Choices (depth m) × ℕ

theorem xDrain_depth {u v : ℕ} : ∀ (n : ℕ) (F : XFrame u v n) (x : Choices n),
    (xDrain n F x).headDepth=F.headDepth
  | 0,_,_ => rfl
  | n+1,F,x => xDrain_depth n (F.next x.1) x.2

theorem cold_depth {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    (m : ℕ) (x : Choices (depth m)) (j : ℕ) : (cold C N m x j).headDepth=C.depth :=
  xDrain_depth _ (nativeFrame C N _) x

theorem cold_eq {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    (a : Args) : (cold C N a.1 a.2.1 a.2.2).window =
      bodyAt C.anchor C.site (cold C N a.1 a.2.1 a.2.2).owner N.index :=
  outer_bodyAt _ _ _
    (drain_bodyAt _ _ _ (initial_body C N) a.2.1)

structure Returned {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    (a : Args) where
  prefixRows : Pat
  anchor : ℕ
  caller : ℕ
  replay : Replay (7*(N.index/2)+C.depth+6) (cold C N a.1 a.2.1 a.2.2).prefixRows
    (limit prefixRows C.anchor C.site ((cold C N a.1 a.2.1 a.2.2).owner+1)
      (echoLo (cold C N a.1 a.2.1 a.2.2).owner N.index) anchor caller (N.index-1))
  limiting : case (limit prefixRows C.anchor C.site ((cold C N a.1 a.2.1 a.2.2).owner+1)
    (echoLo (cold C N a.1 a.2.1 a.2.2).owner N.index) anchor caller (N.index-1))=.limit
  stable : Stable (limit prefixRows C.anchor C.site ((cold C N a.1 a.2.1 a.2.2).owner+1)
    (echoLo (cold C N a.1 a.2.1 a.2.2).owner N.index) anchor caller (N.index-1)).dropLast
  addr : prefixRows.length+1=caller
  before : anchor<caller
  retained : preRows (cold C N a.1 a.2.1 a.2.2) N.index<+:prefixRows
  stablePrefix : Stable prefixRows
  anchor_above : C.site+2<anchor
  anchor_after : echoHi (cold C N a.1 a.2.1 a.2.2).owner N.index+1≤anchor

def Returned.pattern {P : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {a : Args} (R : Returned C N a) : Pat :=
  limit R.prefixRows C.anchor C.site ((cold C N a.1 a.2.1 a.2.2).owner+1)
    (echoLo (cold C N a.1 a.2.1 a.2.2).owner N.index) R.anchor R.caller (N.index-1)

theorem exists_return {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) (a : Args) :
    Nonempty (Returned C N a) := by
  obtain ⟨r,hr⟩ := N.oddIndex
  have form := cold_eq C N a
  rw [hr] at form
  obtain ⟨P',v,w,run,cl,st,len,ac,keep,ready,above,after⟩ := native_warm_limit _ form
  have e₀ : N.index/2=r := by omega
  have e₁ : N.index-1=2*r := by omega
  refine ⟨⟨P',v,w,?_,?_,?_,len,ac,?_,ready,above,?_⟩⟩
  · rw [e₀,e₁,hr]
    rw [cold_depth] at run
    exact run
  · rw [e₁,hr]
    exact cl
  · rw [e₁,hr]
    exact st
  · simpa only [hr] using keep
  · simpa only [hr] using after

noncomputable def warm {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    (a : Args) : Returned C N a := Classical.choice (exists_return C N a)

theorem cold_numeric {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    (m : ℕ) (x : Choices (depth m)) {α : Ordinal.{0}} :
    HasRankRaw (drained C N m x).pattern α ↔
      ∃ f : ℕ→Ordinal.{0},(∀ j,HasRankRaw (warm C N ⟨m,x,j⟩).pattern (f j)) ∧ α=⨆ j,f j := by
  exact limit_rank_iff_replay (drained C N m x).is_limit
    (outer_shape (drained C N m x)) (fun j=>(warm C N ⟨m,x,j⟩).replay)

theorem native_warm_ranked {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    Ranked P ↔ ∀ a : Args,Ranked (warm C N a).pattern := by
  classical
  constructor
  · rintro ⟨α,h⟩ ⟨m,x,j⟩
    obtain ⟨f,hf,_⟩ := (native_rank_at_X C N).mp h
    obtain ⟨β,hr⟩ := (xDrain_rank_iff _ _).mp ⟨f m,hf m⟩ x
    obtain ⟨g,hg,_⟩ := (cold_numeric C N m x).mp hr
    exact ⟨g j,hg j⟩
  · intro all
    have h (m : ℕ) (x : Choices (depth m)) : Ranked (drained C N m x).pattern := by
      choose f hf using (fun j=>all ⟨m,x,j⟩)
      exact ⟨⨆ j,f j,(cold_numeric C N m x).mpr ⟨f,hf,rfl⟩⟩
    have q (m : ℕ) : Ranked (nativeFrame C N (depth m)).pattern := (xDrain_rank_iff _ _).mpr (h m)
    choose f hf using q
    exact ⟨⨆ m,f m,(native_rank_at_X C N).mpr ⟨f,hf,rfl⟩⟩

theorem native_warm_sup {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    (all : ∀ a : Args,Ranked (warm C N a).pattern) :
    HasRankRaw P (⨆ a : Args,value (warm C N a).pattern) := by
  let v : Args→Ordinal.{0} := fun a=>value (warm C N a).pattern
  let g (m : ℕ) (x : Choices (depth m)) := ⨆ j : ℕ,v ⟨m,x,j⟩
  let f (m : ℕ) := ⨆ x : Choices (depth m),g m x
  have coldRanks (m : ℕ) (x : Choices (depth m)) : HasRankRaw (drained C N m x).pattern (g m x) :=
    (cold_numeric C N m x).mpr ⟨_,fun j=>value_rank (all ⟨m,x,j⟩),rfl⟩
  have mixedRank : HasRankRaw P (⨆ m,f m) :=
    (native_rank_at_X C N).mpr ⟨_,fun m=>xDrain_sup _ _ (g m) (coldRanks m),rfl⟩
  have eq : (⨆ m,f m)=(⨆ a : Args,v a) := by
    apply le_antisymm
    · exact Ordinal.iSup_le (fun m=>Ordinal.iSup_le (fun x=>Ordinal.iSup_le (fun j=>Ordinal.le_iSup v ⟨m,x,j⟩)))
    · apply Ordinal.iSup_le
      rintro ⟨m,x,j⟩
      exact (Ordinal.le_iSup (fun j=>v ⟨m,x,j⟩) j).trans
        ((Ordinal.le_iSup (g m) x).trans (Ordinal.le_iSup f m))
  exact eq ▸ mixedRank

theorem native_warm_numeric {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    {α : Ordinal.{0}} :
    HasRankRaw P α ↔ (∀ a : Args,Ranked (warm C N a).pattern) ∧ α=⨆ a : Args,value (warm C N a).pattern := by
  constructor
  · intro h
    have all := (native_warm_ranked C N).mp ⟨α,h⟩
    exact ⟨all,hasRankRaw_unique h (native_warm_sup C N all)⟩
  · rintro ⟨all,rfl⟩
    exact native_warm_sup C N all

noncomputable def leafState (p : AllNative) : GoodState (2^(p.1.1+1)-2) :=
  Classical.choose (leaf_native p)

noncomputable def leafTerminal (p : AllNative) : Terminal (leafState p).1 :=
  Classical.choose (Classical.choose_spec (leaf_native p))

theorem leaf_eq (p : AllNative) : p.2.1=(leafTerminal p).chart.read :=
  Classical.choose_spec (Classical.choose_spec (leaf_native p))

abbrev AllWarm := AllNative × Args

noncomputable def warmLeaf (i : AllWarm) : Pat :=
  (warm (leafTerminal i.1).chart (leafTerminal i.1).native i.2).pattern

theorem leaf_numeric (p : AllNative) {α : Ordinal.{0}} :
    HasRankRaw p.2.1 α ↔ (∀ a : Args,Ranked (warmLeaf (p,a))) ∧
      α=⨆ a : Args,value (warmLeaf (p,a)) := by
  rw [leaf_eq p]
  exact ((leafTerminal p).chart.exactRank α).symm.trans
    (native_warm_numeric (leafTerminal p).chart (leafTerminal p).native)

theorem seed_warm_numeric {α : Ordinal.{0}} :
    HasRankRaw LogicUnity.CrossRepo.WideCompletionWord.seed α ↔
      (∀ i : AllWarm,Ranked (warmLeaf i)) ∧ α=⨆ i : AllWarm,value (warmLeaf i) := by
  classical
  have flat : (⨆ p : AllNative,⨆ a : Args,value (warmLeaf (p,a)))=
      ⨆ i : AllWarm,value (warmLeaf i) := by
    apply le_antisymm
    · exact Ordinal.iSup_le (fun p=>Ordinal.iSup_le (fun a=>Ordinal.le_iSup (fun i : AllWarm=>value (warmLeaf i)) (p,a)))
    · apply Ordinal.iSup_le
      rintro ⟨p,a⟩
      exact (Ordinal.le_iSup (fun a : Args=>value (warmLeaf (p,a))) a).trans
        (Ordinal.le_iSup (fun p : AllNative=>⨆ a : Args,value (warmLeaf (p,a))) p)
  have values (all : ∀ i : AllWarm,Ranked (warmLeaf i)) :
      ∀ p : AllNative,HasRankRaw p.2.1 (⨆ a : Args,value (warmLeaf (p,a))) :=
    fun p=>(leaf_numeric p).mpr ⟨fun a=>all (p,a),rfl⟩
  have build (all : ∀ i : AllWarm,Ranked (warmLeaf i)) :
      HasRankRaw LogicUnity.CrossRepo.WideCompletionWord.seed (⨆ i : AllWarm,value (warmLeaf i)) := by
    have ranked (p : AllNative) : Ranked p.2.1 := ⟨_,values all p⟩
    have eq : (⨆ p : AllNative,value p.2.1)=⨆ i : AllWarm,value (warmLeaf i) := by
      have each (p : AllNative) := value_eq (values all p)
      exact (congrArg (fun f : AllNative→Ordinal.{0}=>⨆ p,f p) (funext each)).trans flat
    exact seed_native_numeric.mpr ⟨ranked,eq.symm⟩
  constructor
  · intro h
    have h' := (seed_native_numeric.mp h).1
    have all (i : AllWarm) := ((leaf_numeric i.1).mp (value_rank (h' i.1))).1 i.2
    exact ⟨all,hasRankRaw_unique h (build all)⟩
  · rintro ⟨all,rfl⟩
    exact build all

end LogicUnity.CrossRepo.WideNativeWarmReduce

#print axioms LogicUnity.CrossRepo.WideNativeWarmReduce.native_warm_numeric
#print axioms LogicUnity.CrossRepo.WideNativeWarmReduce.seed_warm_numeric
