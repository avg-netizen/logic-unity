import LogicUnity.CrossRepo.WideNativeTail
import LogicUnity.CrossRepo.WideXSup

/-! The native body is not a packed warm word. It still
has a literal X fan, followed by cold shifted copies
of its own native window. -/
namespace LogicUnity.CrossRepo.WideNativeX

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideReadChart WideNativeRequest WideNativeCopy WideNativeTail
open LogicUnity.CrossRepo.WideArchiveStore WideCompletionWord WideCompletionSecond WideCompletionRibbon
open LogicUnity.CrossRepo.WideWarmExit WideXDrain WideMixedLimit WideXSup WideHeadHistory WideNormalizationTrace
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)

theorem body_bound {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    ∀ r∈imageBody C N,∀ x∈r.1,x≤start C N := by
  intro r hr x hx
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have bd : y≤7+3*N.index := by
    simp only [body,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with (rfl|rfl)|(old|rfl|rfl)
    · simp [nodeRow] at hy; omega
    · simp [nodeRow] at hy; omega
    · exact (repeatWord_bound _ _ old _ hy).trans (by omega)
    · simp [nodeRow] at hy; omega
    · simp at hy; omega
  have ac := C.siteAbove
  unfold nativeName start
  split_ifs <;> omega

theorem native_base {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    base<+:C.fixed := by
  have root : base<+:oldPrefix N.index := by rw [prefix_shape]; exact List.prefix_append ..
  have older : N.prefixRows<+:C.source := ⟨evenRows [3,N.left] C.u C.v,N.shape.symm⟩
  exact root.trans (N.literalSource.trans (older.trans C.kept))

def nativeFrame {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) (n : ℕ) :
    XFrame C.anchor C.site n where
  older := C.fixed
  window := imageBody C N
  owner := C.site+2
  start := start C N
  head_lo := C.history.addresses.1
  head_order := C.siteAbove
  owner_lo := by omega
  owner_at := C.fixedAt
  start_at := by
    have e := body_at C N
    simp only [List.length_append] at e
    have h := C.fixedAt
    omega
  nonempty := by unfold start; omega
  bounded := body_bound C N
  stableOlder := C.stable
  localWindow := body_local C N
  headDepth := C.depth
  history := C.history
  base_in_older := native_base C N

def nativeMixed {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) : Pat :=
  mixedLimit (C.fixed++imageBody C N) C.anchor C.site (C.site+2) (start C N)

theorem native_limit {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) :
    case (nativeMixed C N)=.limit := by
  let F := nativeFrame C N 0
  have has := (native_base C N).trans
    ((List.prefix_append C.fixed (imageBody C N)).trans (List.prefix_append _ [firstRow C.anchor C.site (C.site+2) (start C N)]))
  obtain ⟨D,e⟩ := has
  unfold nativeMixed mixedLimit
  rw [←e,case_node]
  simp [show start C N≠0 by unfold start; omega]

theorem open_native {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) (m : ℕ) :
    ∃ B,E (nativeMixed C N) (m+1)=some B ∧
      Replay (C.depth+1) B (nativeFrame C N (2^(m+1)-1)).pattern := by
  let n := 2^(m+1)-1
  let F := nativeFrame C N n
  let Q := F.prefixRows
  have atQ : Q.length+1=F.start := body_at C N
  have ep : F.older<+:Q := List.prefix_append ..
  have e := mixed_E Q C.anchor C.site F.owner F.start (m+1) atQ C.siteAbove
    (by change C.site+1<C.site+2; omega) F.nonempty
  have len : n+1=2^(m+1) := by dsimp [n]; have := Nat.two_pow_pos (m+1); omega
  have run := (F.history.extend ep).mixed_child F.owner F.start n
    (by change 0<C.site+2; omega) (F.base_in_older.trans ep) F.stablePrefix
  refine ⟨Q++xRows C.anchor C.site F.owner F.start (n+1),?_,run⟩
  rw [len]
  exact e

theorem native_rank_at_X {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent)
    {α : Ordinal.{0}} :
    HasRankRaw P α ↔ ∃ f : ℕ→Ordinal.{0},
      (∀ m,HasRankRaw (nativeFrame C N (2^(m+1)-1)).pattern (f m)) ∧ α=⨆ m,f m := by
  classical
  choose B e run using open_native C N
  exact (native_rank C N).trans ((native_mixed C N).rank_iff.trans
    (limit_rank_iff_replay (native_limit C N) e run))

end LogicUnity.CrossRepo.WideNativeX

#print axioms LogicUnity.CrossRepo.WideNativeX.open_native
#print axioms LogicUnity.CrossRepo.WideNativeX.native_rank_at_X
