import LogicUnity.CrossRepo.WideActualBareHeads
import LogicUnity.CrossRepo.WideFourthPath

/-! The wide seed's native companion leaves are literal
descendants all the way from the seed. This removes the
separate validity premise from the bare-body criterion. -/
namespace LogicUnity.CrossRepo.WideActualBareSeed

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideFourthPath WideSeedNativeExit WideStoreMachine WideStoreControl
open LogicUnity.CrossRepo.WideNativeWarmReduce WideNativeRequest WideNativeTail WideNativeX WideNativeColdCopy
open LogicUnity.CrossRepo.WideNativeCompanionExit WideBareWarmHeaders WideHeaderMachine WideHeaderTileView WideBareWarmTile
open LogicUnity.CrossRepo.WideActualBareHeads WideOuterHeadRank
open LogicUnity.CrossRepo.WideCompletionWord (seed)
open LogicUnity.CrossRepo.RawLiteralReach RawMacroLeaves RawBLPWellFormed

theorem native_leaf_path (p : AllNative) : Reaches seed p.2.1 := by
  rcases p with ⟨i,⟨Q,S,path,out⟩⟩
  have start := fourth_path i
  rw [←start_code] at start
  exact (start.trans (WideStoreMachine.path_reaches (WideFourthBare.width_even i.1) path)).trans
    (exit_path (WideFourthBare.width_even i.1) out)

theorem warm_path (i : AllWarm) : Reaches i.1.2.1 (warmLeaf i) := by
  let L := leafTerminal i.1
  let C := L.chart
  let N := L.native
  rcases i with ⟨x,⟨m,p,j⟩⟩
  change Reaches x.2.1 (warm C N ⟨m,p,j⟩).pattern
  rw [leaf_eq x,native_call C N]
  have first := replay_reaches (native_mixed C N)
  obtain ⟨B,e,run⟩ := open_native C N m
  have next := ((first.trans (Reaches.openAt (native_limit C N) e)).trans (replay_reaches run)).trans
    (x_path _ _ p)
  have final := (Reaches.openAt (drained C N m p).is_limit (outer_shape (drained C N m p) j)).trans
    (replay_reaches (warm C N ⟨m,p,j⟩).replay)
  exact next.trans final

theorem launch_path {r : ℕ} {T : Tile (2*r)} (B : HeaderBase T) (j : WarmCalls B) :
    Reaches T.chart.pattern j.2.1 := by
  let L := launch B j.1
  have hi := (Reaches.openAt T.chart.is_limit L.openAt).trans (replay_reaches L.replay)
  obtain ⟨S,path,endAt⟩ := j.2.2
  have more := WideHeaderMachine.path_reaches path
  obtain ⟨U,eq⟩ := WideHeaderMachine.terminal_cert endAt
  rw [U.same,←eq] at more
  exact hi.trans more

theorem warm_companion_path (i : AllNativeCompanions) : Reaches (warmLeaf i.1) i.2.2.1 := by
  have e : (warmTile i.1).chart.pattern=warmLeaf i.1 := evenInitial_pattern _
  exact e ▸ launch_path (leafBase i.1) i.2

theorem native_companion_path (i : AllNativeCompanions) : Reaches seed i.2.2.1 :=
  ((native_leaf_path i.1.1).trans (warm_path i.1)).trans (warm_companion_path i)

theorem native_companion_valid (i : AllNativeCompanions) : Valid i.2.2.1 :=
  reaches_valid (native_companion_path i) (valid_iff_syntax.mpr OmegaLinedSeeds.wide_syntax)

theorem seed_exact_bare_bodies : Ranked seed ↔ ActualBareTargets :=
  seed_iff_actual_bare (older_valid_from_companions native_companion_valid)

end LogicUnity.CrossRepo.WideActualBareSeed

#print axioms LogicUnity.CrossRepo.WideActualBareSeed.native_companion_path
#print axioms LogicUnity.CrossRepo.WideActualBareSeed.seed_exact_bare_bodies
