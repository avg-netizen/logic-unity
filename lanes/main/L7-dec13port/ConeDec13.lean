import LogicUnity.CrossRepo.DeepPairsExact
import LogicUnity.CrossRepo.DeepForestPointer
import LogicUnity.CrossRepo.RawSeatedRoots
import LogicUnity.CrossRepo.RawNativeMissesInit
import LogicUnity.CrossRepo.RawInitFourth
import LogicUnity.CrossRepo.BOReactivatedBridge
import LogicUnity.CrossRepo.RawI1NativeCoverage
import LogicUnity.CrossRepo.BOCalibrationEndpoint
import LogicUnity.Lanes.AstraA7.OrbitAllNativeStages
import LogicUnity.CrossRepo.StepwiseWindowAtlas
import LogicUnity.Lanes.AstraA7.ParamBO
import LogicUnity.CrossRepo.RawCaseFaithful
import LogicUnity.CrossRepo.RawRelativeClosure

/-! Constant-level dependency cone for the port of the December 13 results into
logic-lineages (note A-R984). Same traversal as `../../claudep/L6-boport/ConeBO.lean`:
every constant reachable from the roots through types and values; the modules owning
such a constant; the source ranges of the reached Unity constants. Nothing is built.
Run from `logic-unity/lean` with `lake env lean <this file>`. -/
open Lean Elab Command

namespace ConeBO
open LogicUnity.TrackA LogicUnity.TrackA.Raw

def pBO : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],2),([0,1,2,5,6],2),
   ([2,5,6,7],1),([0,1,2,5,7,8],3)]

theorem named_bo_literal : LogicUnity.Lanes.AstraA.Named.bo=pBO := by decide

theorem pBO_has_rank : ∃ α,HasRankRaw pBO α :=
  named_bo_literal ▸
    LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.bo_ranked

end ConeBO

partial def coneVisit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  match env.find? n with
  | none => return
  | some ci =>
    let mut deps : NameSet := ci.type.getUsedConstantsAsSet
    match ci with
    | .defnInfo v => deps := deps.union v.value.getUsedConstantsAsSet
    | .thmInfo v => deps := deps.union v.value.getUsedConstantsAsSet
    | .opaqueInfo v => deps := deps.union v.value.getUsedConstantsAsSet
    | .inductInfo v => for c in v.ctors do deps := deps.insert c
    | .ctorInfo v => deps := deps.insert v.induct
    | .recInfo v => for c in v.all do deps := deps.insert c
    | _ => pure ()
    for d in deps do coneVisit env d

def coneReport (label : String) (roots : List Name) (full : Bool := false) : CommandElabM Unit := do
  let env ← getEnv
  for r in roots do
    unless env.contains r do throwError "missing root {r}"
  let (_, seen) := (roots.forM (coneVisit env)).run {}
  let mods := env.header.moduleNames
  let mut count : Std.HashMap Name Nat := {}
  let mut names : Array (Name × Name) := #[]
  let mut ranges : Std.HashMap Name (Std.HashMap Nat Nat) := {}
  let mut noRange : Nat := 0
  let mut nconst : Nat := 0
  for c in seen do
    match env.getModuleIdxFor? c with
    | some i =>
      let m := mods[i.toNat]!
      count := count.insert m (count.getD m 0 + 1)
      if m.getRoot == `LogicUnity then
        names := names.push (m, c)
        nconst := nconst + 1
        match ← liftCoreM (findDeclarationRanges? c) with
        | some r =>
          let a := r.range.pos.line
          let b := r.range.endPos.line
          let cur := ranges.getD m {}
          ranges := ranges.insert m (cur.insert a (max b (cur.getD a 0)))
        | none => noRange := noRange + 1
    | none => pure ()
  let libs : List Name := [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq,
      `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient]
  let sorted := count.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let unity := sorted.filter (fun p => p.1.getRoot == `LogicUnity)
  let other := sorted.filter (fun p => p.1.getRoot != `LogicUnity && !(p.1.getRoot ∈ libs))
  logInfo m!"=== {label} ROOTS {roots}"
  logInfo m!"{label} CONSTANTS {seen.size}"
  logInfo m!"{label} UNITY_MODULES {unity.size}"
  for (m, k) in unity do logInfo m!"{label} U {m} {k}"
  logInfo m!"{label} OTHER_NONLIB_MODULES {other.size}"
  for (m, k) in other do logInfo m!"{label} P {m} {k}"
  let rsorted := ranges.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let mut total := 0
  let mut decls := 0
  for (m, rs) in rsorted do
    let k := rs.fold (fun acc a b => acc + (b - a + 1)) 0
    total := total + k
    decls := decls + rs.size
    logInfo m!"{label} L {m} decls={rs.size} lines={k}"
  logInfo m!"{label} TOTAL modules_with_range={rsorted.size} unity_constants={nconst} declarations={decls} lines={total} constants_without_range={noRange}"
  if full then
    for (m, c) in names.qsort (fun a b => a.1.toString < b.1.toString ||
        (a.1.toString == b.1.toString && a.2.toString < b.2.toString)) do
      logInfo m!"{label} C {m} :: {c}"

def cr : Name := `LogicUnity.CrossRepo
def nsPA : Name := cr ++ `RawPointerAccessible
def nsTC : Name := cr ++ `RawTransientClosure
def nsRC : Name := cr ++ `RawRelativeClosure
def nsCF : Name := cr ++ `RawCaseFaithful

def seven : List Name :=
  [nsPA ++ `pointer_words_accessible, nsPA ++ `general_i1_iff_noRecurringM,
   nsTC ++ `general_i1_iff_transientClosure, nsTC ++ `failure_has_transient_frontier,
   nsRC ++ `relative_ranked, nsRC ++ `ranked_of_under, nsRC ++ `frontier_under]

def four : List Name :=
  [`ConeBO.pBO_has_rank, nsCF ++ `copyable_of_kind, nsCF ++ `del_only_transient,
   nsCF ++ `case_eq_kind]

/-- The endpoints of the lanes' December 13 closeout (`verification/i1/Dec13GeneralI1CloseoutAudit.lean`). -/
def closeout : List Name :=
  [`LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.all_start_tapes_ranked,
   cr ++ `RawOutside805Rank.outside805_exact_rank,
   cr ++ `RawI1NativeCoverage.native_closure_ranked,
   cr ++ `RawI1NativeCoverage.rankable_outside_native_at_every_width,
   cr ++ `RawParametricOverlap.unbounded_nonnative_double_overlap,
   cr ++ `RawMixedWidthOverlap.literal_any_width_word,
   cr ++ `RawPayloadOverlap.literal_payload_product,
   cr ++ `RawFrozenSuffixCopy.rank_iff_cut_erasure,
   cr ++ `BOGainMultiplication.bo_has_compact_rank,
   cr ++ `BOStageMatchedRanks.pointwise_child_rank_eq,
   cr ++ `BOStageMatchedRanks.every_positive_bare_stage_exact,
   cr ++ `BOCalibrationEndpoint.calibration_iff,
   cr ++ `BOCalibrationEndpoint.literal_below_compact_limit,
   cr ++ `RawReactivationGrowth.fixed_point_lower,
   cr ++ `BOReactivatedBridge.compact_gain_bridge_reactivates,
   cr ++ `StepwiseWindowAtlas.eventually_find_exact]

/-- The calibration line of A-R971 to A-R985 and the two general-I-1 additions of A-R965, A-R966. -/
def calib : List Name :=
  [cr ++ `DepthHierarchy.good_depth,
   cr ++ `DepthHierarchy.depth_omega_zero, cr ++ `DepthHierarchy.depth_omega_range,
   cr ++ `TransfiniteContexts.power_iff, cr ++ `TransfiniteContexts.self_power_iff,
   cr ++ `TransfiniteContexts.longMinimum_one_depths,
   cr ++ `ParamChildBlock.gain_two_square,
   cr ++ `ForeignItemsCalibration.depth_omega_one_lt_gain_two,
   cr ++ `ForeignItemsCalibration.first_child_depth_omega_one,
   cr ++ `DepthLimits.supE_least_common, cr ++ `DepthLimits.Tx_supE,
   cr ++ `DeepItems.rank_append, cr ++ `DeepItems.Term.rank,
   cr ++ `DeepItems.Pair.four_moves,
   cr ++ `DeepCalibration.deepStem_lit, cr ++ `DeepCalibration.lit_E,
   cr ++ `DeepSecondValue.twoCopies_exact, cr ++ `DeepSecondValue.second_eq_depth,
   cr ++ `DeepSecondValue.depth_svo_lt_gain_two, cr ++ `DeepSecondValue.depth_svo_lt_long,
   cr ++ `DeepSecondValue.depth_omega_one_lt_depth_svo,
   cr ++ `DeepPairs.tape_rank, cr ++ `DeepPairs.v_least, cr ++ `DeepPairs.kicks,
   cr ++ `DeepPairs.long_le_gain_two, cr ++ `DeepPairs.long_literal,
   cr ++ `DeepPairs.long_lt_gain_three,
   cr ++ `DeepPairsExact.v_lt_long, cr ++ `DeepPairsExact.pointer_exact,
   cr ++ `DeepPairsExact.part_rank, cr ++ `DeepPairsExact.long_lt_gain_two,
   cr ++ `DeepItems.Pair.four_moves_forest,
   cr ++ `DeepForestPointer.closed_of_dominates, cr ++ `DeepForestPointer.pointer_closed,
   cr ++ `DeepForestPointer.leaf_read_rank, cr ++ `DeepForestPointer.leaf_pointer]

def general : List Name :=
  [cr ++ `RawSeatedRoots.seated_ranked, cr ++ `RawSeatedRoots.p2_literal_ranked,
   cr ++ `RawNativeMissesInit.init_not_native, cr ++ `RawNativeMissesInit.bo_not_native]

run_cmd (coneReport "CALIB" calib true)
run_cmd (coneReport "CLOSE" closeout true)
run_cmd (coneReport "GEN" general true)
run_cmd (coneReport "BO4" four true)
run_cmd (coneReport "ALL7" seven true)
run_cmd (coneReport "UNION" (calib ++ closeout ++ general ++ four ++ seven))

run_cmd do
  let env ← getEnv
  let total := env.header.moduleNames.filter (fun m => m.getRoot == `LogicUnity)
  logInfo m!"UNITY_IMPORTED_TOTAL {total.size}"
