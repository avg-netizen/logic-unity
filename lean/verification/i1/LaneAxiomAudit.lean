import LogicUnity.Lanes.AstraA7.ActivationCofinal
import LogicUnity.Lanes.AstraA7.ActivationCopy
import LogicUnity.Lanes.AstraA7.ActivationCut
import LogicUnity.Lanes.AstraA7.ActivationNarrow
import LogicUnity.Lanes.AstraA7.ActivationOrder
import LogicUnity.Lanes.AstraA7.ActivationRestore
import LogicUnity.Lanes.AstraA7.ActivationReturn
import LogicUnity.Lanes.AstraA7.ActivationRow
import LogicUnity.Lanes.AstraA7.ActivationStep
import LogicUnity.Lanes.AstraA7.ActivationWord
import LogicUnity.Lanes.AstraA7.BO
import LogicUnity.Lanes.AstraA7.Band
import LogicUnity.Lanes.AstraA7.Boundary
import LogicUnity.Lanes.AstraA7.Candidate
import LogicUnity.Lanes.AstraA7.Closure
import LogicUnity.Lanes.AstraA7.Cut
import LogicUnity.Lanes.AstraA7.DeepCopy
import LogicUnity.Lanes.AstraA7.Donor
import LogicUnity.Lanes.AstraA7.Erase
import LogicUnity.Lanes.AstraA7.FaceCut
import LogicUnity.Lanes.AstraA7.FaceReturn
import LogicUnity.Lanes.AstraA7.Floor
import LogicUnity.Lanes.AstraA7.FrameEnd
import LogicUnity.Lanes.AstraA7.Frames
import LogicUnity.Lanes.AstraA7.Guard
import LogicUnity.Lanes.AstraA7.Iterate
import LogicUnity.Lanes.AstraA7.Levels
import LogicUnity.Lanes.AstraA7.Limits
import LogicUnity.Lanes.AstraA7.Moving
import LogicUnity.Lanes.AstraA7.NextLevel
import LogicUnity.Lanes.AstraA7.OpenFrame
import LogicUnity.Lanes.AstraA7.Packets
import LogicUnity.Lanes.AstraA7.Parents
import LogicUnity.Lanes.AstraA7.Reattach
import LogicUnity.Lanes.AstraA7.RepeatBO
import LogicUnity.Lanes.AstraA7.RepeatFloor
import LogicUnity.Lanes.AstraA7.RepeatFrontier
import LogicUnity.Lanes.AstraA7.RepeatGap
import LogicUnity.Lanes.AstraA7.RepeatImage
import LogicUnity.Lanes.AstraA7.RepeatIntervals
import LogicUnity.Lanes.AstraA7.RepeatLayer
import LogicUnity.Lanes.AstraA7.RepeatLocal
import LogicUnity.Lanes.AstraA7.RepeatMap
import LogicUnity.Lanes.AstraA7.RepeatMixed
import LogicUnity.Lanes.AstraA7.RepeatMobile
import LogicUnity.Lanes.AstraA7.RepeatNeed
import LogicUnity.Lanes.AstraA7.RepeatPackets
import LogicUnity.Lanes.AstraA7.RepeatPointer
import LogicUnity.Lanes.AstraA7.RepeatRead
import LogicUnity.Lanes.AstraA7.RepeatRows
import LogicUnity.Lanes.AstraA7.RepeatSeat
import LogicUnity.Lanes.AstraA7.RepeatSix
import LogicUnity.Lanes.AstraA7.Return
import LogicUnity.Lanes.AstraA7.SavedCopy
import LogicUnity.Lanes.AstraA7.SavedDown
import LogicUnity.Lanes.AstraA7.SavedEntry
import LogicUnity.Lanes.AstraA7.SavedEscape
import LogicUnity.Lanes.AstraA7.SavedReturn
import LogicUnity.Lanes.AstraA7.SavedWord
import LogicUnity.Lanes.AstraA7.Shadow
import LogicUnity.Lanes.AstraA7.Stacks
import LogicUnity.Lanes.AstraA7.Stages
import LogicUnity.Lanes.AstraA7.StemReturn
import LogicUnity.Lanes.AstraA7.Tower
import LogicUnity.Lanes.AstraA7.TowerExit
import LogicUnity.Lanes.AstraA7.Transfer
import LogicUnity.Lanes.AstraA7.TreeDepth
import LogicUnity.Lanes.AstraA7.TreeOrder
import LogicUnity.Lanes.AstraA7.TreeReturn
import LogicUnity.Lanes.AstraA7.TreeStep
import LogicUnity.Lanes.AstraA7.TwinCut
import LogicUnity.Lanes.AstraA7.TwoAction
import LogicUnity.Lanes.AstraA7.TwoActual
import LogicUnity.Lanes.AstraA7.TwoBO
import LogicUnity.Lanes.AstraA7.TwoCall
import LogicUnity.Lanes.AstraA7.TwoDescent
import LogicUnity.Lanes.AstraA7.TwoExample
import LogicUnity.Lanes.AstraA7.TwoFinite
import LogicUnity.Lanes.AstraA7.TwoFloor
import LogicUnity.Lanes.AstraA7.TwoFrontier
import LogicUnity.Lanes.AstraA7.TwoLift
import LogicUnity.Lanes.AstraA7.TwoList
import LogicUnity.Lanes.AstraA7.TwoLow
import LogicUnity.Lanes.AstraA7.TwoMap
import LogicUnity.Lanes.AstraA7.TwoNeed
import LogicUnity.Lanes.AstraA7.TwoPoints
import LogicUnity.Lanes.AstraA7.TwoRead
import LogicUnity.Lanes.AstraA7.TwoRestart
import LogicUnity.Lanes.AstraA7.TwoRoots
import LogicUnity.Lanes.AstraA7.TwoRows
import LogicUnity.Lanes.AstraA7.TwoStem
import LogicUnity.Lanes.AstraA7.TwoSuffix
import LogicUnity.Lanes.AstraA7.TwoSweep
import LogicUnity.Lanes.AstraA7.TwoTests
import LogicUnity.Lanes.AstraA7.TwoWindow
import LogicUnity.Lanes.AstraA7.UnboundedDepth
import LogicUnity.Lanes.AstraA7.UniformArchive
import LogicUnity.Lanes.AstraA7.UniformBlock
import LogicUnity.Lanes.AstraA7.UniformClosure
import LogicUnity.Lanes.AstraA7.UniformFloor
import LogicUnity.Lanes.AstraA7.UniformHistory
import LogicUnity.Lanes.AstraA7.UniformLayer
import LogicUnity.Lanes.AstraA7.UniformPoint
import LogicUnity.Lanes.AstraA7.UniformRank
import LogicUnity.Lanes.AstraA7.UniformReplay
import LogicUnity.Lanes.AstraA7.UniformReturn
import LogicUnity.Lanes.AstraA7.UniformShift
import LogicUnity.Lanes.AstraA7.UniformStem
import LogicUnity.Lanes.AstraA7.UniformTest
import LogicUnity.Lanes.AstraA8.Active
import LogicUnity.Lanes.AstraA8.Anchor
import LogicUnity.Lanes.AstraA8.Attach
import LogicUnity.Lanes.AstraA8.BeforeInsert
import LogicUnity.Lanes.AstraA8.Blocks
import LogicUnity.Lanes.AstraA8.CarriedPairs
import LogicUnity.Lanes.AstraA8.CarriedRoots
import LogicUnity.Lanes.AstraA8.Census
import LogicUnity.Lanes.AstraA8.Closure
import LogicUnity.Lanes.AstraA8.Color
import LogicUnity.Lanes.AstraA8.Consecutive
import LogicUnity.Lanes.AstraA8.ContextCut
import LogicUnity.Lanes.AstraA8.Contribution
import LogicUnity.Lanes.AstraA8.Controls
import LogicUnity.Lanes.AstraA8.CutAlternatives
import LogicUnity.Lanes.AstraA8.CutBudget
import LogicUnity.Lanes.AstraA8.CutIteration
import LogicUnity.Lanes.AstraA8.CutRestriction
import LogicUnity.Lanes.AstraA8.Deletion
import LogicUnity.Lanes.AstraA8.Descent
import LogicUnity.Lanes.AstraA8.DonorJob
import LogicUnity.Lanes.AstraA8.Echo
import LogicUnity.Lanes.AstraA8.FirstDifference
import LogicUnity.Lanes.AstraA8.FiveFrontier
import LogicUnity.Lanes.AstraA8.FixedDisagreement
import LogicUnity.Lanes.AstraA8.FixedProfiles
import LogicUnity.Lanes.AstraA8.FixedSampling
import LogicUnity.Lanes.AstraA8.Flat
import LogicUnity.Lanes.AstraA8.FlatExit
import LogicUnity.Lanes.AstraA8.Flexible
import LogicUnity.Lanes.AstraA8.FloorBands
import LogicUnity.Lanes.AstraA8.FloorClean
import LogicUnity.Lanes.AstraA8.FloorFinish
import LogicUnity.Lanes.AstraA8.FloorTests
import LogicUnity.Lanes.AstraA8.FrameTests
import LogicUnity.Lanes.AstraA8.FreshExample
import LogicUnity.Lanes.AstraA8.Frontier
import LogicUnity.Lanes.AstraA8.Fronts
import LogicUnity.Lanes.AstraA8.FrozenSupport
import LogicUnity.Lanes.AstraA8.Gap
import LogicUnity.Lanes.AstraA8.GrowingCuts
import LogicUnity.Lanes.AstraA8.Handover
import LogicUnity.Lanes.AstraA8.Higher
import LogicUnity.Lanes.AstraA8.HistoryCuts
import LogicUnity.Lanes.AstraA8.HistoryStock
import LogicUnity.Lanes.AstraA8.InheritedPiece
import LogicUnity.Lanes.AstraA8.Inner
import LogicUnity.Lanes.AstraA8.InnerLight
import LogicUnity.Lanes.AstraA8.Insert
import LogicUnity.Lanes.AstraA8.InsertExit
import LogicUnity.Lanes.AstraA8.InsertProjection
import LogicUnity.Lanes.AstraA8.Interpreted
import LogicUnity.Lanes.AstraA8.Joint
import LogicUnity.Lanes.AstraA8.LevelCopy
import LogicUnity.Lanes.AstraA8.LevelStep
import LogicUnity.Lanes.AstraA8.Loose
import LogicUnity.Lanes.AstraA8.LowReturn
import LogicUnity.Lanes.AstraA8.Marked
import LogicUnity.Lanes.AstraA8.MovingBirth
import LogicUnity.Lanes.AstraA8.MovingCaller
import LogicUnity.Lanes.AstraA8.MovingCrossing
import LogicUnity.Lanes.AstraA8.MovingDistance
import LogicUnity.Lanes.AstraA8.MovingLoss
import LogicUnity.Lanes.AstraA8.MovingRead
import LogicUnity.Lanes.AstraA8.MovingReplica
import LogicUnity.Lanes.AstraA8.MovingSides
import LogicUnity.Lanes.AstraA8.MovingTest
import LogicUnity.Lanes.AstraA8.Next
import LogicUnity.Lanes.AstraA8.Operators
import LogicUnity.Lanes.AstraA8.OutsideFloor
import LogicUnity.Lanes.AstraA8.Packets
import LogicUnity.Lanes.AstraA8.PairLift
import LogicUnity.Lanes.AstraA8.PairStages
import LogicUnity.Lanes.AstraA8.PartialRepeat
import LogicUnity.Lanes.AstraA8.Piece
import LogicUnity.Lanes.AstraA8.PointerBands
import LogicUnity.Lanes.AstraA8.Pull
import LogicUnity.Lanes.AstraA8.Recurring
import LogicUnity.Lanes.AstraA8.Reentry
import LogicUnity.Lanes.AstraA8.ReentryObstruction
import LogicUnity.Lanes.AstraA8.RelativeCuts
import LogicUnity.Lanes.AstraA8.Relay
import LogicUnity.Lanes.AstraA8.RemoteCopy
import LogicUnity.Lanes.AstraA8.ReplicaCrossing
import LogicUnity.Lanes.AstraA8.Residual
import LogicUnity.Lanes.AstraA8.RetainedRead
import LogicUnity.Lanes.AstraA8.Second
import LogicUnity.Lanes.AstraA8.SeparatedCuts
import LogicUnity.Lanes.AstraA8.Six
import LogicUnity.Lanes.AstraA8.Spill
import LogicUnity.Lanes.AstraA8.Split
import LogicUnity.Lanes.AstraA8.SplitExample
import LogicUnity.Lanes.AstraA8.Stationary
import LogicUnity.Lanes.AstraA8.Supplier
import LogicUnity.Lanes.AstraA8.SupplierCut
import LogicUnity.Lanes.AstraA8.Terminal
import LogicUnity.Lanes.AstraA8.ThreeJump
import LogicUnity.Lanes.AstraA8.Together
import LogicUnity.Lanes.AstraA8.TreeReentry

import Lean

/- Audit ownership by the compiled module, including private helpers, generated
   declarations, and definitions that contain proofs. This uses the same axiom
   collector as #print axioms, rather than a source-level theorem-name parser. -/
open Lean in
run_cmd do
  let env ← getEnv
  let owned := fun n : Name =>
    n.toString.startsWith "LogicUnity.Lanes.AstraA7." ||
    n.toString.startsWith "LogicUnity.Lanes.AstraA8."
  let modules := env.header.moduleNames.filter owned
  let declarations := env.constants.toList.filter fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some i => owned env.header.moduleNames[i]!
    | none => false
  let declarations := declarations.toArray.qsort fun a b => Name.lt a.1 b.1
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut privateHelpers : Nat := 0
  for (name, info) in declarations do
    if let .thmInfo _ := info then theorems := theorems + 1
    if name.toString.startsWith "_private." then
      privateHelpers := privateHelpers + 1
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
    logInfo m!"I1_AXIOMS {name}: {axioms}"
  if declarations.size == 0 || theorems == 0 then
    throwError "Empty lane axiom audit"
  logInfo m!"I1_LANE_AUDIT {modules.size} {declarations.size} {theorems} {privateHelpers}"
