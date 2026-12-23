import LogicUnity.CrossRepo.RoadCrossRootTreeJoint

/-!
# CROSS-ROOT: rows whose parts are rows over mixed words, checked by the kernel
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
def sd : Tr := .leaf factorRows 0
def ins0 : Sp := .ins 0 sd sd
def ins1 : Sp := .ins 1 sd sd

/-- A closing over a word with the ε-step, a stage-0 step and a stage-1 step. -/
def mixT : Tr := .row .cls sd ins1 (.cat (.one .eps) (.cat (.one ins0) (.one ins1)))

/-- A closing whose base and coefficient are such closings. -/
def nestT : Tr := .row .cls mixT (.ins 1 sd mixT) (.cat (.one ins0) (.one (.ins 1 sd mixT)))

/-- An ε-word with such a closing as a letter. -/
def letT : Tr := .row .cls sd .eps (.put .eps mixT)

/-- A closing over the base `mixT`. -/
def upT : Tr := .row .cls mixT ins1 (.one ins1)
/-- The coefficient of the first step and the letter are far above the base, the seed. -/
def bigW : Wd := .cat (.one (.ins 0 sd mixT)) (.cat (.put ins0 upT) (.one ins1))
/-- The row over `bigW`, computed over its largest part. -/
def bigT : Tr := .big .cls sd upT ins1 bigW

theorem bigT_desc : bigT.desc.isSome = true := by decide +kernel

/-- Over the base itself the word has no sum. -/
theorem bigT_not_small : (Tr.row .cls sd ins1 bigW).desc = none := by decide +kernel

theorem mixT_desc : mixT.desc.isSome = true := by decide +kernel
theorem nestT_desc : nestT.desc.isSome = true := by decide +kernel
theorem letT_desc : letT.desc.isSome = true := by decide +kernel

/-- The descriptions are compared by the kernel: the letter row is larger than the letter, and
the nested row is larger still. -/
theorem order : (mixT.desc.bind fun D => letT.desc.map fun E => cmpG D E) = some .lt ∧
    (letT.desc.bind fun D => nestT.desc.map fun E => cmpG D E) = some .lt := by
  constructor <;> decide +kernel

theorem nestT_in : TreeIn (stem ++ nestT.rows) := ⟨_,rfl,nestT,rfl,nestT_desc⟩

theorem nestT_target : ∃ x, Target (stem ++ nestT.rows) x := by
  obtain ⟨N,t⟩ := treeC_settles nestT_in
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (t N le_rfl)
  obtain ⟨x,rx,d⟩ := treeC_sound e
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp nestT_desc
  exact ⟨x,(nestT.reads h).block.root.valid,rx,denotesE_lt epsilon_jump d⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
