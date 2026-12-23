import LogicUnity.CrossRepo.RoadCrossRootOpsCountLoose
import LogicUnity.CrossRepo.RoadCrossRootWqoXout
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff unLift unLift_lift)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)
open Joint (JointInput)
open RawBLPWellFormed RawCompletionPrefix
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_domain)
namespace Count
open Wide (OrdA)
variable {P Q U : Pat} {k n : ℕ}

/-! ## Tests that the kernel can run -/

/-- The test for wide blocks, without sorting. -/
def wideKB (U : Pat) : Bool := (Wide.blk (Wide.btab (Wide.allS (2^(U.length+8)) [U] []).reverse) U).isEmpty.not
theorem wideKB_iff : wideKB U = true ↔ Wide.WideT U := by
  obtain ⟨p,q⟩ := Wide.blk_spec (Wide.btab_ok (Wide.allS (2^(U.length+8)) [U] []).reverse) U
  unfold wideKB
  constructor
  · intro h
    cases hl : Wide.blk (Wide.btab (Wide.allS (2^(U.length+8)) [U] []).reverse) U with
    | nil => rw [hl] at h; cases h
    | cons u l =>
      obtain ⟨A,e,x⟩ := (p u (by rw [hl]; exact List.mem_cons_self)).1
      exact ⟨A,e,by rw [x]; rfl⟩
  · rintro ⟨B,e,x⟩
    obtain ⟨t,x⟩ := Option.isSome_iff_exists.mp x
    obtain ⟨L,m,_⟩ := q B t e x
    cases hl : Wide.blk (Wide.btab (Wide.allS (2^(U.length+8)) [U] []).reverse) U with
    | nil => rw [hl] at m; cases m
    | cons u l => rfl
theorem wideKB_eq : wideKB = fun U => (Wide.rdF U).isSome := funext fun U => Bool.eq_iff_iff.mpr (wideKB_iff.trans Wide.wideT_rdF.symm)

def leafWS (P : Pat) : Bool := (noteFor P).isSome || (decide (P = stem ++ P.drop 3) && wideKB (P.drop 3))
theorem leafWS_eq : leafWS = Wide.leafWB := by
  funext P
  refine Bool.eq_iff_iff.mpr ?_
  rw [Wide.leafWB,Wide.leafW_iff,leafWS,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,noteFor_domain,wideKB_iff]
  exact or_congr Iff.rfl ⟨fun h => ⟨_,h⟩,fun ⟨_,e,h⟩ => by subst e; exact ⟨rfl,h⟩⟩
theorem inW_no (h : askB leafWS k P = some false) : ¬ Wide.OrdW P := fun c => askB_cls (Wide.clsW_iff.mpr c) k (leafWS_eq ▸ h)
theorem inW_yes (h : askB leafWS k P = some true) : Wide.OrdW P := Wide.clsW_iff.mp (askB_in k (leafWS_eq ▸ h))

def leafPS (P : Pat) : Bool := (Tool.leafPR Tool.reader P).isSome
theorem inP_no (h : askB leafPS k P = some false) : ¬ OrdP P := fun c => askB_cls (clsP_iff.mpr c) k ((show leafPS = leafPB from Tool.leafPR_B) ▸ h)
theorem inP_yes (h : askB leafPS k P = some true) : OrdP P := clsP_iff.mp (askB_in k ((show leafPS = leafPB from Tool.leafPR_B) ▸ h))

/-- `leafAS` with the test above. -/
def leafAT (P : Pat) : Bool := Tool.leafKR Tool.reader P ||
  (decide (P = stem ++ P.drop 3) && blkS (fun U => Wide.leafBF U || wideKB U) ((P.drop 3).length+1) (P.drop 3))
theorem leafAT_eq : leafAT = leafAS := by unfold leafAT leafAS; rw [wideKB_eq]; rfl
theorem inA_none (h : askB leafAT k P = some false) : ¬ Wide.OrdA P := inA_no (leafAT_eq ▸ h)
theorem inA_yes (h : askB leafAT k P = some true) : Wide.OrdA P := Wide.clsA_iff.mp (askB_in k (leafAS_eq ▸ leafAT_eq ▸ h))

/-! ## The table -/

/-- The seven classes. -/
inductive Cla | tree | z | p | w | k | c | a
  deriving DecidableEq, Fintype
namespace Cla
def In : Cla → Pat → Prop
  | tree => TreeIn
  | z => OrdZ
  | p => OrdP
  | w => Wide.OrdW
  | k => OrdK
  | c => OrdC
  | a => Wide.OrdA
/-- The table: is the first contained in the second? -/
def sub : Cla → Cla → Bool
  | tree, _ => true
  | z, tree => false
  | z, _ => true
  | p, tree | p, z | p, k => false
  | p, _ => true
  | w, w | w, a => true
  | w, _ => false
  | k, k | k, c | k, a => true
  | k, _ => false
  | c, c | c, a => true
  | c, _ => false
  | a, a => true
  | a, _ => false
end Cla
open Cla

theorem tree_in (h : TreeIn P) : OrdZ P := by
  obtain ⟨U,rfl,h⟩ := h
  exact .base h
theorem base_no_tree : ¬ TreeIn base := by
  rintro ⟨U,e,_⟩
  have := congrArg List.length e
  rw [List.length_append] at this
  have : stem.length = 3 := rfl
  have : base.length = 2 := rfl
  omega

end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
