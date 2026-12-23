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
  exact or_congr Iff.rfl ⟨fun h => ⟨_,h⟩,fun ⟨_,e,h⟩ => ⟨by rw [e]; rfl,by rw [e]; exact h⟩⟩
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

/-! ## Short tapes that separate -/

/-- Five rows: in `OrdK`, not in `OrdW`. -/
def sepK : Pat := base ++ [([0,1,2,3,4],2),([0,1,3,4,5],2),([3,5,6],1)]
/-- Seven rows: in `OrdC`, neither in `OrdK` nor in `OrdW`. -/
def sepC : Pat := base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([3,5,6,7],1),([0,1,2,3,5,6,7,8],3)]

theorem sepK_spec : OrdK sepK ∧ ¬ Wide.OrdW sepK := ⟨Tool.inK_yes (k:=5) (by decide +kernel),inW_no (k:=8) (by decide +kernel)⟩
theorem sepC_spec : OrdC sepC ∧ ¬ OrdK sepC ∧ ¬ Wide.OrdW sepC :=
  ⟨inC_yes (k:=2) (by decide +kernel),Tool.inK_no (k:=3) (by decide +kernel),inW_no (k:=3) (by decide +kernel)⟩

/-! ## The table -/

/-- The seven classes. -/
inductive Cla | tree | ordZ | ordP | ordW | ordK | ordC | ordA
  deriving DecidableEq, Fintype
def Cla.In : Cla → Pat → Prop
  | .tree => TreeIn
  | .ordZ => OrdZ
  | .ordP => OrdP
  | .ordW => Wide.OrdW
  | .ordK => OrdK
  | .ordC => OrdC
  | .ordA => Wide.OrdA
/-- The table: is the first contained in the second? -/
def Cla.sub : Cla → Cla → Bool
  | .tree, _ => true
  | _, .tree => false
  | .ordZ, _ => true
  | .ordP, .ordP | .ordP, .ordW | .ordP, .ordC | .ordP, .ordA => true
  | .ordW, .ordW | .ordW, .ordA => true
  | .ordK, .ordK | .ordK, .ordC | .ordK, .ordA => true
  | .ordC, .ordC | .ordC, .ordA => true
  | .ordA, .ordA => true
  | _, _ => false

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

/-- **Every yes of the table.** -/
theorem sub_in : ∀ a b : Cla, a.sub b = true → a.In P → b.In P := by
  have za : OrdZ P → OrdP P := OrdZ.toP
  have pw : OrdP P → Wide.OrdW P := Wide.ordP_ordW
  have pc : OrdP P → OrdC P := OrdP.toC
  have zk : OrdZ P → OrdK P := OrdZ.toK
  have kc : OrdK P → OrdC P := OrdK.toC
  have wa : Wide.OrdW P → Wide.OrdA P := Wide.OrdW.toA
  have ca : OrdC P → Wide.OrdA P := Wide.OrdC.toA
  have tz : TreeIn P → OrdZ P := tree_in
  intro a b s h
  cases a <;> cases b <;> first | (cases s; done) | (simp only [Cla.In] at h ⊢; solve_by_elim (maxDepth := 6))
end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
