import LogicUnity.CrossRepo.RoadCrossRootOpsArith

/-!
# CROSS-ROOT: examples for the canonical tape and the arithmetic of the joint class

* `four_short`: a tape of `OrdZ` with 5 rows and rank 4 whose canonical tape has 6 rows. So `canonZ` is not of least length.
* `power_short`: the same at rank `ω^ω`, 4 rows against 5.
* `square_leaves`: the class contains a tape whose square is a valid ranked tape but no rank of the class.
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
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te childOf childOf_iff)
variable {P Q : Pat} {x : O} {t : Te Ix}

theorem back_same (v : Valid P) (n : Nz t) (i : InZ t) (c : childOf P = some (tapeZ t)) (k : Raw.case P ≠ .successor) :
    ∃ p : OrdZ P, HasRankRaw P (vl t) ∧ canonZ P p = tapeZ t := by
  have u := childOf_iff.mp c
  have p : OrdZ P := .back (tapeZ_in n i) v u
  have r := unary_rank u (tapeZ_rank t).2
  rw [if_neg k] at r
  exact ⟨p,r,by rw [canonZ,termZ_unique p n r]⟩

def fourP : Pat := stem ++ [([0,1,2,4,5],2),([3,5,6],1)]

/-- **Rank 4 with 5 rows; the canonical tape has 6.** -/
theorem four_short : ∃ p : OrdZ fourP, HasRankRaw fourP 4 ∧ fourP.length = 5 ∧ (canonZ fourP p).length = 6 := by
  obtain ⟨p,r,e⟩ := back_same (P:=fourP) (t:=numT 4) (valid_iff_syntax.mpr (by decide)) (numT_spec 4).1
    ((inzB_iff (numT_spec 4).1).mp (by decide)) (by decide) (by decide)
  rw [(numT_spec 4).2] at r
  exact ⟨p,by exact_mod_cast r,rfl,by rw [e]; decide⟩

def powP : Pat := stem ++ [([2,3,4,5],1)]

/-- The term of ω^ω. -/
def omT : Te Ix := Te.pow (Te.pow Te.one)

theorem omT_spec : Nz omT ∧ vl omT = (ω:O)^(ω:O) := by
  obtain ⟨a,b⟩ := Te.one_spec (κ:=Ix.pos)
  obtain ⟨c,d⟩ := Te.pow_spec a
  obtain ⟨e,f⟩ := Te.pow_spec c
  exact ⟨e,by rw [omT,vl,f,d,b,opow_one]⟩

/-- **Rank ω^ω with 4 rows; the canonical tape has 5.** -/
theorem power_short : ∃ p : OrdZ powP, HasRankRaw powP ((ω:O)^(ω:O)) ∧ powP.length = 4 ∧ (canonZ powP p).length = 5 := by
  let P1 : Pat := stem ++ [([0,1,2,3,4,5],3),([0,1,2,3,4,5,6],3)]
  let P2 : Pat := stem ++ [([0,1,2,3,4,5],3),([3,4,5,6],1)]
  have i : InZ omT := inz_low (omT_spec.2.trans_lt (powerLimit_omega (omega0_lt_epsilon _)))
  obtain ⟨p2,r2,_⟩ := back_same (P:=P2) (t:=omT) (valid_iff_syntax.mpr (by decide)) omT_spec.1 i (by decide) (by decide)
  have u1 : Unary P1 P2 := childOf_iff.mp (by decide)
  have u0 : Unary powP P1 := childOf_iff.mp (by decide)
  have p1 : OrdZ P1 := .back p2 (valid_iff_syntax.mpr (by decide)) u1
  have p : OrdZ powP := .back p1 (valid_iff_syntax.mpr (by decide)) u0
  have r1 := unary_rank u1 r2
  rw [if_neg (by decide)] at r1
  have r := unary_rank u0 r1
  rw [if_neg (by decide)] at r
  refine ⟨p,by rwa [omT_spec.2] at r,rfl,?_⟩
  rw [canonZ,termZ_unique p omT_spec.1 r]
  decide

/-- **Some square leaves the class**: `mulZ P p P p` is valid and has the rank `x*x`, but no tape of `OrdZ` has this rank. -/
theorem square_leaves : ∃ (P : Pat) (p : OrdZ P) (x : O), HasRankRaw P x ∧ Valid (mulZ P p P p) ∧
    HasRankRaw (mulZ P p P p) (x*x) ∧ ¬ OrdZ (mulZ P p P p) ∧ ¬ RankIn (x*x) := by
  have ok : (pureD .seed).Ok := pureD_ok ⟨trivial,trivial,trivial⟩
  have att : Att (pureD .seed) := (heldBS_iff _).mp rfl
  have p : OrdZ (stem ++ tapeW (pureD .seed)) := tapeW_ordZ ok att
  have r := (tapeW_reads ok).block.rank
  have big : powerLimit ≤ (pureD .seed).rank := by
    by_contra c
    obtain ⟨f,e,_⟩ := att_of_low ok (not_le.mp c)
    cases e
  have o := square_out ⟨_,p,r⟩ big
  obtain ⟨v,q⟩ := mulZ_rank p p r r
  exact ⟨_,p,_,r,v,q,fun h => o ⟨_,h,q⟩,o⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
