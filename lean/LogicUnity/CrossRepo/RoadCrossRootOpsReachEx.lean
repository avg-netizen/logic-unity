import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootMainOrder
/-!
# CROSS-ROOT: tapes with a rank outside `OrdA`

* **`farQ_rank`**: the tape `farQ` (13 rows), which a call reaches from `farP` in `OrdW`, has the rank `ε_(C+2)`; `farP` has `ε_(C+ω)`. `farQ` is valid and outside `OrdA`.
* **`sevenT_spec`**: a valid stable tape with 7 rows outside `OrdA` with the rank `ω^ω^3`. `eightT_spec`: one with 8 rows and the rank `ε₀`.

Ranks come from the jump theorems for blocks (`Block.next`, `Block.advance`, `Block.diagonal_rank`), membership from finished searches in the kernel. No limit clause is decided here.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
namespace Count
variable {P Q U : Pat} {x : O} {k : ℕ}

/-- The rank of a wide block, from a run of its reader. -/
theorem rank_run {t : Wide.Tm} (h : Comp.rdP U = some t) : Block U ((ω:O)^t.val) := by
  rw [← Comp.rdF_plain,Wide.rdF_eq] at h
  exact (Wide.rdX_reads h).2

/-! ## `farQ` -/

/-- The rows of a tape with nine rows and the rank C, without the stem. -/
def coreU : Pat := [([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([3,5,6,7],1),([3,5,6,7,8],2),([6,7,8,9],1),([0,1,2,7,9,10],3)]
theorem core_index : ε_ coreBound = coreBound := core_epsilon
theorem wide_run (h : (Comp.rdP U).isSome = true) : Wide.WideT U := Wide.wideT_rdF.mp (by rw [Comp.rdF_plain]; exact h)
theorem coreU_wide : Wide.WideT coreU := wide_run (by decide +kernel)
theorem farP_wide : Wide.WideT (farP.drop 3) := wide_run (by decide +kernel)
theorem coreU_block : Block coreU (ε_ coreBound) := by
  have h := rank_run (U:=coreU) (t:=.at .sd .z) (by decide +kernel)
  have e : (Wide.Tm.at .sd .z).val = ε_ coreBound := by rw [core_index]; exact add_zero _
  rwa [e,omega0_opow_epsilon] at h
/-- **`farP` has the rank `ε_(C+ω)`.** -/
theorem farP_rank : HasRankRaw farP (ε_ (coreBound+ω)) := by
  have h := rank_run (U:=farP.drop 3) (t:=.at (.ix (.at .sd (.pw (.pw .z .z) .z))) .z) (by decide +kernel)
  have e : (Wide.Tm.at (.ix (.at .sd (.pw (.pw .z .z) .z))) .z).val = ε_ (coreBound+ω) := by simp [Wide.Tm.val,Wide.At.val]
  rw [e,omega0_opow_epsilon] at h
  exact h.rank
/-- **`farQ` has the rank `ε_(C+2)`**: the block of C and two ε-jumps. -/
theorem farQ_block : Block (farQ.drop 3) (ε_ (coreBound+2)) := by
  have h := coreU_block.next.next
  rwa [add_assoc,one_add_one_eq_two] at h
theorem farQ_rank : HasRankRaw farQ (ε_ (coreBound+2)) := farQ_block.rank
/-- The first eleven rows: one jump. They are outside `OrdA` too. -/
theorem farR_block : Block ((farQ.take 11).drop 3) (ε_ (coreBound+1)) := coreU_block.next
theorem farR_out : ¬ Wide.OrdA (farQ.take 11) := inA_none (k:=8) (by decide +kernel)
theorem farR_reach : Reaches farQ (farQ.take 11) :=
  RawStablePrefixAccess.complete_prefix_reached farQ_block.root.valid farQ_block.root.stable ⟨_,farQ_rank⟩ (by decide) (by decide)
/-- **A valid tape with a rank outside `OrdA`**, reached from a tape of `OrdW` by one call. -/
theorem farQ_spec : Valid farQ ∧ HasRankRaw farQ (ε_ (coreBound+2)) ∧ ¬ Wide.OrdA farQ ∧ Wide.OrdW farP ∧ HasRankRaw farP (ε_ (coreBound+ω)) ∧ rawStep farP 0 = some farQ :=
  ⟨farQ_block.root.valid,farQ_rank,farQ_out,farP_in,farP_rank,farP_call.2⟩

/-! ## Small tapes -/

/-- The rows of a tape with six rows and the rank ω³, without the stem. -/
def cubeU : Pat := [([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([4,5,6,7],1)]
/-- A call by rule 5 to a tape over a block, backwards. -/
theorem block_back {W : Pat} (l : Linked U) (v : Valid (stem++U)) (s : Stable (stem++U)) (c : Raw.case (stem++U) = .M) (e : M (stem++U) = some (stem++W)) (h : Block W x) : Block U x :=
  have r := HasRankRaw.trans c e h.rank
  ⟨l,⟨v,s,noDel_move c e h.root.free,_,r⟩,r⟩
theorem cubeU_block : Block cubeU ((ω:O)^(3:O)) := by
  have h := rank_run (U:=[([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([0,1,2,3,6,7],3)]) (t:=.pw .z (.pw .z (.pw .z .z))) (by decide +kernel)
  have e : (Wide.Tm.pw .z (.pw .z (.pw .z .z))).val = 3 := by
    simp only [Wide.Tm.val,opow_zero,add_zero]; norm_num
  rw [e] at h
  exact block_back (fun r m => (formOK_iff).mp (List.all_eq_true.mp (by decide : cubeU.all formOK = true) r m)) (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide) h
/-- Seven rows. -/
def sevenT : Pat := base ++ [([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([4,5,6,7],1),([3,4,7,8],1)]
/-- Eight rows. -/
def eightT : Pat := sevenT ++ [([0,1,2,7,8,9],3)]
theorem seven_block : Block (sevenT.drop 3) ((ω:O)^(ω:O)^(3:O)) := by
  have h := cubeU_block.diagonal_rank (by decide)
  have e : ((ω:O)^(3:O))^((ω:O)^(3:O)) = (ω:O)^(ω:O)^(3:O) := by
    rw [← opow_mul]
    congr 1
    have : (ω:O)^(3:O) = ω*(ω:O)^(2:O) := by rw [← opow_one_add]; norm_num
    rw [this,← mul_assoc,show (3:O) = ((3:ℕ):O) from rfl,natCast_mul_omega0 (by norm_num)]
  rwa [e] at h
/-- **Seven rows suffice**: valid, stable, with the rank `ω^ω^3`, outside `OrdA`. -/
theorem sevenT_spec : sevenT.length = 7 ∧ Valid sevenT ∧ Stable sevenT ∧ HasRankRaw sevenT ((ω:O)^(ω:O)^(3:O)) ∧ ¬ Wide.OrdA sevenT :=
  ⟨rfl,seven_block.root.valid,seven_block.root.stable,seven_block.rank,inA_none (k:=8) (by decide +kernel)⟩
theorem eight_block : Block (eightT.drop 3) (ε₀ : O) := by
  have o : (ω:O) ≤ (ω:O)^(3:O) := left_le_opow _ (by norm_num)
  have h := cubeU_block.advance o
  have e : endHeight ((ω:O)^(3:O)) = (ε₀ : O) := by
    have g : (ω:O)^(3:O) < ε₀ := by
      have := (isNormal_opow one_lt_omega0).strictMono (show (3:O) < ε₀ from (natCast_lt_omega0 3).trans (omega0_lt_epsilon 0))
      simpa using this
    rw [end_spec o]
    exact le_antisymm (nfp_le_fp (isNormal_opow one_lt_omega0).monotone (Order.succ_le_iff.mpr g) (omega0_opow_epsilon 0).le)
      (epsilon_zero_le_of_omega0_opow_le (nfp_fp (isNormal_opow one_lt_omega0) _).le)
  rwa [e] at h
/-- With eight rows: the rank `ε₀`. -/
theorem eightT_spec : eightT.length = 8 ∧ Valid eightT ∧ Stable eightT ∧ HasRankRaw eightT ε₀ ∧ ¬ Wide.OrdA eightT ∧ Reaches eightT sevenT :=
  ⟨rfl,eight_block.root.valid,eight_block.root.stable,eight_block.rank,inA_none (k:=8) (by decide +kernel),
    RawStablePrefixAccess.complete_prefix_reached (P:=eightT) (k:=7) eight_block.root.valid eight_block.root.stable ⟨_,eight_block.rank⟩ (by decide) (by decide)⟩
end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
