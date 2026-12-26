import LogicUnity.CrossRepo.CodexCrossRootAdvance
import LogicUnity.CrossRepo.RoadCrossRootJump
import LogicUnity.CrossRepo.RoadCrossRootNamesMoreB
import LogicUnity.CrossRepo.RoadCrossRootOpsReachComp

namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawAffineTransient RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Words PointerCover.Stack BOPath.Above.Product
open RoadCrossRoot.Calc (reach_pre)
open RoadCrossRoot.Calc.Gen (pairK pairK_F pairK_K pair_core pairR pair_cover pairR_in pair_nest prefix_lt)
open RoadCrossRoot (family rootAt)
open RoadCrossRoot.Walk
open RoadCrossRoot.Calc.Gen.Shape RoadCrossRoot.Calc.Gen.Shape.Kd
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open scoped Ordinal

open RoadCrossRoot.Comp (goes reach_goes goes_reach dec)
open RoadCrossRoot.Calc.Gen (seed_calls seed_root)
open RoadCrossRoot.Compose (AtomsOk)
open RoadCrossRoot.Compose.EpsTab (tabU tabU_ok)
open RoadCrossRoot.Open (Names NamesC NamesA)
set_option synthInstance.maxSize 2000
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

private abbrev O := Ordinal.{0}
variable {g h : ℕ → Kd} {n m a b d i j W st en : ℕ} {x y z : O} {U P : Pat}

/-- Selecting a first call of the fixed seed. This form uses only literal tape
instructions. In particular, it does not need to search the ordinal ranks. -/
def source (k : ℕ) : Pat := (rawStep (tape rootKd 8) k).getD []

theorem source_eq (k : ℕ) : source k = pairR (2^(k+1)) := by
  rw [source,seed_calls]; rfl

theorem source_covers (b : ℕ) : Reaches (source b) (pairR b) := by
  rw [source_eq]
  have lt : b < 2^(b+1) := (Nat.lt_two_pow_self (n:=b)).trans
    (Nat.pow_lt_pow_right (by omega) (by omega))
  refine reach_pre (seed_root.child (seed_calls b)) ?_ (by simp [pairR]; omega)
  unfold pairR
  rw [← tape_take (g:=pairK) (m:=5+2*b) (n:=5+2*2^(b+1)) (by omega)]
  exact List.take_prefix _ _

@[rcomp] theorem c_source : Computable source := by
  change Computable fun k : ℕ => (rawStep (tape rootKd 8) k).getD []
  comp
@[rcomp] theorem c_lastRef : Computable lastRef := by
  change Computable fun P : Pat => fromEnd (P[P.length-1]?.getD ([],0)).1 3
  comp

/-- A certificate consists of U, a reversed walk and a first call index.
Any failed test returns the same known epsilon block. -/
def check (p : Pat × List ℕ × ℕ) : Pat :=
  if goes (source p.2.2) p.2.1 (stem ++ Product.advance p.1) = true ∧
    5 ≤ lastRef (stem ++ p.1) ∧ (stem ++ p.1).take 4 = tape pairK 4
  then p.1 else tabU 0

@[rcomp] theorem c_check : Computable check := by
  unfold check
  comp

def lowTable (k : ℕ) : Pat := check ((dec k).getD ([],[],0))
theorem lowTable_computable : Computable lowTable := by
  unfold lowTable
  comp

theorem lowTable_ok : AtomsOk epsStep lowTable := by
  intro k
  unfold lowTable
  generalize (dec k).getD ([],[],0) = p
  unfold check
  split_ifs with h
  · obtain ⟨w,l,s⟩ := h
    rw [source_eq] at w
    obtain ⟨d,b⟩ := advance_test (goes_reach w) l s
    obtain ⟨j,wj⟩ := pairR_in (2^(p.2.2+1))
    exact ⟨d,j,b,wj.trans (goes_reach w)⟩
  · exact tabU_ok 0

theorem lowTable_all (lo : ε_ x < coreBound) : ∃ k, Block (lowTable k) (ε_ x) := by
  obtain ⟨U,b,r,w,l,s⟩ := advance_below lo
  obtain ⟨xs,h⟩ := reach_goes ((source_covers b).trans w)
  refine ⟨Encodable.encode (U,xs,b),?_⟩
  rw [lowTable,dec,Encodable.encodek]
  change Block (check (U,xs,b)) (ε_ x)
  rw [check,if_pos ⟨h,l,s⟩]
  exact r


open RoadCrossRoot.Compose.EpsTab (zipTab zipTab_comp zipTab_left zipTab_right zipTab_ok tabU_spec)
open RoadCrossRoot.Calc.Gen
open GeminiCrossRootNamesBridge (ComparesOn HasNameMulPow)

/-- A single computable table of blocks of epsilon rank, with reachable jumps,
covering *all* epsilon numbers below the chain height. -/
def fullTable : ℕ → Pat := zipTab lowTable tabU
theorem fullTable_spec : Computable fullTable ∧ AtomsOk epsStep fullTable ∧
    ∀ a : O, ε_ a < height (fun x : O => ε_ x) → ∃ k, Block (fullTable k) (ε_ a) := by
  refine ⟨zipTab_comp lowTable_computable tabU_spec.1,zipTab_ok lowTable_ok tabU_ok,fun a hi => ?_⟩
  rcases lt_or_ge (ε_ a) coreBound with l|l
  · obtain ⟨k,b⟩ := lowTable_all l
    exact ⟨2*k,by rw [fullTable,zipTab_left]; exact b⟩
  · obtain ⟨k,b⟩ := tabU_spec.2.2 a hi (.inr l)
    exact ⟨2*k+1,by rw [fullTable,zipTab_right]; exact b⟩

theorem jumpTab : RoadCrossRoot.Jump.JumpTab :=
  ⟨lowTable,lowTable_computable,lowTable_ok,fun _ _ h => lowTable_all h⟩

theorem namesC : RoadCrossRoot.Open.NamesC :=
  GeminiCrossRootNamesBridge.namesC_of_full_table ⟨fullTable,fullTable_spec⟩

theorem namesA : RoadCrossRoot.Open.NamesA := RoadCrossRoot.CtoA.namesA_of_namesC namesC
theorem namesB : Names Back.OrdB := RoadCrossRoot.More.namesB_of_namesC namesC
theorem namesJ : Names Entry.OrdJ := RoadCrossRoot.Jump.ordJ_of_table_top jumpTab
theorem nextP : RoadCrossRoot.NOrdE.NextP := (RoadCrossRoot.NOrdE.ordJ_iff.mp namesJ).2
theorem mulPow : HasNameMulPow := RoadCrossRoot.CtoA.mul_pow_of_namesC namesC
theorem comparesC : ComparesOn OrdC := GeminiCrossRootNamesBridge.namesC_iff_comparesOn.mp namesC
theorem comparesA : ComparesOn Wide.OrdA := GeminiCrossRootNamesBridge.namesA_iff_comparesOn.mp namesA

end LogicUnity.CrossRepo.CodexCrossRoot

