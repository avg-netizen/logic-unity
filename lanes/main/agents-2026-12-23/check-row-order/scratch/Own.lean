import LogicUnity.CrossRepo.GeminiCrossRootRowOrder
import LogicUnity.CrossRepo.RoadCrossRootOpsTerm
/-! Second reading of `GeminiCrossRootRowOrder`. Scratch, no module. -/
namespace LogicUnity.CrossRepo.CheckRowOrder
open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Plain (InChain inChain_iff)
open LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore
open LogicUnity.CrossRepo.GeminiCrossRootRowOrder
open Alexander313.Carlson (coreBound)
open scoped Ordinal

/-- The six tapes are valid. -/
theorem all_valid : Valid P2 ∧ Valid P3 ∧ Valid E4 ∧ Valid F4 ∧ Valid P_cap ∧ Valid Q_cls := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> exact valid_iff_syntax.mpr (by decide +kernel)

/-- **They are not all reached from the chain**: this does not touch `lift_rank`. -/
theorem not_chain : ¬ (InChain P2 ∧ InChain P3) ∧ ¬ (InChain E4 ∧ InChain F4) := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨-,-,-,-,-,-,-,nv,r,r',l,e,-⟩ := ordZ_pairA_fails
    exact absurd (lift_rank (inChain_iff.mp a) (inChain_iff.mp b) r r' limit_core ((noV_iff b).mp nv) ((embeds_iff a b).mp e)) (not_le.mpr l)
  · rintro ⟨a,b⟩
    obtain ⟨-,-,-,-,-,-,-,nv,r,r',l,e,-⟩ := ordZ_pairB_fails
    have h : (2:Ordinal.{0}) < coreBound := lt_of_le_of_lt (by
      calc (2:Ordinal.{0}) ≤ ω := (Ordinal.natCast_lt_omega0 2).le
        _ ≤ ω^ω := Ordinal.right_le_opow _ Ordinal.one_lt_omega0) limit_core
    exact absurd (lift_rank (inChain_iff.mp a) (inChain_iff.mp b) r r' h ((noV_iff b).mp nv) ((embeds_iff a b).mp e)) (not_le.mpr l)

/-- **A sentence of the header is wrong**: on `P_cap` the raw depths do satisfy the condition of `gap_rows`. -/
theorem goal_gr : Nest.Gr (goalDep P_cap) P_cap.length where
  root := by
    have h : ∀ i ∈ List.range 13, 3 ≤ i → goalDep P_cap 2 < goalDep P_cap i := by decide +kernel
    exact fun i a b => h i (List.mem_range.mpr (Nat.lt_succ_of_le (le_trans b (by decide +kernel)))) a
  one := by
    have h : ∀ i ∈ List.range 12, 2 ≤ i → goalDep P_cap (i+1) ≤ goalDep P_cap i + 1 := by decide +kernel
    exact fun i a b => h i (List.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i) (le_trans b (by decide +kernel)))) a

/-- **What is lost there**: row 11 points to row 7, but its parent in the tree used is row 4. -/
theorem pointer_lost : goal P_cap 11 = 7 ∧ Nest.Par (stackDep P_cap) 4 11 := by
  refine ⟨by decide +kernel,by omega,by decide +kernel,?_⟩
  have h : ∀ r ∈ List.range 12, 4 < r → stackDep P_cap 4 < stackDep P_cap r := by decide +kernel
  exact fun r a b => h r (List.mem_range.mpr (by omega)) a

/-- A valid tape with three rows. -/
def T3 : Pat := base ++ [([1,2,3,4],1)]
/-- **The relation is not total**: neither of two valid tapes lies below the other. -/
theorem not_total : Valid T3 ∧ Valid P2 ∧ ¬ StackGapRel T3 P2 ∧ ¬ StackGapRel P2 T3 := by
  refine ⟨valid_iff_syntax.mpr (by decide +kernel),all_valid.1,?_,?_⟩
  · rintro ⟨-,-,f,M⟩
    have a := M.num 3 le_rfl (by decide +kernel)
    have b := M.mono 2 3 le_rfl (by omega) (by decide +kernel)
    have c := M.le 3 (by omega) (by decide +kernel)
    have h : ∀ k ∈ List.range 5, 2 < k → ¬ formLbl T3 3 ≤ formLbl P2 k := by decide +kernel
    have e : P2.length = 4 := rfl
    rw [M.two] at b
    exact h (f 3) (List.mem_range.mpr (by omega)) b a
  · rintro ⟨-,-,f,M⟩
    have a := M.mono 2 3 le_rfl (by omega) (by decide +kernel)
    have b := M.mono 3 4 (by omega) (by omega) (by decide +kernel)
    have c := M.le 4 (by omega) (by decide +kernel)
    have e : T3.length = 3 := rfl
    rw [M.two] at a
    omega
/-- The four tapes with four rows lie in all classes but the recursive one. -/
theorem in_classes (c : Count.Cla) (h : c ≠ .tree) : c.In P2 ∧ c.In P3 ∧ c.In E4 ∧ c.In F4 := by
  have m : ∀ P, OrdZ P → c.In P := (Main.classes_map .ordZ c).mpr (by revert h; revert c; decide)
  exact ⟨m _ P2_in_ordZ_and_rank.1,m _ P3_in_ordZ_and_rank.1,m _ E4_in_ordZ_and_rank.1,m _ F4_in_ordZ_and_rank.1⟩
end LogicUnity.CrossRepo.CheckRowOrder
#print axioms LogicUnity.CrossRepo.CheckRowOrder.in_classes
#print axioms LogicUnity.CrossRepo.CheckRowOrder.all_valid
#print axioms LogicUnity.CrossRepo.CheckRowOrder.not_chain
#print axioms LogicUnity.CrossRepo.CheckRowOrder.goal_gr
#print axioms LogicUnity.CrossRepo.CheckRowOrder.pointer_lost
#print axioms LogicUnity.CrossRepo.CheckRowOrder.not_total
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.ordZ_pairB_universal_fails
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.treeBase_stackGap_not_rank_monotone
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.stackGapRowRel_wqo
#print axioms LogicUnity.CrossRepo.GeminiCrossRootRowOrder.stackGapRowRel_decidable
