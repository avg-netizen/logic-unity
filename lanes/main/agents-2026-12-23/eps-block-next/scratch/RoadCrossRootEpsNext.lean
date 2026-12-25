import LogicUnity.CrossRepo.RoadCrossRootOpsNames
import LogicUnity.CrossRepo.RoadCrossRootUniqImage
/-!
# CROSS-ROOT: the first epsilon number above C

`C = coreBound = ε_C`, so the first epsilon number above C is `ε_(C+1)` (`next_least`). It is the rank of the block `nextU` with seven rows (ten with the stem): the block of C and one ε-jump (`nextU_block`). This is the older `BOPath.Above.Product.next_block`, with the rows written out; `next_not_desc` and `next_not_chain` show that neither of the two known families `blocks_desc`, `blocks_chain` contains it. The standard table `tabS` of the operations on names already lists this block (`tabS_next`, `nextU_cone`).

Only this one number is treated. Existence of a block for every epsilon number from C to the height is `GeminiCrossRootEpsBlocks.blocksAbove`; it is not used here.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

theorem core_lt : (coreBound:O) < ε_ (coreBound+1) :=
  core_epsilon.symm.trans_lt (epsilon_jump.normal.strictMono (lt_add_one _))

/-- **`ε_(C+1)` is the first epsilon number above C.** -/
theorem next_least : IsLeast {e : O | coreBound < e ∧ (ω:O)^e = e} (ε_ (coreBound+1)) := by
  refine ⟨⟨core_lt,omega0_opow_epsilon _⟩,fun e h => ?_⟩
  obtain ⟨a,rfl⟩ := eps_index h.2
  have l : ε_ coreBound < ε_ a := core_epsilon.trans_lt h.1
  exact epsilon_jump.normal.strictMono.monotone (Order.add_one_le_of_lt (epsilon_jump.normal.strictMono.lt_iff_lt.mp l))

/-- The seven rows after the stem. -/
def nextU : Pat := [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,9,10,11],3)]
theorem nextU_eq : nextU = Product.advance factorRows := by decide
/-- **Its block, written out.** -/
theorem nextU_block : Block nextU (ε_ (coreBound+1)) := by
  rw [nextU_eq]; exact next_block

/-- The sums in well-formed descriptions of the second form are limits. -/
theorem pos_limit : ∀ (c : Cnf), Pos c → c ≠ [] → Order.IsSuccLimit (cnfVal εF c)
  | [], _, h => absurd rfl h
  | (o,e)::t, p, _ => by
    have q : 0 < optExp εF o e := by
      cases o with
      | none => exact p e List.mem_cons_self
      | some w => exact (Expr.val_pos epsilon_jump w).trans_le le_self_add
    rw [cnfVal_cons]
    by_cases ht : t = []
    · subst ht
      change Order.IsSuccLimit ((ω:O)^optExp εF o e + 0)
      rw [add_zero]
      exact isSuccLimit_opow_left isSuccLimit_omega0 q.ne'
    · exact Ordinal.isSuccLimit_add _ (pos_limit t (fun e m => p e (List.mem_cons_of_mem _ m)) ht)

/-- It is not the rank of a well-formed description, so `blocks_desc` does not give it. -/
theorem next_not_desc : ¬ ∃ D : Desc, D.Ok ∧ D.rank = ε_ (coreBound+1) := by
  rintro ⟨D,ok,e⟩
  cases D with
  | low f =>
    have e := epsilon_jump.normal.strictMono.injective e
    exact absurd ((nonote_repr_lt_coreBound f).trans (lt_add_one _)) (by rw [e]; exact lt_irrefl _)
  | idx c =>
    have e : cnfVal εF c = coreBound+1 := epsilon_jump.normal.strictMono.injective e
    obtain ⟨w,f,t,q⟩ := ok.2.2
    have l := pos_limit c ok.2.1 (by rw [q]; simp)
    rw [e] at l
    exact absurd l (Order.not_isSuccLimit_add_one _)

/-- It is not a rank of the chain, so `blocks_chain` does not give it. -/
theorem next_not_chain : ¬ ∃ n, Calc.zr εF (n+1) = ε_ (coreBound+1) := by
  rintro ⟨n,e⟩
  have f : ε_ (Calc.zr εF (n+1)) = Calc.zr εF (n+1) := zr_fixed epsilon_jump n
  have h : Calc.zr εF (n+1) = coreBound+1 := epsilon_jump.normal.strictMono.injective (f.trans e)
  have p := isPrincipal_add_omega0_opow (ε_ ((coreBound:O)+1))
  rw [omega0_opow_epsilon] at p
  have l : (coreBound:O)+1 < ε_ (coreBound+1) := p core_lt (one_lt_omega0.trans (omega0_lt_epsilon _))
  rw [← e,h] at l
  exact lt_irrefl _ l

/-- **The program `tabS` writes this block**: at the place 284 (digit code 3, budget 4). -/
theorem tabS_next : tabS 284 = nextU := by decide +kernel

/-- So the operations on names may use it: its ε-jump lies in the cone of the chain. -/
theorem nextU_cone : ∃ n, RawLiteralReach.Reaches (family epsStep n) (stem++Product.advance nextU) := by
  obtain ⟨_,n,_,r⟩ := tabS_ok 284
  exact ⟨n,tabS_next ▸ r⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext.next_least
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext.nextU_block
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext.next_not_desc
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext.next_not_chain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext.tabS_next
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext.nextU_cone
