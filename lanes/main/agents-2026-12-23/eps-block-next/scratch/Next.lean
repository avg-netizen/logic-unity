import LogicUnity.CrossRepo.RoadCrossRootOpsNames
import LogicUnity.CrossRepo.RoadCrossRootUniqImage
/-!
# CROSS-ROOT: the first epsilon number above C

`C = coreBound = ε_C`, so the first epsilon number above C is `ε_(C+1)` (`next_least`). It is the rank of the block `nextU` with seven rows (ten with the stem): the block of C and one ε-jump (`nextU_block`). This follows from `Block.next`, which is older; `next_not_desc` and `next_not_chain` show that neither of the two known families `blocks_desc`, `blocks_chain` contains it. The standard table `tabS` of the operations on names already lists a block of this rank (`next_in_table`).

Only this one number is treated; the open statement `BlocksAbove` is not.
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
def nextU : Pat := [([0,1,2,3,4,5],3),([3,4,5,6],1),([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3),([3,4,9,10],1),([0,1,2,3,4,5,9,10,11],3)]
theorem nextU_eq : nextU = Product.advance factorRows := by decide
/-- **Its block, written out.** -/
theorem nextU_block : Block nextU (ε_ (coreBound+1)) := by
  rw [nextU_eq]
  exact Block.next (core_epsilon.symm ▸ factor_block)

/-- It is not the rank of a well-formed description, so `blocks_desc` does not give it. -/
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

/-- The standard table reaches from C up to `ε_(C·2)`. -/
theorem table_upto {a : O} (lo : coreBound ≤ a) (hi : a < coreBound+coreBound) : ∃ k, Block (tabS k) (ε_ a) := by
  have c : Covers epsStep εF (stdTab epsStep epsStep) (ε_ a) := by
    refine stdTab_band epsilon_jump epsilon_jump (feeds_self _) 0 ?_ ?_
    · exact core_epsilon.symm.trans_le (epsilon_jump.normal.strictMono.monotone lo)
    · refine epsilon_jump.normal.strictMono (hi.trans_le ?_)
      change coreBound+coreBound ≤ offset εF coreBound + coreBound
      rw [offset_fixed epsilon_jump.normal core_epsilon]
      exact add_le_add_left le_self_add _
  exact cl_eps (cl_run (y:=a) epsilon_jump epsilon_jump [] c) (omega0_opow_epsilon a)

/-- **The table already lists a block of rank `ε_(C+1)`**, with the reachability that the operations on names need. -/
theorem next_in_table : ∃ k n, Block (tabS k) (ε_ (coreBound+1)) ∧ RawLiteralReach.Reaches (family epsStep n) (stem++Product.advance (tabS k)) := by
  have w : (1:O) < coreBound := one_lt_omega0.trans ((omega0_lt_epsilon _).trans_eq core_epsilon)
  obtain ⟨k,h⟩ := table_upto (a:=coreBound+1) le_self_add ((add_lt_add_iff_left _).mpr w)
  obtain ⟨_,n,_,r⟩ := tabS_ok k
  exact ⟨k,n,h,r⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext
