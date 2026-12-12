import LogicUnity.CrossRepo.WideNativePortCold
import Mathlib.SetTheory.Ordinal.Family

/-! Exact auxiliary height of the payload quotient.
The positive family is cofinal at the parent power of ω.
This counts structural replacement, not paid Qi steps. -/
namespace LogicUnity.CrossRepo.WideNativeWordHeight

open Ordinal
open LogicUnity.CrossRepo.WideNativeWordBudget WideNativePortXLink WideFirstXDrain
open LogicUnity.CrossRepo.WideNativeArchiveWord (replicate_snoc)
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

theorem weight_replicate (k q : ℕ) :
    weight (List.replicate q k)=ω^(k:Ordinal.{0})*(q:Ordinal.{0}) := by
  induction q with
  | zero => simp [weight]
  | succ q ih =>
    rw [←replicate_snoc,weight_append,ih,weight_single,Nat.cast_succ,mul_add,mul_one]

theorem prefix_mono (z : List ℕ) (k q j : ℕ) (le : q≤j) :
    weight (z++List.replicate q k)≤weight (z++List.replicate j k) := by
  rw [weight_append,weight_append,weight_replicate,weight_replicate]
  apply add_le_add_right
  exact mul_le_mul_left' (show (q:Ordinal.{0})≤(j:Ordinal.{0}) by exact_mod_cast le) _

theorem weight_prefix (z w : List ℕ) : weight z≤weight (z++w) := by
  rw [weight_append]
  exact le_add_right le_rfl

theorem cutCount_cover (m : ℕ) : m≤FirstXFrame.cutCount m := by
  unfold FirstXFrame.cutCount
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m+1+1=(m+1)+1 by rfl,pow_succ]
    have h := Nat.two_pow_pos (m+1)
    omega

theorem prefix_sup (z : List ℕ) (k : ℕ) :
    (⨆ q : ℕ,weight (z++List.replicate q k))=weight (z++[k+1]) := by
  simp only [weight_append,weight_replicate,weight_single]
  rw [←Ordinal.add_iSup,Ordinal.iSup_mul_natCast,Nat.cast_succ,opow_add,opow_one]

def chooseZero : (k : ℕ) → Choices k
  | 0 => PUnit.unit
  | k+1 => (0,chooseZero k)

def branch (z : List ℕ) (k : ℕ) (c : Choices k × ℕ) : List ℕ :=
  z++(added k c.1++List.replicate (FirstXFrame.cutCount c.2) 0)

theorem branch_smaller (z : List ℕ) (k : ℕ) (c : Choices k × ℕ) :
    Replaces (branch z k c) (z++[k+1]) := by
  refine .last z (k+1) _ ?_
  intro j hj
  rcases List.mem_append.mp hj with old|cold
  · exact Nat.lt_succ_of_le (added_below k c.1 j old)
  · rw [List.eq_of_mem_replicate cold]
    omega

theorem branch_cofinal (z : List ℕ) (k : ℕ) :
    (⨆ c : Choices k × ℕ,weight (branch z k c))=weight (z++[k+1]) := by
  apply le_antisymm
  · exact Ordinal.iSup_le (fun c=>(descends (branch_smaller z k c)).le)
  · rw [←prefix_sup z k]
    apply Ordinal.iSup_le
    intro q
    let f := fun c : Choices k × ℕ=>weight (branch z k c)
    cases k with
    | zero =>
      let c : Choices 0 × ℕ := (PUnit.unit,q)
      have eq : branch z 0 c=z++List.replicate (FirstXFrame.cutCount q) 0 := rfl
      exact (prefix_mono z 0 q _ (cutCount_cover q)).trans (eq ▸ Ordinal.le_iSup f c)
    | succ k =>
      let c : Choices (k+1) × ℕ := ((q,chooseZero k),0)
      have e : branch z (k+1) c=
          (z++List.replicate (FirstXFrame.cutCount q) (k+1))++
            (added k (chooseZero k)++List.replicate (FirstXFrame.cutCount 0) 0) := by
        simp only [branch,c,added,List.append_assoc]
      exact (prefix_mono z (k+1) q _ (cutCount_cover q)).trans
        ((e ▸ weight_prefix _ _).trans (Ordinal.le_iSup f c))

theorem branch_height (z : List ℕ) (k : ℕ) :
    (⨆ c : Choices k × ℕ,weight (branch z k c)+1)=weight (z++[k+1]) := by
  apply le_antisymm
  · exact Ordinal.iSup_add_one_le (fun c=>descends (branch_smaller z k c))
  · rw [←branch_cofinal]
    exact iSup_le_iSup_add_one _

theorem cold_exact_branch {n : ℕ} (C : LogicUnity.CrossRepo.WideNativeArchiveCarrier.Carrier n)
    (adj : C.port=C.v+1) (z : List ℕ) (k : ℕ) (c : Choices k × ℕ) :
    (LogicUnity.CrossRepo.WideNativePortCold.coldTape
      (tapeDrain k _ (initialTape C adj z k) c.1) c.2).word=branch z k c := by
  change (tapeDrain k _ (initialTape C adj z k) c.1).word++
    List.replicate (FirstXFrame.cutCount c.2) 0=_
  rw [drain_word]
  simp only [initialTape,branch,List.append_assoc]

end LogicUnity.CrossRepo.WideNativeWordHeight

#print axioms LogicUnity.CrossRepo.WideNativeWordHeight.branch_height
#print axioms LogicUnity.CrossRepo.WideNativeWordHeight.cold_exact_branch
