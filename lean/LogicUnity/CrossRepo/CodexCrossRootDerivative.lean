import LogicUnity.CrossRepo.CodexCrossRootAllFixed

/-!
# CROSS-ROOT. A literal derivative over an arbitrary nonempty block

The first digit may start below the epsilon numbers. Subsequent
digits advance through them. The dyadic supremum is the least fixed
point of epsilon above the starting rank.
-/

namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk
open RoadCrossRoot (rootAt)
open RoadCrossRoot.Calc.Gen (prefix_lt)
open RoadCrossRoot.Comp
open RoadCrossRoot.NOrdE (ix)
open RoadCrossRoot.More
open RoadCrossRoot.Open (Names)
open RoadCrossRoot.Calc.Gen.Tail (OrdG)
open RoadCrossRoot.Calc.Gen (zet zet_fix zet_mono zet_next zet_between zet_core isName isName_iff)
open RoadCrossRoot.CtoA (eq_of eq_self beq_comp low ex_name om_low lt_of ord_lt)
open RoadCrossRoot.Plain.PlainArith (total_search)
open RoadCrossRoot.Compose.EpsLow (core_height)
open RoadCrossRoot.Compose RoadCrossRoot.Compose.EpsTab
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (base_fix_of_sec)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P U V : Pat} {x y z d π α : O} {k m n f : ℕ} {T : ℕ → Pat} {i j : CutAddr} {F : O → O}

theorem fromAny_zero (x : O) : fromAny x 0 = x := pre_zero ..

theorem fromAny_big (l : ω ≤ y) : fromAny x y = ε_ (ix x+y) :=
  (congrArg (fromAny x) (one_add_of_omega0_le l).symm).trans (pre_add ..)

theorem fromAny_fixed (h : x < z) (f : ε_ z = z) : fromAny x z = z := by
  have p : (ω:O)^z = z := by conv_lhs => rw [← f,omega0_opow_epsilon,f]
  have l : ω < z := (omega0_lt_epsilon _).trans_eq f
  have t : ix x ≤ x+1 := RoadCrossRoot.NOrdE.lt_iff.mp
    ((lt_add_one x).trans_le epsilon_jump.normal.strictMono.le_apply)
  have s := isPrincipal_add_omega0_opow z
  rw [p] at s
  have b : ix x < z := t.trans_lt (s h (one_lt_omega0.trans l))
  have e := add_omega0_opow (b.trans_eq p.symm)
  rw [p] at e
  rw [fromAny_big l.le,e,f]

theorem fromAny_sup (l : ω ≤ x) :
    (⨆ n : ℕ, fromAny x (walkIndex (fromAny x) 0 (2^(n+1)))) = nextOf zet x := by
  have a := (fromAny_adv x).normal
  have nz : Order.IsNormal zet := isNormal_deriv εF
  have b := next_spec nz x
  have f : ε_ (nextOf zet x) = nextOf zet x := (mem_range_deriv epsilon_jump.normal).mp b.1.2
  have p := fromAny_fixed b.1.1 f
  have s := isPrincipal_add_omega0_opow (nextOf zet x)
  have u : (ω:O)^(nextOf zet x) = nextOf zet x := by conv_lhs => rw [← f,omega0_opow_epsilon,f]
  rw [u] at s
  let r := walkIndex (fromAny x) 0
  have recu : ∀ i, r (i+1) = r i + fromAny x (r i) := fun i => walk_next ..
  have m : Monotone r := monotone_nat_of_le_succ fun i => by rw [recu]; exact le_self_add
  have one : r 1 = x := by rw [recu 0,show r 0 = 0 from rfl,zero_add,fromAny_zero]
  rw [dyadic_subseq (f:=fun n => fromAny x (r n)) (a.monotone.comp m),← a.map_iSup bddAbove_of_small]
  have h : fromAny x (⨆ i, r i) = ⨆ i, r i := by
    refine le_antisymm ?_ a.strictMono.le_apply
    rw [a.map_iSup bddAbove_of_small]
    exact Ordinal.iSup_le fun i => le_trans (by rw [recu]; exact le_add_self) (Ordinal.le_iSup r (i+1))
  rw [h]
  refine le_antisymm (Ordinal.iSup_le fun i => ?_) (b.2 ⟨?_,?_⟩)
  · have t : r i < nextOf zet x := by
      induction i with
      | zero => exact (omega0_pos.trans_le l).trans b.1.1
      | succ i h => rw [recu]; exact s h ((a.strictMono h).trans_eq p)
    exact t.le
  · have lt := a.strictMono (omega0_pos.trans_le l)
    rw [fromAny_zero] at lt
    exact lt.trans_le ((a.monotone (one.symm.trans_le (Ordinal.le_iSup r 1))).trans_eq h)
  · apply (mem_range_deriv epsilon_jump.normal).mpr
    rw [fromAny_big (l.trans (one.symm.trans_le (Ordinal.le_iSup r 1)))] at h
    exact le_antisymm ((epsilon_jump.normal.monotone le_add_self).trans_eq h)
      epsilon_jump.normal.strictMono.le_apply

def raise (U : Pat) : Pat := U ++ Product.upgrade epsStep (slot U)

theorem raise_rank (b : Block U x) (l : 0 < U.length) :
    Block (raise U) (nextOf zet x) := by
  have a := fromAny_adv x
  have h : Block U (fromAny x 0) := by rwa [fromAny_zero]
  rw [raise,Product.upgrade,cap_eq,← fromAny_sup (omega_le b l)]
  exact Block.close (a.feed_rank h l) (a.toSegment.feed.pos (slot_gt l))
    (fun n => a.feeds h l (2^(n+1)))


def Raise (U : Pat) (ps : List Pat) : Prop :=
  ∃ V, ps = [V] ∧ decide (V ≠ []) = true ∧ U = raise V

@[rcomp] theorem c_raise : Computable fun p : Pat => raise p := by
  unfold raise; comp

theorem op_raise : OpOk BN Raise := by
  obtain ⟨D,c,h⟩ := nextZeta
  have u : Computable fun V : Pat => decide (V ≠ []) := by comp
  refine RoadCrossRoot.NOrdE.ok_one (b0:=z0) u c_raise c ?_
  rintro V i t ⟨x,b,d⟩
  exact ⟨_,raise_rank b (List.length_pos_iff.mpr (of_decide_eq_true t)),h _ _ d⟩

abbrev DerivBlock := BlkWith fun W ps =>
  (RoadCrossRoot.NOrdE.JumpU W ps ∨ Insert W ps) ∨ Raise W ps

abbrev DerivClass := OrdOf DerivBlock
def WithDerivative (P : Pat) := OrdG P ∨ DerivClass P

theorem derivative_right : Right TN DerivClass :=
  names_with namesC (((RoadCrossRoot.NOrdE.op_jump nextP).or op_insert).or op_raise)

theorem names_derivative : Names WithDerivative :=
  GeminiCrossRootNamesBridge.names_union_of_test ordG_test namesG derivative_right.names

theorem compares_derivative : GeminiCrossRootNamesBridge.ComparesOn WithDerivative :=
  (GeminiCrossRootNamesBridge.names_iff_comparesOn
    (fun _ ⟨_,w⟩ => Or.inl (RoadCrossRoot.Joint.JointInput.path w))).mp names_derivative

theorem digit_derivative (h : DigitBlock U) : DerivBlock U := by
  induction h with
  | mk d _ ih => exact .mk (d.imp_right Or.inl) ih

theorem extended_derivative (h : Extended P) : WithDerivative P :=
  h.imp_right fun q => q.mono fun _ a => a.imp_right fun ⟨U,e,u⟩ => ⟨U,e,digit_derivative u⟩

end LogicUnity.CrossRepo.CodexCrossRoot

