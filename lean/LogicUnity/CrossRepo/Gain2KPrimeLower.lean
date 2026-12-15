import LogicUnity.CrossRepo.Gain2CalibPsi
import LogicUnity.CrossRepo.Gain2KPrimePath

/-!
# The K′ iterates under the per-point valuation

The unit inside the copied list contributes a point-dependent depth but no
extra head chain. Two applications of the old Ψ bound therefore suffice
for one application of Lx. This caps this particular lower-bound method.
-/

namespace LogicUnity.CrossRepo.Gain2KPrimeLower

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequests (Term Items Roots Body)
open LogicUnity.CrossRepo.DeepRequestsBound (kfop kfop_good deepStem_good Delta_good twice_le)
open LogicUnity.CrossRepo.Gain2KPrimePath
open LogicUnity.CrossRepo.Gain2PtOmegaValue
open LogicUnity.CrossRepo.Gain2PtOmegaWitness
open LogicUnity.CrossRepo.Gain2CalibLift (le_pdeep pStem_le_hd)
open LogicUnity.CrossRepo.Gain2CalibPsi (w w_pos w_eps Ψ_lt_w)
open LogicUnity.CrossRepo.Gain2ExactClosed1 (δ δ_ge)

theorem depth_lt (x : O) : incq P1 [] x < kfop x := by
  change (DeepRequestsValue.Val.act (evq (.nil : Body) [x]) (action 0) x) - x < _
  rw [DeepRequestsValue.Val.act_zero _ rfl]
  exact (Ordinal.sub_le_self _ _).trans_lt
    (self_lt (ω^x) (raises_B 0) (calibrates 0).expansive x)

theorem op_eq (x : O) :
    (evq Lx []).op x = deepStem (incq P1 [] x) Delta 0 kfop x := by
  change (evq (.copy .nil P1 : Body) []).act kfop x = _
  rw [copy_act]
  exact max_eq_left (show (0 : O) ≤ deepStem (incq P1 [] x) Delta 0 kfop x from zero_le)

/-- Each step is bounded by two applications of the old operator. -/
theorem op_le (x : O) : (evq Lx []).op x ≤ Ψ kfop (Ψ kfop x) := by
  let y := Ψ kfop x
  have ky : kfop x ≤ y := (Ψ_raises kfop kfop_good.1 x).le
  have xy := (kfop_good.1 x).le.trans ky
  have d := (depth_lt x).le.trans (ky.trans (δ_ge y))
  rw [op_eq]
  calc deepStem (incq P1 [] x) Delta 0 kfop x
      ≤ deepStem (incq P1 [] x) Delta 0 kfop y :=
        (deepStem_good _ Delta_good (raises_B 0) 0 _ kfop_good).2 xy
    _ ≤ deepStem (δ y) Delta 0 kfop y := stem_mono (raises_B 0) 0 kfop_good.1 y _ d
    _ ≤ dh Delta (fun _ => 0) kfop y := pStem_le_hd δ _ Delta kfop y
    _ ≤ Ψ kfop y := le_pdeep dh Delta _ kfop y (ω^y)

theorem iter_lt : ∀ n : ℕ, (evq Lx []).op^[n] 0 < w
  | 0 => w_pos
  | n+1 => by
    rw [Function.iterate_succ_apply']
    exact (op_le _).trans_lt (Ψ_lt_w (Ψ_lt_w (iter_lt n)))

def child (n : ℕ) : Roots := rootI (Term.rep (fun j => .unit j Lx) n .nil)

theorem child_eq (n : ℕ) :
    (evq (child n) []).val 0 = ω^ω^((evq Lx []).op^[n] 0) := by
  change 0 + ω^(0 + ω^((evq (Term.rep (fun j => .unit j Lx) n (.nil : Items)) []).val 0)) = _
  rw [zero_add, zero_add, rep_unit]
  rfl

theorem child_lt (n : ℕ) : (evq (child n) []).val 0 < w := by
  have pw {x : O} (hx : x < w) : ω^x < w :=
    ((opow_lt_opow_iff_right one_lt_omega0).2 hx).trans_eq w_eps
  rw [child_eq]
  exact pw (pw (iter_lt n))

theorem w_lt_ptOmegaValue : w < ptOmegaValue := by
  have e : w = Delta (Ψ kfop) 0 := by
    change Hier (Ψ kfop) 1 0 = Hier (Ψ kfop) ((ω:O)^(0:O)) 0
    rw [opow_zero]
  rw [e]
  refine lt_of_lt_of_le ?_ (twice_le _ Ψ_raises 0 kfop_good.1 0)
  refine (self_lt (δ 0) (raises_B 0) Gain2CalibPsi.ΨE 0).trans_le ?_
  exact (pStem_le_hd δ (fun _ _ _ _ => 0) Delta (Ψ kfop) 0).trans
    (le_pdeep dh Delta (fun _ => 0) (Ψ kfop) 0 (ω^(0:O)))

/-- The actual limit children have a common bound strictly below the
existing witness, even after taking their supremum. -/
theorem children_cap :
    (⨆ m : ℕ, (evq (child (2^m)) []).val 0) < ptOmegaValue ∧
    ptOmegaValue ≤ BOCutSeries.gain 2 :=
  ⟨lt_of_le_of_lt (Ordinal.iSup_le fun _ => (child_lt _).le) w_lt_ptOmegaValue,
    ptOmegaValue_le_gain_two⟩

/-- The same strict bound holds at the parent by the limit law for evq. -/
theorem parent_cap : (evq KPRoot []).val 0 < ptOmegaValue := by
  have h : (evq KPRoot []).val 0 ≤ ⨆ m : ℕ, (evq (child (2^(m+1))) []).val 0 :=
    lim_le KP_lim [] 0
  exact h.trans_lt (lt_of_le_of_lt (Ordinal.iSup_le fun _ => (child_lt _).le)
    w_lt_ptOmegaValue)

end LogicUnity.CrossRepo.Gain2KPrimeLower

#print axioms LogicUnity.CrossRepo.Gain2KPrimeLower.op_le
#print axioms LogicUnity.CrossRepo.Gain2KPrimeLower.child_lt
#print axioms LogicUnity.CrossRepo.Gain2KPrimeLower.children_cap
#print axioms LogicUnity.CrossRepo.Gain2KPrimeLower.parent_cap
