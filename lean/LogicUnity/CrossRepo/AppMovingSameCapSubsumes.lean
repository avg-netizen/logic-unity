import LogicUnity.CrossRepo.AppMovingSameCapNumeric

/-! The transported-cap half of the moving obstruction embeds into the
same-cap half one rail higher: a cap top `s` becomes the dyadic reverse
depth `2^s` under the next rail's cap, and dyadic depths transport exactly
as their exponents do. So well-foundedness of the same-cap observer order
on every rail is by itself sufficient for raw rank existence; the two
halves of `AppMovingCapDichotomy` are not independent. -/
namespace LogicUnity.CrossRepo.AppMovingSameCapSubsumes

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppDyadicOutputBound
open AppMovingObserverBarrier AppMovingObserver AppMovingRawLift AppSourceSupply
open AppMovingCapFrontier AppMovingCapDichotomy AppHigherMovingShoulder AppRibbonCopy
open AppMovingSameCapNumeric RawBLPWellFormed RawMacroLeaves

variable {H : Leveled}

theorem rail_topMap (n r : ℕ) : topMap H n (railCap H r n)=railCap H r (n+1) := by
  unfold topMap tr
  rw [←canonical_read_action]
  unfold transition railCap
  rw [orbit_shift,if_neg (by omega)]
  congr 1
  omega

theorem rail_topIter (n r e : ℕ) : topIter H n (railCap H r n) e=railCap H r (n+e) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change topMap H (n+e) (topIter H n (railCap H r n) e)=_
    rw [ih,rail_topMap]
    rfl

/-- Dyadic reverse depths transport exactly as their exponents. -/
theorem dyadic_depthMap {n s k : ℕ} (lt : s<k) :
    depthMap H n k (2^s)=2^(topMap H n s) :=
  canonical_binary_depth_transport H (tr H n) lt

theorem dyadic_depthIter {n s k : ℕ} (lt : s<k) (e : ℕ) :
    topIter H n s e<topIter H n k e ∧ depthIter H n k (2^s) e=2^(topIter H n s e) := by
  induction e with
  | zero => exact ⟨lt,rfl⟩
  | succ e ih =>
    refine ⟨action_mono H _ ih.1,?_⟩
    change depthMap H (n+e) (topIter H n k e) (depthIter H n k (2^s) e)=
      2^(topMap H (n+e) (topIter H n s e))
    rw [ih.2]
    exact dyadic_depthMap ih.1

private theorem rail_lt (r n : ℕ) : railCap H r n<railCap H (r+1) n := by
  unfold railCap
  exact kappa_strictMono _ _ (by omega)

private theorem copy_lt (r : ℕ) (X : {S : State H // Under r S}) :
    2^X.val.localCap.top<2^(railCap H (r+1) X.val.stage) :=
  Nat.pow_lt_pow_right (by decide) (lt_of_le_of_lt X.prop (rail_lt r _))

/-- The dyadic copy of a rail-`r` state on rail `r+1`. -/
noncomputable def dyadicCopy (r : ℕ) (X : {S : State H // Under r S}) :
    {S : State H // Under (r+1) S} :=
  ⟨ofKey (X.val.stage,railCap H (r+1) X.val.stage,2^X.val.localCap.top) (Nat.two_pow_pos _)
      (copy_lt r X),le_refl _⟩

theorem key_dyadicCopy (r : ℕ) (X : {S : State H // Under r S}) :
    AppMovingSameCapNumeric.key (dyadicCopy r X).val =
      (X.val.stage,railCap H (r+1) X.val.stage,2^X.val.localCap.top) :=
  key_ofKey _ (Nat.two_pow_pos _) (copy_lt r X)

theorem capLT_to_sameCap {r : ℕ} {X Y : {S : State H // Under r S}}
    (go : CapLT X.val Y.val) : SameCapLess (dyadicCopy r X).val (dyadicCopy r Y).val := by
  rw [sameCapLess_iff,key_dyadicCopy,key_dyadicCopy]
  obtain ⟨d,st,lt⟩ := go
  rw [State.future_stage] at st
  have under : Y.val.localCap.top<railCap H (r+1) Y.val.stage :=
    lt_of_le_of_lt Y.prop (rail_lt r _)
  obtain ⟨_,dep⟩ := dyadic_depthIter (H:=H) (n:=Y.val.stage) under d
  have top := (future_top_depth Y.val d).1
  refine ⟨d,st,?_,?_⟩
  · change railCap H (r+1) X.val.stage=topIter H Y.val.stage (railCap H (r+1) Y.val.stage) d
    rw [rail_topIter,st]
  · change 2^X.val.localCap.top<depthIter H Y.val.stage (railCap H (r+1) Y.val.stage)
      (2^Y.val.localCap.top) d
    rw [dep,←top]
    exact Nat.pow_lt_pow_right (by decide) lt

/-- Same-cap well-foundedness one rail up gives transported-cap
well-foundedness. -/
theorem capLT_wf_of_sameCap (r : ℕ)
    (wf : WellFounded (fun (X Y : {S : State H // Under (r+1) S}) => SameCapLess X.val Y.val)) :
    WellFounded (fun (X Y : {S : State H // Under r S}) => CapLT X.val Y.val) :=
  (InvImage.wf (dyadicCopy r) wf).mono (fun _ _ go => capLT_to_sameCap go)

/-- The single remaining sufficient input: the same-cap observer order
is well-founded on every rail-bounded segment. -/
theorem general_rank_of_sameCap (H : Leveled)
    (readOrder : ∀ r, WellFounded (fun (X Y : {S : State H // Under r S}) =>
      SameCapLess X.val Y.val)) :
    ∀ P, Valid P → Ranked P :=
  general_rank_of_two_bounded H (fun r => capLT_wf_of_sameCap r (readOrder (r+1))) readOrder

/-- The same input stated purely numerically, on finite Laver-table data. -/
def SameCapBlock (H : Leveled) : Prop :=
  ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // Admissible H r x}) => NumLess H x.val y.val)

theorem general_rank_of_block (H : Leveled) (block : SameCapBlock H) :
    ∀ P, Valid P → Ranked P :=
  general_rank_of_sameCap H (fun r => (sameCap_wf_iff H r).mpr (block r))

/-- Under total F, the numeric same-cap block is all that is missing. -/
theorem general_rank_of_F_and_block (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n)
    (block : SameCapBlock (leveled_of_F h)) : ∀ P, Valid P → Ranked P :=
  general_rank_of_block _ block

#print axioms rail_topIter
#print axioms dyadic_depthIter
#print axioms capLT_to_sameCap
#print axioms capLT_wf_of_sameCap
#print axioms general_rank_of_sameCap
#print axioms general_rank_of_block
#print axioms general_rank_of_F_and_block

end LogicUnity.CrossRepo.AppMovingSameCapSubsumes
