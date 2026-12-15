import LogicUnity.CrossRepo.AppMovingRealBlock
import LogicUnity.CrossRepo.AppMovingRealBlockParent
import LogicUnity.CrossRepo.AppMovingRealizedSplit

/-! The period filter does not weaken the same-cap block.

Along one orbit of cap tops the same-cap order is the direct limit of the
finite depth sets `[0, 2^k)` under `depthMap`, which is strictly increasing
and fixes `0`. The abstract parent lemma (`AppMovingRealBlockParent`) turns
any descent into a descent of *jump keys* (`depthMap (d-1) + 1 < depthMap d`).
A jump key's row has period at least `2^pivot`: otherwise
`observer_adjacent_of_small_period` makes the map step by exactly one.
Hence `SameCapBlock ⟺ JumpBlock ⟺ BigBlock`, where `BigKey` (row period
`≥ 2^pivot`) contains every realized key (`realKey_bigKey`). The only
numeric information about realized keys found so far (valuation and
period) therefore cannot make `RealizedBlock` weaker than `SameCapBlock`
one filter at a time. -/
namespace LogicUnity.CrossRepo.AppMovingRealBlockJump

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppRibbonCopy AppDyadicCritical AppDyadicOutputBound
open AppMovingObserverBarrier AppSourceSupply AppMovingRawLift AppMovingObserver
open AppMovingCapFrontier AppMovingSameCapNumeric AppMovingSameCapSubsumes AppMovingRealized
open AppMovingRealizedSplit AppMovingRealBlock AppMovingRealBlockParent
open AppHigherMovingShoulder
open AppFirstMovingCap (depth pivot)
open Proofs.III25 (FirstHit firstHit_any_row topColumn_iff_periods_dvd dyadic_top value_range)

variable {H : Leveled}

theorem depthMap_zero (n k : ℕ) : depthMap H n k 0=0 := by
  unfold depthMap
  rw [Nat.sub_zero,observer_top]
  unfold topMap
  exact Nat.sub_self _

/-- Bonding maps along the top orbit starting at `(n0, k0)`. -/
noncomputable def orbF (H : Leveled) (n0 k0 : ℕ) (i d : ℕ) : ℕ :=
  depthMap H (n0+i) (topIter H n0 k0 i) d

noncomputable def orbN (H : Leveled) (n0 k0 : ℕ) (i : ℕ) : ℕ := 2^(topIter H n0 k0 i)

theorem orb_sys (n0 k0 : ℕ) : Sys (orbF H n0 k0) (orbN H n0 k0) where
  mono := fun _ _ _ ab hb => depthMap_lt ab hb
  bound := fun i a ha => by
    unfold orbF orbN
    rcases Nat.eq_zero_or_pos a with z|pos
    · rw [z,depthMap_zero]; exact Nat.two_pow_pos _
    · have := depthIter_lt_pow (H:=H) (n:=n0+i) pos ha 1
      exact this
  zero := fun _ => depthMap_zero _ _

theorem orb_It (n0 k0 i e d : ℕ) :
    It (orbF H n0 k0) i e d=depthIter H (n0+i) (topIter H n0 k0 i) d e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change orbF H n0 k0 (i+e) (It (orbF H n0 k0) i e d)=
      depthMap H (n0+i+e) (topIter H (n0+i) (topIter H n0 k0 i) e) (depthIter H (n0+i) _ d e)
    rw [ih,←topIter_add,Nat.add_assoc]
    rfl

theorem topIter_mono {n k k' : ℕ} (h : k≤k') (e : ℕ) : topIter H n k e≤topIter H n k' e := by
  induction e with
  | zero => exact h
  | succ e ih => exact (action_mono H _).monotone ih

/-- Jump keys: transport opens a gap just below the depth. -/
def JumpKey (H : Leveled) (r : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  Admissible H r x ∧ depthMap H x.1 x.2.1 (x.2.2-1)+1<depthMap H x.1 x.2.1 x.2.2

/-- **Jump descent.** Every admissible `NumLess` descent yields one of jump keys. -/
theorem jump_of_descent {r : ℕ} (w : ℕ → {x : ℕ × ℕ × ℕ // Admissible H r x})
    (step : ∀ i, NumLess H (w (i+1)).val (w i).val) :
    ∃ z : ℕ → {x : ℕ × ℕ × ℕ // JumpKey H r x}, ∀ k, NumLess H (z (k+1)).val (z k).val := by
  let n0 := (w 0).val.1
  let k0 := (w 0).val.2.1
  have orb (i : ℕ) : n0≤(w i).val.1 ∧ (w i).val.2.1=topIter H n0 k0 ((w i).val.1-n0) := by
    induction i with
    | zero => exact ⟨le_rfl,by rw [Nat.sub_self]; rfl⟩
    | succ i ih =>
      obtain ⟨e,s,t,_⟩ := step i
      refine ⟨by omega,?_⟩
      rw [t,ih.2,s,show (w i).val.1+e-n0=(w i).val.1-n0+e by omega,topIter_add,
        Nat.add_sub_cancel' ih.1]
  let x (i : ℕ) : ℕ × ℕ := ((w i).val.1-n0,(w i).val.2.2)
  have valid (i : ℕ) : (x i).2<orbN H n0 k0 (x i).1 := by
    change (w i).val.2.2<2^(topIter H n0 k0 ((w i).val.1-n0))
    rw [←(orb i).2]
    exact (w i).prop.2.2
  have lt (i : ℕ) : Lt (orbF H n0 k0) (x (i+1)) (x i) := by
    obtain ⟨e,s,_,d⟩ := step i
    refine ⟨e,by change (w (i+1)).val.1-n0=(w i).val.1-n0+e; have := (orb i).1; omega,?_⟩
    change (w (i+1)).val.2.2<It (orbF H n0 k0) ((w i).val.1-n0) e (w i).val.2.2
    rw [orb_It,Nat.add_sub_cancel' (orb i).1,←(orb i).2]
    exact d
  obtain ⟨y,yJ,ydesc⟩ := jump_descent (orb_sys (H:=H) n0 k0) x valid lt
  have rail (s : ℕ) : topIter H n0 k0 s≤railCap H r (n0+s) := by
    rw [←rail_topIter]
    exact topIter_mono (w 0).prop.1 s
  let z (k : ℕ) : {x : ℕ × ℕ × ℕ // JumpKey H r x} :=
    ⟨(n0+(y k).1,topIter H n0 k0 (y k).1,(y k).2),
      ⟨⟨rail _,(yJ k).1.1,(yJ k).1.2.1⟩,(yJ k).1.2.2⟩⟩
  refine ⟨z,fun k => ?_⟩
  obtain ⟨e,s,d⟩ := ydesc k
  refine ⟨e,?_,?_,?_⟩
  · change n0+(y (k+1)).1=n0+(y k).1+e
    omega
  · change topIter H n0 k0 (y (k+1)).1=topIter H (n0+(y k).1) (topIter H n0 k0 (y k).1) e
    rw [s,topIter_add]
  · change (y (k+1)).2<depthIter H (n0+(y k).1) (topIter H n0 k0 (y k).1) (y k).2 e
    rw [←orb_It]
    exact d

/-- The jump block. -/
def JumpBlock (H : Leveled) : Prop :=
  ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // JumpKey H r x}) => NumLess H x.val y.val)

theorem sameCapBlock_of_jumpBlock (jb : JumpBlock H) : SameCapBlock H := by
  intro r
  refine ⟨fun s => ?_⟩
  by_contra no
  obtain ⟨w,_,step⟩ := not_acc_iff_exists_descending_chain.mp no
  obtain ⟨z,dz⟩ := jump_of_descent w step
  exact (not_acc_iff_exists_descending_chain.mpr ⟨z,rfl,dz⟩) ((jb r).apply (z 0))

theorem sameCapBlock_iff_jumpBlock (H : Leveled) : SameCapBlock H ↔ JumpBlock H :=
  ⟨fun b r => (InvImage.wf (fun x : {x : ℕ × ℕ × ℕ // JumpKey H r x} =>
      (⟨x.val,x.prop.1⟩ : {x : ℕ × ℕ × ℕ // Admissible H r x})) (b r)).mono
      (fun _ _ h => h),
    sameCapBlock_of_jumpBlock⟩

private theorem sig_tr (n : ℕ) : sig H (tr H n)=pivot H n := by
  unfold tr
  rw [←canonical_critical_read]
  exact crit_uWord (canonicalAlgebra H) generator (n+2)

/-- **A jump key has a big period.** -/
theorem jumpKey_bigKey {r : ℕ} {x : ℕ × ℕ × ℕ} (h : JumpKey H r x) : BigKey H r x := by
  obtain ⟨n,k,d⟩ := x
  obtain ⟨adm,jump⟩ := h
  have ⟨_,dp,dk⟩ := adm
  change 0<d at dp
  change d<2^k at dk
  change depthMap H n k (d-1)+1<depthMap H n k d at jump
  refine ⟨adm,?_⟩
  change ∃ g, pivot H n≤g ∧ FirstHit (2^k) (2^k-d) (2^g)
  have xp : 0<2^k-d := by omega
  have xk : 2^k-d<2^k := by omega
  obtain ⟨q,hq⟩ := firstHit_any_row xp xk.le
  obtain ⟨g,_,qg⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((topColumn_iff_periods_dvd _).mp (dyadic_top k) _ _ xp xk.le hq)
  refine ⟨g,?_,qg ▸ hq⟩
  by_contra! small
  -- below the pivot the top and depth are fixed, so no jump
  rcases lt_or_ge k (pivot H n) with kl|kp
  · have a := (below_pivot_fix (H:=H) (n:=n) kl dk).2
    have b := (below_pivot_fix (H:=H) (n:=n) kl (show d-1<2^k by omega)).2
    omega
  · have sm : q<2^(sig H (tr H n)) := by
      rw [sig_tr,qg]
      exact Nat.pow_lt_pow_right (by decide) small
    have adj := observer_adjacent_of_small_period H (tr H n) xp xk hq sm (by rw [sig_tr]; exact kp)
    have top := period_at_image H (tr H n) k
    have ev := evalL_range (action H (tr H n) k) (tr H n)
    have bnd := (value_range ev.1 ev.2 (show 0<2^k-d+1 by omega)
      ((show 2^k-d+1≤2^k by omega).trans top.2.1)).2.1
    have e1 : 2^k-(d-1)=2^k-d+1 := by omega
    unfold depthMap at jump
    rw [e1,adj] at jump
    change observer H (tr H n) k (2^k-d+1)≤2^(action H (tr H n) k) at bnd
    rw [adj] at bnd
    unfold topMap at jump
    omega

/-- Keys with row period at least `2^pivot`; they contain all realized keys. -/
def BigBlock (H : Leveled) : Prop :=
  ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // BigKey H r x}) => NumLess H x.val y.val)

/-- **The period filter is the whole block.** -/
theorem sameCapBlock_iff_bigBlock (H : Leveled) : SameCapBlock H ↔ BigBlock H := by
  constructor
  · exact fun b r => (InvImage.wf (fun x : {x : ℕ × ℕ × ℕ // BigKey H r x} =>
      (⟨x.val,x.prop.1⟩ : {x : ℕ × ℕ × ℕ // Admissible H r x})) (b r)).mono
      (fun _ _ h => h)
  · intro bb
    apply sameCapBlock_of_jumpBlock
    exact fun r => (InvImage.wf (fun x : {x : ℕ × ℕ × ℕ // JumpKey H r x} =>
      (⟨x.val,jumpKey_bigKey x.prop⟩ : {x : ℕ × ℕ × ℕ // BigKey H r x})) (bb r)).mono
      (fun _ _ h => h)

/-- The realized block sits below the big-valuation block. -/
theorem realizedBlock_of_bigValBlock
    (b : ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // BigKey H r x ∧ ValKey H r x}) =>
      NumLess H x.val y.val)) : RealizedBlock H := fun r =>
  (InvImage.wf (fun x : {x : ℕ × ℕ × ℕ // RealKey H r x} =>
    (⟨x.val,realKey_big_val x.prop⟩ : {x : ℕ × ℕ × ℕ // BigKey H r x ∧ ValKey H r x})) (b r)).mono
    (fun _ _ h => h)

#print axioms depthMap_zero
#print axioms orb_sys
#print axioms orb_It
#print axioms jump_of_descent
#print axioms sameCapBlock_of_jumpBlock
#print axioms sameCapBlock_iff_jumpBlock
#print axioms jumpKey_bigKey
#print axioms sameCapBlock_iff_bigBlock
#print axioms realizedBlock_of_bigValBlock

end LogicUnity.CrossRepo.AppMovingRealBlockJump
