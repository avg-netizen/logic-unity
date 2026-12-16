import LogicUnity.CrossRepo.AppMovingRealBlockBigVal
import LogicUnity.CrossRepo.AppMovingLowKeyResidue
import Proofs.III25.CandidateTableComplete

/-! Finite certificates for intermediate-valuation jumps of the canonical
moving observer. An exact action level is not required to certify a jump. -/
namespace LogicUnity.CrossRepo.AppMovingJumpValuation

open Proofs.III25
open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppDyadicOutputBound
open AppMovingObserverBarrier AppMovingObserver AppMovingSameCapNumeric
open AppMovingSameCapSubsumes AppMovingRealized AppMovingRealBlockJump
open AppMovingRealBlockBigVal AppFirstMovingCap AppHigherMovingShoulder AppRibbonCopy
open AppMovingRealizedSplit (depthIter_lt_pow)

variable {H : Leveled}

def Window (t : LTerm) (k d n : ℕ) : Prop :=
  k ≤ n ∧ evalL n (.dot t (dyadic k)) = 2^n ∧
    value (2^n) (evalL n t) (2^k-d) + 1 <
      value (2^n) (evalL n t) (2^k-d+1)

theorem residue_gap {M a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a < b)
    (h : PositiveResidue M a + 1 < PositiveResidue M b) : a + 1 < b := by
  have hqa := Nat.div_add_mod (a - 1) M
  have hqb := Nat.div_add_mod (b - 1) M
  have hm : M * ((a - 1) / M) ≤ M * ((b - 1) / M) :=
    Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))
  unfold PositiveResidue at h
  omega

/-- A comparison seen already in any projected table before the cap
action's last top hit is sufficient; necessity takes the full action level. -/
theorem observer_jump_iff_window (H : Leveled) (t : LTerm)
    {k d : ℕ} (dp : 0 < d) (dk : d < 2^k) :
    observer H t k (2^k-d) + 1 < observer H t k (2^k-d+1) ↔
      ∃ n, Window t k d n := by
  constructor
  · intro h
    let n := action H t k
    have kn : k ≤ n := AppSourceSupply.le_act (canonicalAlgebra H) (Quotient.mk termSetoid t) k
    exact ⟨n,kn,(sig_zero H _ n).mpr le_rfl,h⟩
  · rintro ⟨n,kn,hTop,hg⟩
    let m := action H t k
    have nm : n ≤ m := (sig_zero H _ n).mp hTop
    let a := 2^k - d
    have a0 : 0 < a := by unfold a; omega
    have ak : a + 1 ≤ 2^k := by unfold a; omega
    have am : a + 1 ≤ 2^m := ak.trans (Nat.pow_le_pow_right (by decide) (kn.trans nm))
    have an : a + 1 ≤ 2^n := ak.trans (Nat.pow_le_pow_right (by decide) kn)
    have hp (b : ℕ) (b0 : 0 < b) (bk : b ≤ a+1) :
        PositiveResidue (2^n) (observer H t k b) = value (2^n) (evalL n t) b := by
      unfold observer
      rw [dyadic_projection n (pow_dvd_pow 2 nm) _ _ (evalL_range m t).1
        (evalL_range m t).2 b0 (bk.trans am),evalL_residue nm,
        positiveResidue_identity b0 (bk.trans an)]
    refine residue_gap (M := 2^n)
      (value_range (evalL_range m t).1 (evalL_range m t).2 a0 ((Nat.le_succ _).trans am)).1
      (value_range (evalL_range m t).1 (evalL_range m t).2 (Nat.succ_pos _) am).1
      (observer_increases H t k a0 (Nat.lt_succ_self _) ak) ?_
    rwa [hp a a0 (Nat.le_succ _), hp (a+1) (Nat.succ_pos _) le_rfl]

theorem tr_reads (H : Leveled) (s n : ℕ) : evalL n (tr H s) = evalL n (uL (s+2)) := by
  unfold tr transition
  rw [uWord_canonical, read_mk]

theorem window_tr_iff (H : Leveled) (s k d n : ℕ) :
    Window (tr H s) k d n ↔ Window (uL (s+2)) k d n := by
  unfold Window
  change (k ≤ n ∧ value (2^n) (evalL n (tr H s)) (evalL n (dyadic k)) = 2^n ∧ _) ↔
    (k ≤ n ∧ value (2^n) (evalL n (uL (s+2))) (evalL n (dyadic k)) = 2^n ∧ _)
  rw [tr_reads]

theorem jump_gap_window (H : Leveled) {s k d : ℕ} (dp : 0 < d) (dk : d < 2^k) :
    depthMap H s k (d-1)+1 < depthMap H s k d ↔
      ∃ n, Window (uL (s+2)) k d n := by
  let a := 2^k-d
  have hprev : 2^k-(d-1)=a+1 := by unfold a; omega
  have htop : observer H (tr H s) k (a+1) ≤ 2^(topMap H s k) :=
    (value_range (evalL_range _ (tr H s)).1 (evalL_range _ (tr H s)).2
      (Nat.succ_pos _) (by
        have hle : k ≤ topMap H s k := by
          unfold topMap tr
          rw [← canonical_read_action]
          exact AppSourceSupply.le_act _ _ k
        exact (show a + 1 ≤ 2^k by unfold a; omega).trans
          (Nat.pow_le_pow_right (by decide) hle))).2.1
  have low : observer H (tr H s) k a < observer H (tr H s) k (a+1) :=
    observer_increases H _ _ (by unfold a; omega) (Nat.lt_succ_self _) (by unfold a; omega)
  calc
    _ ↔ observer H (tr H s) k a + 1 < observer H (tr H s) k (a+1) := by
      unfold depthMap
      rw [hprev]
      change 2^(topMap H s k) - observer H (tr H s) k (a+1) + 1 <
        2^(topMap H s k) - observer H (tr H s) k a ↔ _
      omega
    _ ↔ ∃ n, Window (tr H s) k d n := observer_jump_iff_window H _ dp dk
    _ ↔ _ := exists_congr (window_tr_iff H s k d)

theorem pivot_lt_of_jump {r : ℕ} {s k d : ℕ} (hj : JumpKey H r (s,k,d)) :
    pivot H s < k := by
  obtain ⟨⟨_,dp,dk⟩,jg⟩ := hj
  change 0 < d at dp
  change d < 2^k at dk
  change depthMap H s k (d-1)+1 < depthMap H s k d at jg
  by_contra! h
  rcases h.lt_or_eq with hl | he
  · rw [(below_pivot_fix hl (show d-1 < 2^k by omega)).2, (below_pivot_fix hl dk).2] at jg
    omega
  · subst k
    rw [depthMap_fix le_rfl (show d-1 < 2^(pivot H s) by omega), depthMap_fix le_rfl dk] at jg
    omega

/-- Finite signature evidence for a word, with no totality in its statement. -/
def SigAt (t : LTerm) (p : ℕ) : Prop :=
  evalL p t = 2^p ∧ evalL (p+1) t ≠ 2^(p+1)

theorem sigAt_iff (H : Leveled) (t : LTerm) (p : ℕ) : SigAt t p ↔ sig H t = p := by
  unfold SigAt
  simp only [ne_eq, sig_zero H t]
  omega

/-- Closed finite-table refutation of a literal all-rail jump-to-valuation
inclusion. This is evidence of a single jump, not of a descending chain. -/
def BadFinite : Prop :=
  ∃ s k d n p c : ℕ,
    SigAt (uL (s+2)) p ∧ SigAt (uL 1) c ∧
    0 < d ∧ d < 2^k ∧ 2^(c+1) ∣ d ∧ ¬ 2^p ∣ d ∧ Window (uL (s+2)) k d n

private theorem cap_fits_some_rail (H : Leveled) (s k : ℕ) : k ≤ railCap H k s := by
  unfold railCap
  have h : ∀ i, i ≤ kappa (canonicalAlgebra H) generator i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt
        (kappa_strictMono (canonicalAlgebra H) generator (Nat.lt_succ_self i)))
  exact (by omega : k ≤ s+2+k).trans (h _)

theorem badFinite_iff (H : Leveled) :
    BadFinite ↔ ∃ r x, JumpKey H r x ∧ ¬ ValKey H r x := by
  constructor
  · rintro ⟨s,k,d,n,p,c,hp,hc,dp,dk,mid,high,win⟩
    have hj : JumpKey H k (s,k,d) :=
      ⟨⟨cap_fits_some_rail H s k,dp,dk⟩,(jump_gap_window H dp dk).2 ⟨n,win⟩⟩
    refine ⟨k,(s,k,d),hj,?_⟩
    intro v
    apply high
    have ep : pivot H s = p := by unfold pivot; rw [kappa_eq_F]; exact (sigAt_iff H _ _).1 hp
    have ec : kappa (canonicalAlgebra H) generator 1 = c := by
      rw [kappa_eq_F]; exact (sigAt_iff H _ _).1 hc
    have h := v.2.2
    change 2^(kappa (canonicalAlgebra H) generator 1+1) ∣ d → 2^(pivot H s) ∣ d at h
    rw [ep,ec] at h
    exact h mid
  · rintro ⟨r,⟨s,k,d⟩,hj,hv⟩
    have ⟨_,dp,dk⟩ := hj.1
    obtain ⟨n,hn⟩ := (jump_gap_window H dp dk).1 hj.2
    let p := pivot H s
    let c := kappa (canonicalAlgebra H) generator 1
    have no : ¬ (2^(c+1) ∣ d → 2^p ∣ d) :=
      fun h => hv ⟨hj.1,pivot_lt_of_jump hj,h⟩
    have hp : SigAt (uL (s+2)) p := (sigAt_iff H _ _).2 (kappa_eq_F H (s+2)).symm
    have hc : SigAt (uL 1) c := (sigAt_iff H _ _).2 (kappa_eq_F H 1).symm
    exact ⟨s,k,d,n,p,c,hp,hc,dp,dk,(Classical.not_imp.1 no).1,(Classical.not_imp.1 no).2,hn⟩

theorem sameCapBlock_of_bigVal_no_finite_bad (H : Leveled)
    (hNo : ¬ BadFinite) (hB : BigValBlock H) : SameCapBlock H := by
  apply sameCapBlock_of_jumpBlock
  intro r
  let f (x : {x // JumpKey H r x}) : {x // BigValKey H r x} :=
    ⟨x.val, jumpKey_bigKey x.prop, by
      by_contra bad
      exact hNo ((badFinite_iff H).2 ⟨r,x.val,x.prop,bad⟩)⟩
  exact (InvImage.wf f (hB r)).mono (fun _ _ h => h)


private theorem cell {N a b v : ℕ} (ha : 0 < a) (haN : a ≤ N)
    (hb : 0 < b) (hbN : b ≤ N)
    (hr : readTable N (candidateRows N) a b = some v) :
    value N a b = v :=
  Option.some.inj ((candidateRows_lookup ha haN hb hbN).symm.trans hr)

theorem sigAt_u1 : SigAt (uL 1) 1 := by
  have a : value 2 1 1 = 2 := (value_source 2).first (by decide) (by decide)
  have b : value 4 1 1 = 2 := (value_source 4).first (by decide) (by decide)
  change value 2 1 1 = 2 ∧ value 4 1 1 ≠ 4
  simp [a,b]

theorem sigAt_u2 : SigAt (uL 2) 2 := by
  have a : value 4 1 2 = 4 := cell (by decide) (by decide) (by decide) (by decide) (by decide)
  have b : value 8 1 2 = 4 := cell (by decide) (by decide) (by decide) (by decide) (by decide)
  change value 4 1 (value 4 1 1) = 4 ∧ value 8 1 (value 8 1 1) ≠ 8
  rw [(value_source 4).first (by decide) (by decide),
    (value_source 8).first (by decide) (by decide),a,b]
  decide

/-- There cannot be any forbidden valuation at stage zero, regardless
    of the cap and how high its actual action level is. -/
theorem no_mid_val_stage_zero (H : Leveled) {r k d : ℕ} (h : JumpKey H r (0,k,d)) :
    ValKey H r (0,k,d) := by
  have h0 : pivot H 0 = 2 := by
    unfold pivot
    rw [kappa_eq_F]
    exact (sigAt_iff H _ _).1 sigAt_u2
  have h1 : kappa (canonicalAlgebra H) generator 1 = 1 := by
    rw [kappa_eq_F]
    exact (sigAt_iff H _ _).1 sigAt_u1
  refine ⟨h.1,pivot_lt_of_jump h,?_⟩
  simp [h0,h1]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem generic_translator_window : Window (dyadic 3) 4 12 6 := by
  have v4 : value 64 8 4 = 12 :=
    cell (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have v5 : value 64 8 5 = 45 :=
    cell (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have v16 : value 64 8 16 = 64 :=
    cell (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have e8 : evalL 6 (dyadic 3) = 8 := by
    rw [dyadic_eval,positiveResidue_identity (by decide) (by decide)]
    decide
  have e16 : evalL 6 (dyadic 4) = 16 := by
    rw [dyadic_eval,positiveResidue_identity (by decide) (by decide)]
    decide
  change 4 ≤ 6 ∧ value 64 (evalL 6 (dyadic 3)) (evalL 6 (dyadic 4)) = 64 ∧
      value 64 (evalL 6 (dyadic 3)) 4 + 1 < value 64 (evalL 6 (dyadic 3)) 5
  rw [e8,e16,v4,v5,v16]
  decide

theorem sigAt_dyadic_three : SigAt (dyadic 3) 3 := by
  unfold SigAt
  rw [dyadic_eval,dyadic_eval,positiveResidue_identity (by decide) (by decide),
    positiveResidue_identity (by decide) (by decide)]
  decide

/-- An actual observer on a genuine dyadic word has a jump of intermediate
    valuation. It refutes a generic observer-only argument, not the tr orbit. -/
theorem generic_jump_mid_valuation (H : Leveled) :
    observer H (dyadic 3) 4 4 + 1 < observer H (dyadic 3) 4 5 ∧
    2^(sig H (uL 1)+1) ∣ (12 : ℕ) ∧ ¬ 2^(sig H (dyadic 3)) ∣ (12 : ℕ) := by
  refine ⟨(observer_jump_iff_window H (dyadic 3) (k := 4) (d := 12)
    (by decide) (by decide)).2 ⟨6,generic_translator_window⟩,?_⟩
  rw [(sigAt_iff H _ _).1 sigAt_u1,(sigAt_iff H _ _).1 sigAt_dyadic_three]
  decide

/-- At the first stage that can have intermediate valuations, eligible
    action levels already lie at or above the verified F(4) lower bound. -/
theorem stage_one_actual_image_ge_256 (H : Leveled) {k : ℕ} (hk : pivot H 1 ≤ k) :
    256 ≤ topMap H 1 k := by
  have eq : topMap H 1 (pivot H 1) = pivot H 2 := by
    unfold topMap tr
    rw [←canonical_read_action]
    unfold transition pivot
    rw [AppSourceSupply.orbit_shift,if_neg (by omega)]
  have lo : 256 ≤ pivot H 2 := by
    unfold pivot
    rw [kappa_eq_F]
    exact first_successor_check H
  exact (lo.trans_eq eq.symm).trans ((action_mono H _).monotone hk)


/-- A forbidden valuation cannot be made admissible just by repeatedly
    promoting that same depth to later stages. -/
def Intermediate (H : Leveled) (s d : ℕ) : Prop :=
  2^(kappa (canonicalAlgebra H) generator 1+1) ∣ d ∧ ¬ 2^(pivot H s) ∣ d

theorem intermediate_step (H : Leveled) {s k d : ℕ}
    (hk : pivot H s ≤ k) (dp : 0 < d) (dk : d < 2^k)
    (hi : Intermediate H s d) : Intermediate H (s+1) (depthMap H s k d) := by
  let L := 2^(kappa (canonicalAlgebra H) generator 1+1)
  let P := 2^(pivot H s)
  let D := depthMap H s k d
  have c : kappa (canonicalAlgebra H) generator 1 < pivot H s := by
    unfold pivot
    exact kappa_strictMono _ _ (by omega)
  have LP : L ∣ P := pow_dvd_pow 2 (Nat.succ_le_of_lt c)
  have eq : D % P = d % P := AppMovingLowKeyResidue.depthMap_mod hk dp dk
  have lo := congrArg (fun x : ℕ => x % L) eq
  simp only [Nat.mod_mod_of_dvd _ LP] at lo
  refine ⟨Nat.dvd_of_mod_eq_zero (lo.trans (Nat.mod_eq_zero_of_dvd hi.1)),?_⟩
  intro high
  have pRise : pivot H s ≤ pivot H (s+1) := by
    unfold pivot
    exact (kappa_strictMono (canonicalAlgebra H) generator).monotone (by omega)
  have upper : P ∣ D := (pow_dvd_pow 2 pRise).trans high
  exact hi.2 (Nat.dvd_of_mod_eq_zero (eq.symm.trans (Nat.mod_eq_zero_of_dvd upper)))

theorem cap_pivot_step (H : Leveled) (s : ℕ) :
    topMap H s (pivot H s) = pivot H (s+1) := by
  unfold topMap tr
  rw [←canonical_read_action]
  unfold transition pivot
  rw [AppSourceSupply.orbit_shift,if_neg (by omega)]

theorem intermediate_iter (H : Leveled) {s k d : ℕ}
    (hk : pivot H s ≤ k) (dp : 0 < d) (dk : d < 2^k)
    (hi : Intermediate H s d) (e : ℕ) :
    Intermediate H (s+e) (depthIter H s k d e) := by
  have hcap : ∀ j, pivot H (s+j) ≤ topIter H s k j := by
    intro j
    induction j with
    | zero => exact hk
    | succ j ih =>
      change pivot H (s+j+1) ≤ topMap H (s+j) (topIter H s k j)
      rw [←cap_pivot_step]
      exact (action_mono H _).monotone ih
  have hpos : ∀ j, 0 < depthIter H s k d j := by
    intro j
    induction j with
    | zero => exact dp
    | succ j ih => exact ih.trans_le (le_depthMap (depthIter_lt_pow (H:=H) dp dk j))
  induction e with
  | zero => exact hi
  | succ e ih =>
    exact intermediate_step H (hcap e) (hpos e) (depthIter_lt_pow (H:=H) dp dk e) ih

#print axioms intermediate_iter


section FirstMovingGate
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

private theorem u3_4 : evalL 4 (uL 3) = 16 := by
  have a : value 16 1 2 = 12 := cell (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have b : value 16 1 12 = 16 := cell (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  change value 16 1 (value 16 1 (value 16 1 1)) = 16
  rw [(value_source 16).first (by decide) (by decide),a,b]

private theorem u3_5 : evalL 5 (uL 3) = 16 := by
  have a : value 32 1 2 = 12 := cell (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have b : value 32 1 12 = 16 := cell (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  change value 32 1 (value 32 1 (value 32 1 1)) = 16
  rw [(value_source 32).first (by decide) (by decide),a,b]

theorem sigAt_u3 : SigAt (uL 3) 4 := by
  change evalL 4 (uL 3) = 16 ∧ evalL 5 (uL 3) ≠ 32
  rw [u3_4,u3_5]
  decide

private theorem small_mid_rows {d : ℕ} (dp : 0 < d) (dk : d < 32)
    (dm : 4 ∣ d) (dn : ¬ 16 ∣ d) (h24 : d ≠ 24) (h28 : d ≠ 28) :
    ∃ q < 16, FirstHit 32 (32-d) q := by
  have hd : d = 4 ∨ d = 8 ∨ d = 12 ∨ d = 20 := by omega
  have hcheck := candidateRows_pass_prefixes 32
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨4,by decide,candidateFirstHitRow_sound hcheck (by decide +kernel)⟩
  · exact ⟨8,by decide,candidateFirstHitRow_sound hcheck (by decide +kernel)⟩
  · exact ⟨8,by decide,candidateFirstHitRow_sound hcheck (by decide +kernel)⟩
  · exact ⟨8,by decide,candidateFirstHitRow_sound hcheck (by decide +kernel)⟩

/-- At the smallest possible stage-one moving cap only two depths survive
    the necessary period law. No claim either is a true jump. -/
theorem stage_one_cap_five_two_tests (H : Leveled) {r d : ℕ}
    (hj : JumpKey H r (1,5,d)) (hv : ¬ ValKey H r (1,5,d)) : d = 24 ∨ d = 28 := by
  have hp : pivot H 1 = 4 := by
    unfold pivot
    rw [kappa_eq_F]
    exact (sigAt_iff H _ _).1 sigAt_u3
  have hc : kappa (canonicalAlgebra H) generator 1 = 1 := by
    rw [kappa_eq_F]
    exact (sigAt_iff H _ _).1 sigAt_u1
  have mid : ¬ (4 ∣ d → 16 ∣ d) := by
    intro proof
    apply hv
    refine ⟨hj.1,pivot_lt_of_jump hj,?_⟩
    change 2^(kappa (canonicalAlgebra H) generator 1+1) ∣ d → 2^(pivot H 1) ∣ d
    rw [hp,hc]
    exact proof
  have bad := Classical.not_imp.1 mid
  by_contra! none
  obtain ⟨q,hq,hit⟩ := small_mid_rows hj.1.2.1 hj.1.2.2 bad.1 bad.2 none.1 none.2
  obtain ⟨_,g,hg,hitG⟩ := jumpKey_bigKey hj
  change pivot H 1 ≤ g at hg
  rw [hp] at hg
  have e := firstHit_unique hit hitG
  exact hq.not_ge (e ▸ (Nat.pow_le_pow_right (by decide : 0 < 2) hg))

end FirstMovingGate

#print axioms stage_one_cap_five_two_tests

#print axioms generic_jump_mid_valuation
#print axioms no_mid_val_stage_zero
#print axioms stage_one_actual_image_ge_256

#print axioms observer_jump_iff_window
#print axioms jump_gap_window
#print axioms badFinite_iff
#print axioms sameCapBlock_of_bigVal_no_finite_bad

end LogicUnity.CrossRepo.AppMovingJumpValuation
