import LogicUnity.CrossRepo.AppMovingRealBlockJump

/-! The big-valuation block absorbs the transported-cap half.

`RealizedBlock` alone does not give rank existence: `general_rank_of_realized`
also needs the transported-cap half on realized states. `ValBlock` absorbed
that half through dyadic copies (`capLT_realized_of_valBlock`). Dyadic copies
are also big keys: a row divisible by `2^t` has period at least `2^t`. So the
single numeric statement "NumLess is well-founded on keys that are both big
(row period `≥ 2^pivot`) and valuation-admissible" gives raw rank existence
under total F. It lies between `SameCapBlock` and `RealizedBlock`; whether it
is strictly weaker than `SameCapBlock` is open (each filter alone is not). -/
namespace LogicUnity.CrossRepo.AppMovingRealBlockBigVal

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open LogicUnity.Lanes.AstraA2 RawMacroLeaves RawBLPWellFormed RawCallOrder AppRibbonCopy AppDyadicCritical AppDyadicOutputBound
open AppMovingObserverBarrier AppSourceSupply AppMovingRawLift AppMovingObserver
open AppMovingCapFrontier AppMovingSameCapNumeric AppMovingSameCapSubsumes AppMovingRealized
open AppMovingRealBlock AppMovingRealBlockJump AppMovingCapDichotomy AppMovingRealizedSplit
open AppHigherMovingShoulder
open AppFirstMovingCap (depth pivot)
open Proofs.III25 (FirstHit firstHit_any_row topColumn_iff_periods_dvd dyadic_top value_range
  value_source dyadic_projection positiveResidue_top_iff positiveResidue_identity)

variable {H : Leveled}

/-- A row divisible by `2^t` has period at least `2^t`. -/
theorem period_ge_of_dvd {K t a q : ℕ} (tK : t≤K) (ap : 0<a) (aK : a≤2^K)
    (dv : 2^t∣a) (hit : FirstHit (2^K) a q) : 2^t≤q := by
  by_contra! small
  have proj := dyadic_projection (N:=2^K) t (pow_dvd_pow 2 tK) a q ap aK hit.1 hit.2.1
  rw [hit.2.2.1,(positiveResidue_top_iff (Nat.two_pow_pos t) ap).mpr dv,
    (positiveResidue_top_iff (Nat.two_pow_pos t) (Nat.two_pow_pos K)).mpr (pow_dvd_pow 2 tK),
    positiveResidue_identity hit.1 small.le,(value_source _).top hit.1 small.le] at proj
  omega

/-- Big valuation keys. -/
def BigValKey (H : Leveled) (r : ℕ) (x : ℕ × ℕ × ℕ) : Prop := BigKey H r x ∧ ValKey H r x

def BigValBlock (H : Leveled) : Prop :=
  ∀ r, WellFounded (fun (x y : {x : ℕ × ℕ × ℕ // BigValKey H r x}) => NumLess H x.val y.val)

/-- The dyadic copy of a realized rail-`r` cap is a big valuation key on rail `r+1`. -/
theorem dyadic_bigValKey {r : ℕ} (X : RState H r) :
    BigValKey H (r+1) (X.val.stage,railCap H (r+1) X.val.stage,2^X.val.localCap.top) := by
  have v := dyadic_valKey X
  obtain ⟨P,⟨R⟩⟩ := X.prop.2
  have pt := realized_pivot_lt R
  refine ⟨⟨v.1,?_⟩,v⟩
  let K := railCap H (r+1) X.val.stage
  let t := X.val.localCap.top
  have tK : t<K := v.1.2.2 |> (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  change ∃ g, pivot H X.val.stage≤g ∧ FirstHit (2^K) (2^K-2^t) (2^g)
  have tp : 2^t<2^K := Nat.pow_lt_pow_right (by decide) tK
  have ap : 0<2^K-2^t := by omega
  obtain ⟨q,hq⟩ := firstHit_any_row ap (Nat.sub_le _ _)
  obtain ⟨g,_,qg⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((topColumn_iff_periods_dvd _).mp (dyadic_top K) _ _ ap (Nat.sub_le _ _) hq)
  have dv : 2^t∣2^K-2^t := Nat.dvd_sub (pow_dvd_pow 2 tK.le) dvd_rfl
  have ge := period_ge_of_dvd tK.le ap (Nat.sub_le _ _) dv hq
  rw [qg] at ge
  have gt : t≤g := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ge
  exact ⟨g,pt.le.trans gt,qg ▸ hq⟩

theorem capLT_realized_of_bigValBlock (b : BigValBlock H) (r : ℕ) :
    WellFounded (fun (X Y : RState H r) => CapLT X.val Y.val) := by
  let f (X : RState H r) : {x : ℕ × ℕ × ℕ // BigValKey H (r+1) x} := ⟨_,dyadic_bigValKey X⟩
  apply (InvImage.wf f (b (r+1))).mono
  intro X Y go
  have s := capLT_to_sameCap (X:=⟨X.val,X.prop.1⟩) (Y:=⟨Y.val,Y.prop.1⟩) go
  rw [sameCapLess_iff,key_dyadicCopy,key_dyadicCopy] at s
  exact s

/-- **Total F and the big-valuation block give raw rank existence.** -/
theorem general_rank_of_bigValBlock (H : Leveled) (b : BigValBlock H) :
    ∀ P, Valid P → Ranked P :=
  general_rank_of_realized H (capLT_realized_of_bigValBlock b) (realizedBlock_of_bigValBlock b)

theorem general_rank_of_F_and_bigValBlock (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n)
    (b : BigValBlock (leveled_of_F h)) : ∀ P, Valid P → Ranked P :=
  general_rank_of_bigValBlock _ b

theorem bigValBlock_of_sameCapBlock (b : SameCapBlock H) : BigValBlock H := fun r =>
  (InvImage.wf (fun x : {x : ℕ × ℕ × ℕ // BigValKey H r x} =>
    (⟨x.val,x.prop.1.1⟩ : {x : ℕ × ℕ × ℕ // Admissible H r x})) (b r)).mono
    (fun _ _ h => h)

/-- High keys (`2^pivot ∣ d`) are big valuation keys, so
`BigValBlock → HighBlock`. -/
theorem highKey_bigValKey {r : ℕ} {x : ℕ × ℕ × ℕ} (h : HighKey H r x) : BigValKey H r x := by
  obtain ⟨v,dv⟩ := h
  refine ⟨⟨v.1,?_⟩,v⟩
  have dp := v.1.2.1
  have dk := v.1.2.2
  have pk := v.2.1
  have ap : 0<2^x.2.1-x.2.2 := by omega
  obtain ⟨q,hq⟩ := firstHit_any_row ap (Nat.sub_le _ _)
  obtain ⟨g,_,qg⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((topColumn_iff_periods_dvd _).mp (dyadic_top _) _ _ ap (Nat.sub_le _ _) hq)
  have d2 : 2^(pivot H x.1)∣2^x.2.1-x.2.2 := Nat.dvd_sub (pow_dvd_pow 2 pk.le) dv
  have ge := period_ge_of_dvd pk.le ap (Nat.sub_le _ _) d2 hq
  rw [qg] at ge
  exact ⟨g,(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ge,qg ▸ hq⟩

#print axioms period_ge_of_dvd
#print axioms highKey_bigValKey
#print axioms dyadic_bigValKey
#print axioms capLT_realized_of_bigValBlock
#print axioms general_rank_of_bigValBlock
#print axioms general_rank_of_F_and_bigValBlock
#print axioms bigValBlock_of_sameCapBlock

end LogicUnity.CrossRepo.AppMovingRealBlockBigVal
