import LogicUnity.CrossRepo.CodexForwardAbove

/-!
# A small offset is enough to refute the solver below eight widths

The offset test is one raw table equality and one divisibility test.
In particular the canonical shifted cell suffices at any endpoint in
this band. No search among competing good answers is needed.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open AppFiniteSourceSupply
open RealizeTapePointwise (Scale pow_le pow_lt exp_le Triple triple_iff numeral_at pairWord)
open RealizeTapePointwise.Width (red_eq)
open GeminiWitnessForwardBand (slice_residue_eq_seed_iff)
open GeminiWitnessForwardWindow (good_slice_above_floor_ge)

variable {q d n x y W N : ℕ}

def OffsetAt (q d n x : ℕ) : Prop :=
  0 < x ∧ x < 2^(2^(q+d+d)) ∧ 2^(2^(q+d+1)+1) ∣ x ∧
    value (2^(2^(q+n)+1)) x (2^(2^(q+d+d))) = 2^(2^(q+n))

theorem Frame.seed_action (r : Frame q d) (rn : 2^(q+d+d) < N) :
    actN N (pairWord (2^q) (2^(q+d))) (2^(q+d)) = 2^(q+d+d) := by
  have gap := r.room
  have lower : Triple (2^q) (2^(q+d)) (2^(q+d+d)) := by
    obtain ⟨k,e⟩ := r.gap
    have de : 2^(k+1)=d+d := by rw [pow_succ,e,Nat.mul_two]
    have dv : 2^(k+1) ∣ q := by rw [de];exact r.aligned
    have t := (Scale.divides dv).jump
    rw [de,←e,←Nat.add_assoc] at t
    exact t
  exact (DotWitnessRaisedBand.canonical_triple r.source (Nat.two_pow_pos _)
    (pow_lt (by omega)) lower rn).2.2.1

theorem Range.offset_fit (r : Range q d n) (n8 : n < 8*d) (v : OffsetAt q d n x) :
    Fits q d n (x + seed q d) := by
  let R := 2^(q+d+d)
  let W := 2^(q+n)
  let h := shiftWord (x-1)
  let w := pairWord (2^q) (2^(q+d))
  have roof := r.top
  have floor := r.bottom
  have room := r.room
  have rw' : R ≤ W := pow_le (by omega)
  have rn := rw'.trans_lt (Nat.lt_succ_self W)
  obtain ⟨xp,xr,dv,hit⟩ := v
  have ev : evalL (W+1) h = x := numeral_at xp (xr.trans (pow_lt rn)).le
  have live : actN (W+1) h R = W := (cell rw').mpr (by rw [ev];exact hit)
  have lo : 2^(q+d+1) < sigN (W+1) h :=
    (sigN_at_table h ((pow_lt (by omega : q+d+1 < q+d+d)).trans rn)).mpr (by rwa [ev])
  have low : 2^(q+d) < sigN (W+1) h := (pow_lt (by omega)).trans lo
  have hi : sigN (W+1) h < R := by
    apply lt_of_not_ge
    rw [sigN_at_table h rn.le,ev]
    exact Nat.not_dvd_of_pos_of_lt xp xr
  have cost := (r.toFrame.band_live low hi (live.trans_lt (Nat.lt_succ_self W))).trans_eq live
  have nn := exp_le cost
  have rw'' : R < W := pow_lt (by omega)
  have cap : W < 2^(q+8*d) := pow_lt (by omega)
  have ex : ExactCut R W (2^(q+d)-1) := r.toFrame.exact_eight (by omega) cap.le
  have t := ex.extract (Nat.pred_lt (Nat.two_pow_pos _).ne') r.gap
    (dvd_add r.toFrame.divides (dvd_refl _)) room rw'' (Nat.lt_succ_self W) low hi live
  have no := r.toFrame.no_previous rw'' cap t
  obtain ⟨sp,ss⟩ := r.toFrame.seed_size
  have sr : seed q d < 2^R := ((Nat.le_succ _).trans_lt ss).trans_le (pow_le (pow_le (Nat.le_add_right ..)))
  have size : x + seed q d < 2^W := by
    have u := pow_le (show R+1 ≤ W from rw'')
    rw [pow_succ] at u
    change x < 2^R at xr
    omega
  have xn := size.trans (pow_lt (Nat.lt_succ_self _))
  have add := r.toFrame.offset_sum no rw'' low live ev xn
  have e : evalL (W+1) w = seed q d := numeral_at sp (sr.trans (pow_lt rn)).le
  have sum : evalL (W+1) (.dot h w) = x + seed q d := by
    change value _ (evalL (W+1) h) (evalL (W+1) w) = _
    rw [ev,e];exact add
  have action := actN_app (W+1) h w (2^(q+d))
  rw [actN_fix low,r.toFrame.seed_action rn,live] at action
  refine ⟨by omega,size,?_,?_⟩
  · apply (slice_residue_eq_seed_iff room).mp
    have mod := (Nat.modEq_zero_iff_dvd.mpr dv).add_right (seed q d)
    rw [Nat.zero_add] at mod
    have u : seed q d ≤ 2^(2^(q+d+1)+1) :=
      (Nat.le_succ _).trans (ss.le.trans (pow_le ((pow_le (Nat.le_succ _)).trans (Nat.le_succ _))))
    exact (red_eq (by omega) sp mod).trans (positiveResidue_identity sp u)
  have ans := (cell (pow_le (show q+d ≤ q+n by omega))).mp action
  rwa [sum] at ans

theorem Range.offset_beats (r : Range q d n) (H : Leveled)
    (wide : 8 ≤ d) (n8 : n < 8*d) (v : OffsetAt q d n x)
    (s : Fits q d n y) (ok : Base q d (d-1) y) :
    x + seed q d < y := by
  have high : 2^(q+(d+d)) < 2^(q+n) := by
    rcases r.bottom.eq_or_lt with e|l
    · have sl := r.offset_fit n8 v
      rw [←e] at sl
      exact False.elim (v.1.ne' (by have := r.only H sl;omega))
    exact pow_lt (Nat.add_lt_add_left l _)
  have p := good_slice_above_floor_ge r H high s ok
  have div := (r.window_residue wide n8.le (by omega) (by omega) s).mp ok
  have bound := Nat.le_of_dvd (by have := Nat.two_pow_pos (2^(q+d+(d-1))+1);omega) div
  have := v.2.1
  omega

theorem Range.offset_failure (r : Range q d n) (H : Leveled)
    (wide : 8 ≤ d) (n8 : n < 8*d) (v : OffsetAt q d n x) :
    ¬ Every H q d n := by
  intro all
  obtain ⟨y,l,sy,ok⟩ := (r.arithmetic_all H (by omega)).mp all _ (r.offset_fit n8 v)
  exact (r.offset_beats H wide n8 v sy ok).not_ge l

theorem Range.window_cell_failure (r : Range q d n) (H : Leveled)
    (wide : 8 ≤ d) (n8 : n < 8*d)
    (v : JumpCell (2^(q+d+d/2)) (2^(q+d+d)) (2^(q+n))) :
    ¬ DyadicTests.Universal H := by
  have mr : 2^(q+d+d/2) < 2^(q+d+d) := pow_lt (by omega)
  have lo : 2^(q+d+1) < 2^(q+d+d/2) := pow_lt (by omega)
  have dv := Nat.dvd_sub (pow_dvd_pow 2 (lo.trans mr : 2^(q+d+1)+1 ≤ 2^(q+d+d)))
    (pow_dvd_pow 2 (show 2^(q+d+1)+1 ≤ 2^(q+d+d/2) from lo))
  have small : 2^(2^(q+d+d)) - 2^(2^(q+d+d/2)) < 2^(2^(q+d+d)) :=
    Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have fail := r.offset_failure H wide n8 ⟨Nat.sub_pos_of_lt (pow_lt mr),small,dv,v⟩
  exact fun all => fail fun L p ne => all _ _ (r.step H p ne) _ (r.front H L)

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.offset_fit
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.offset_failure
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Range.window_cell_failure
