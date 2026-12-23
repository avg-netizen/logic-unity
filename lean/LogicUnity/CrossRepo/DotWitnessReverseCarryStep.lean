import LogicUnity.CrossRepo.DotWitnessReverseCarryDescent
import LogicUnity.CrossRepo.DotWitnessReverseCarryPins

namespace LogicUnity.CrossRepo.DotWitnessReverseCarryStep

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open RealizeQiUniversality RealizeAbstractTables
open AppPartialCopy AppMixedSuffix ReflectionCompletion
open RawBLPWellFormed RawOrderedCopy
open RealizeTapeRecognition RealizeTapePointwise RealizeCompletion
open DotWitnessReverseThinBarrier DotWitnessReverseCarryPins DotWitnessReverseCarryDescent

variable {H : Leveled} {P : Pat} {k : ℕ} {xs us : List ℕ}

/-- The apparent dip in the adjacent-chart bound at the first point
after a dyadic carry is not realizable by any proper completion
witness. Its active row would have to name the carry boundary at
an earlier positive chart position. -/
theorem actual_first_carry_reply_bound (s : Step P k) (X : Admitted P xs)
    {w : (initial H).A}
    (W : RowActs (initial H) w ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2)
    {t n : ℕ} (T : t ∈ ask P k) (N : 0 < n)
    (Owner : read xs (k+1) = 2^n+1) :
    2*2^n ≤ (initial H).act w (read xs t) := by
  by_contra! Short
  let r := P[k]'s.fit
  let i := gapLo r
  have R : RowAt (k+1) r := s.valid.rows k s.fit
  obtain ⟨Len,Width⟩ := suitable_size R s.suit
  have iEq : i = r.1[r.2-1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have below : r.1[0]'(by omega) < i := iEq.symm ▸
    (List.pairwise_iff_getElem.mp R.increasing 0 (r.2-1) (by omega) (by omega) (by omega))
  have IP : 0 < i := (Nat.zero_le _).trans_lt below
  have IT : i < t := (s.gap.2 _ T).1
  have TL : t < xs.length := by rw [X.length]; have := s.request_lt T; omega
  obtain ⟨A,_⟩ := DotWitnessReverseGap.owner_images s W
  rw [Owner] at A
  obtain ⟨I,Zero⟩ := first_carry_descent H X i IP t IT TL w n A Short
  have Z : r.1[0]'(by omega) = 0 := by omega
  have M : 0 ∈ r.1 := Z ▸ List.getElem_mem (by omega : 0 < r.1.length)
  have L : 0 < gapLo r := IP
  obtain ⟨j,J,JL,Image⟩ := earlier_pin_name s W M L
  have Rj : read xs j = 2^n := Image.symm.trans Zero
  have KL : k+1 < xs.length := by rw [X.length]; have := s.fit; omega
  have bPos : 0 < read xs j := by rw [Rj]; exact Nat.two_pow_pos _
  have bDiv : 2^n ∣ read xs j := by rw [Rj]
  have Bound := aligned_later_bound X J JL KL bPos bDiv
  rw [Rj,Owner] at Bound
  have P : 1 < (2:ℕ)^n := Nat.one_lt_two_pow N.ne'
  omega

theorem feasible_first_carry_reply_bound (s : Step P k) (X : Admitted P xs)
    (F : s.Feasible H xs us) {j n : ℕ} (J : j < (ask P k).length) (N : 0 < n)
    (Owner : read xs (k+1) = 2^n+1) :
    2*2^n ≤ read us j := by
  obtain ⟨w,W,rfl⟩ := F
  have R := actual_first_carry_reply_bound s X W (List.getElem_mem J) N Owner
  have B : j < (((ask P k).map (read xs)).map ((initial H).act w)).length := by simpa using J
  rw [RealizeTapePointwise.read_pos B]
  simp only [List.getElem_map]
  exact R

#print axioms actual_first_carry_reply_bound
#print axioms feasible_first_carry_reply_bound

end LogicUnity.CrossRepo.DotWitnessReverseCarryStep
