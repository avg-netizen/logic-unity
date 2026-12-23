import LogicUnity.CrossRepo.DotWitnessReverseCarryOrigins
import LogicUnity.CrossRepo.DotWitnessReverseOwnerBarrier
import LogicUnity.CrossRepo.DotWitnessReverseGap

namespace LogicUnity.CrossRepo.DotWitnessReverseCarryPins

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open RealizeQiUniversality RealizeAbstractTables
open AppPartialCopy AppMixedSuffix ReflectionCompletion
open RawBLPWellFormed RawOrderedCopy
open RealizeTapeRecognition RealizeTapePointwise RealizeCompletion
open DotWitnessReverseThinBarrier DotWitnessReverseCarryOrigins

variable {H : Leveled} {P : Pat} {k : ℕ} {xs : List ℕ}

/-- An earlier source pin than the lower gap endpoint maps to
a named positive-position coordinate before the owner. -/
theorem earlier_pin_name (s : Step P k) {w : (initial H).A}
    (W : RowActs (initial H) w ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2)
    {i : ℕ} (I : i ∈ (P[k]'s.fit).1) (Lo : i < gapLo (P[k]'s.fit)) :
    ∃ j, 0 < j ∧ j < k+1 ∧ (initial H).act w (read xs i) = read xs j := by
  let r := P[k]'s.fit
  change RowActs (initial H) w (r.1.map (read xs)) r.2 at W
  change i ∈ r.1 at I
  change i < gapLo r at Lo
  have R : RowAt (k+1) r := s.valid.rows k s.fit
  obtain ⟨Len,Width⟩ := suitable_size R s.suit
  obtain ⟨x,X,xi⟩ := List.mem_iff_getElem.mp I
  let a := r.2-1
  have AP : a < r.1.length := by dsimp [a]; omega
  have aEq : gapLo r = r.1[a] := List.getD_eq_getElem _ _ AP
  have tab := List.pairwise_iff_getElem.mp R.increasing
  have xA : x < a := by
    by_contra! L
    have small : r.1[a] ≤ r.1[x] := L.eq_or_lt.elim
      (fun E => by subst x; rfl) (fun L => (tab a x AP X L).le)
    rw [aEq,←xi] at Lo
    exact Lo.not_ge small
  have B : x+r.2 < r.1.length := by dsimp [a] at xA; omega
  let j := r.1[x+r.2]
  have b0 : 0 < x+r.2 := by omega
  have one : 0 < j := (Nat.zero_le _).trans_lt (tab 0 (x+r.2) (b0.trans B) B b0)
  have O : r.1.length-2 < r.1.length := by omega
  have XO : x+r.2 < r.1.length-2 := by dsimp [a] at xA; omega
  have jo : j < k+1 := by
    have eq := R.own
    unfold fromEnd at eq
    rw [List.getD_eq_getElem _ _ O] at eq
    exact (tab (x+r.2) (r.1.length-2) B O XO).trans_eq eq
  have W' := row_image W x B
  rw [List.getD_eq_getElem _ _ X,List.getD_eq_getElem _ _ B,xi] at W'
  exact ⟨j,one,jo,W'⟩

/-- The unique origin of any short first-carry reply is not an active
row pin: that would name the dyadic boundary below the owner, which
every admitted chart must skip over to at least twice the boundary. -/
theorem short_carry_origin_off_pins (s : Step P k) (X : Admitted P xs)
    {w : (initial H).A}
    (W : RowActs (initial H) w ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2)
    {n i t : ℕ} (N : 0 < n) (I : i ∈ (P[k]'s.fit).1)
    (Lo : i < gapLo (P[k]'s.fit)) (G : gapLo (P[k]'s.fit) < t) (T : t < xs.length)
    (Link : Triple (read xs i) (read xs (gapLo (P[k]'s.fit))) (read xs t))
    (Owner : read xs (k+1) = 2^n+1)
    (Short : (initial H).act w (read xs t) < 2*2^n) : False := by
  have C := read_lt X.sorted Lo (G.trans T)
  have A := read_lt X.sorted G T
  obtain ⟨Own,_⟩ := DotWitnessReverseGap.owner_images s W
  have B : 2^n ≤ (initial H).act w (read xs (gapLo (P[k]'s.fit))) := by rw [Own,Owner]; omega
  obtain ⟨B,E⟩ := origin_must_land_in_band H w C A Link B Short
  rw [Own,Owner] at E
  have Edge : (initial H).act w (read xs i) = 2^n := by omega
  obtain ⟨j,J,JO,Arc⟩ := earlier_pin_name s W I Lo
  have Dyad : read xs j = 2^n := Arc.symm.trans Edge
  have O : k+1 < xs.length := by rw [X.length]; have := s.fit; omega
  have Pos : 0 < read xs j := by rw [Dyad]; exact Nat.two_pow_pos _
  have Div : 2^n ∣ read xs j := by rw [Dyad]
  have Contr := aligned_later_bound X J JO O Pos Div
  rw [Dyad,Owner] at Contr
  have D : 1 < (2:ℕ)^n := Nat.one_lt_two_pow N.ne'
  omega

#print axioms earlier_pin_name
#print axioms short_carry_origin_off_pins

end LogicUnity.CrossRepo.DotWitnessReverseCarryPins
