import LogicUnity.CrossRepo.DotWitnessReverseBlock

namespace LogicUnity.CrossRepo.DotWitnessReverseRoofSpace

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open RealizeTapeRecognition RealizeTapePointwise RealizeCompletion
open ReflectionCompletion AppMixedSuffix RawBLPWellFormed
open DotWitnessReverseBlock

variable {H : Leveled} {P : Pat} {k : ℕ} {xs : List ℕ}

/-- A bounded room in the old source also bounds the length of its
completion request list. Each new label consumes a separate full
dyadic shell between the owner and the original roof. The bound
is on every admitted source, independently of the chosen reply. -/
theorem old_roof_reserves_dyadic_space (H : Leveled) (s : Step P k) (X : Admitted P xs)
    {n : ℕ} (Z : read xs 0 < 2^n) (B : 2^n ≤ read xs (k+1)) :
    2^(n+(ask P k).length+1) ≤ read xs (k+2) := by
  let us := chosen H P k xs
  have F := s.chosen_ok H X
  let z := splice P k xs us
  have A : Admitted (target P k) z := s.lift X F
  have Eq := s.project_splice X.length us
  have q0 := congrArg (fun v => read v 0) Eq
  have qi := congrArg (fun v => read v (k+1)) Eq
  have qr := congrArg (fun v => read v (k+2)) Eq
  rw [read_project (by omega),show shift P k 0 = 0 by simp [shift,bump]] at q0
  rw [read_project (by have := s.fit; omega),
    show shift P k (k+1)=k+1 by simp [shift,bump]] at qi
  rw [read_project (by have := s.fit; omega),
    show shift P k (k+2)=k+1+((ask P k).length+1) by
      simp [shift,bump]; omega] at qr
  have L : k+1+((ask P k).length+1) < z.length := by rw [A.length,s.size]; have := s.fit; omega
  have Step := chart_dyadic_steps H A (show 0 < k+1 by omega) (q0.symm ▸ Z) (qi.symm ▸ B)
    ((ask P k).length+1) L
  change 2^(n+((ask P k).length+1)) ≤ read (splice P k xs us) (k+1+((ask P k).length+1)) at Step
  rw [qr] at Step
  simpa only [Nat.add_assoc] using Step

/-- If a proper completion has one request, the minimal dyadic
floor for the old roof is already two doublings above the owner
shell's base, even though only one old slot separates them. -/
theorem old_roof_single_request (H : Leveled) (s : Step P k) (X : Admitted P xs)
    (One : (ask P k).length = 1) {n : ℕ} (Z : read xs 0 < 2^n) (B : 2^n ≤ read xs (k+1)) :
    2^(n+2) ≤ read xs (k+2) := by
  simpa only [One,Nat.add_assoc] using old_roof_reserves_dyadic_space (H := H) s X Z B

#print axioms old_roof_reserves_dyadic_space
#print axioms old_roof_single_request

end LogicUnity.CrossRepo.DotWitnessReverseRoofSpace
