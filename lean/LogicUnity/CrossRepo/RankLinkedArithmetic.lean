import LogicUnity.CrossRepo.RankLinkedLaw

/-!
# Multiplication and exponentiation on all ranked stable linked tapes

The rank-one case at a nonempty base really occurs with deletions.
-/

namespace LogicUnity.CrossRepo.RankLinked
open BOPath BOPath.Above BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


variable {pivot : ℕ} {z e : O} {φ F G : O → O} {T : ℕ → Pat}

variable {α β : O}


theorem one_placement (k : Tape V b) (u : Tape U (φ 0))
    (l : ∀ g : ℕ → O, φ (⨆ m,g m) = ⨆ m,φ (g m))
    (t : ∀ W α, Tape W ((ω:O)^α) → Tape (layer pivot U W) (φ α) →
      Tape (layer pivot U (W++[nodeRow 3 ((stem++W).length+1)])) (φ (α+1))) :
    ∃ α : O, b = (ω:O)^α ∧ Tape (layer pivot U V) (φ α) := by
  let g : Placement := ⟨pivot,U,φ⟩
  have rules : Rules (fun x => x=g) := by
    refine ⟨by rintro _ rfl;exact u,by rintro _ rfl;exact l,?_⟩
    rintro W α w r _ rfl
    exact t _ _ w (r g rfl)
  obtain ⟨α,e,h⟩ := rules.evaluate k
  exact ⟨_,e,h g rfl⟩

theorem Tape.mul (h : Tape U a) (k : Tape V b) : Tape (product U V) (a*b) := by
  obtain ⟨α,rfl,r⟩ := one_placement (pivot:=0) (φ:=fun α => a*(ω:O)^α) (U:=U)
    k (by simp;exact h) (fun g => by
      rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,Ordinal.mul_iSup])
    (by
      intro W α w s
      rw [layer_node (by simp) le_rfl,show jump 0 U.length 3=3 from rfl,
        opow_add_one,←mul_assoc]
      exact s.first)
  rwa [layer_mul] at r

theorem Tape.finite (h : Tape U a) (n : ℕ) :
    Tape (RawTransientClosure.copies 4 U n) (a^(n : O)) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using empty
  | succ n ih =>
    rw [Nat.cast_succ,opow_add_one]
    simpa only [product,liftAt,copies_len,RawTransientClosure.copies] using ih.mul h

theorem Tape.one_le (h : Tape U a) : 1 ≤ a := by
  obtain ⟨α,rfl⟩ := h.power
  simpa using (isNormal_opow one_lt_omega0).monotone (show 0 ≤ α from zero_le)

theorem Tape.omega (h : Tape U a) (u : 0 < U.length) :
    Tape (U++[nodeRow 4 ((stem++U).length+1)]) (a^(ω:O)) := by
  have d : (⨆ m : ℕ, a^((2^(m+1) : ℕ) : O)) = a^(ω:O) := by
    rcases h.one_le.eq_or_lt with rfl|l
    · simp
    simpa using dyadic l 1
  have z := Tape.close (U:=[]) (V:=U) (a:=a) (g:=fun m=>a^((2^(m+1) : ℕ) : O))
    h u (fun m=>h.finite (2^(m+1)))
  rw [d] at z
  exact z

theorem Tape.opow (h : Tape U a) (k : Tape V b) (n : 0 < U.length) :
    Tape (layer 1 U V) (a^b) := by
  obtain ⟨α,rfl,r⟩ := one_placement (pivot:=1) (φ:=fun α => a^((ω:O)^α)) (U:=U)
    k (by simp;exact h) (fun g => by
      rcases h.one_le.eq_or_lt with rfl|l
      · simp
      rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,
        (isNormal_opow l).map_iSup bddAbove_of_small])
    (by
      intro W α w s
      rw [layer_node (by simp) le_rfl,show jump 1 U.length 3=4 by simp [jump,Nat.min_eq_left n],
        opow_add_one,opow_mul]
      exact s.omega (by simp [layer,relabel];omega))
  exact r

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.one_placement
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.mul
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.finite
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.one_le
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.omega
#print axioms LogicUnity.CrossRepo.RankLinked.Tape.opow
