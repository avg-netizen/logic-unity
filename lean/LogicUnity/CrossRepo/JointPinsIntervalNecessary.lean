import LogicUnity.CrossRepo.JointPinsIntervalMeasured

/-!
# Equalizers are invariant under common right factors

This gives the precise test that the paired realization fails. The
three required squares are consequences of literal word equalities.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge RealizeQiSource
namespace Intervals
universe u v
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {B : EmbeddingAlgebra X}
  (z : B.A) {a b c d i q : ℕ}
local notation "ax" => kappa B z
local notation "J" => uWord B z

theorem equalizer {u v w : B.A} (h : B.app u w = B.app v w) {x : X}
    (t : B.act u x = B.act v x) :
    B.act u (B.act w x) = B.act v (B.act w x) := by
  rw [←B.act_app,h,t,B.act_app]

theorem required (h : a < b) (l : c < a) (k : b ≤ d) {x : X}
    (t : B.act (W z a b) x = B.act (J d) x) :
    B.act (W z a b) (B.act (W z c d) x) = B.act (J d) (B.act (W z c d) x) :=
  equalizer (w:=W z c d) ((nested z h l k).trans
    (insert z (l.trans (h.trans_le k)) le_rfl).symm) t

open Products.Abstract (prev)

theorem three_squares (n : ℕ) :
    ∃ L Q : X → X,
      (∀ x, B.act (prev z n) (L x) = B.act (prev z (n+2)) (B.act (prev z n) x)) ∧
      (∀ x, Q (B.act (prev z (n+1)) x) = B.act (prev z (n+1)) (L x)) ∧
      (∀ x, Q (B.act (J (n+3)) x) = B.act (J (n+3)) (L x)) := by
  refine ⟨B.act (W z n (n+3)),B.act (W z n (n+4)),fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [←B.act_app,expose z (show n < n+2 by omega),two z (n+2)]
  · rw [←B.act_app (prev z (n+1)),←two,nested z (by omega : n+1 < n+3)
      (by omega : n < n+1) (le_refl (n+3))]
  rw [←B.act_app (J (n+3)),insert z (by omega : n < n+3) le_rfl]

theorem no_embedding (B : EmbeddingAlgebra ℕ) (z : B.A) (n : ℕ)
    (r : ∀ i, B.act (prev z i) = PairSlots.R i)
    (j : B.act (uWord B z (n+3)) = PairSlots.J (n+3)) : False := by
  have t := three_squares z n
  simp only [r,j] at t
  exact Obstruction.no_maps n t

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.equalizer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.required
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.three_squares
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.no_embedding
