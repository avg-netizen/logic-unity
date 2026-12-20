import LogicUnity.CrossRepo.BOPathProductAnchor

/-!
# A rank law for substitution at a protected owner

Fixing the first owner gives multiplication. Other placements
only require checking the unit, countable suprema and the return
to that owner.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


variable {pivot : ℕ}

theorem unit : Block [] 1 :=
  Block.ofSolid (by simp [Linked]) (by simpa using leaf_solid)

variable {φ : O → O}

theorem build (law : Law pivot U a φ) (h : Block U a) (k : Block V b) (ih : Prev pivot U φ (stem++V)) :
    Block (layer pivot U V) (φ b) := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · simpa [layer,relabel,hasRankRaw_unique k.rank unit.rank,law.unit] using h
  have v := k.root.valid
  rw [←List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with z|⟨p,lo,fit,rfl⟩
  · exact transfer_m h k z ih
  rcases lo.eq_or_lt with e|l
  · subst p
    exact transfer_first law k ih
  · exact transfer_later law h k l fit (by simp) ih

private theorem accessible (law : Law pivot U a φ) (h : Block U a) (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → Reaches P (stem++V) → Block (layer pivot U V) (φ b) := by
  induction w with
  | intro P _ ih =>
    intro V b k r
    cases r with
    | refl =>
      apply build law h k
      intro W c q X e z
      exact ih X e q z
    | tail w e => exact ih _ e k w

theorem Law.apply (law : Law pivot U a φ) (h : Block U a) (k : Block V b) :
    Block (layer pivot U V) (φ b) :=
  accessible law h (raw_calls_accessible k.rank) k (.refl _)

theorem law_mul (U : Pat) (a : O) : Law 0 U a (fun x=>a*x) := by
  refine ⟨mul_one _,fun g=>by rw [Ordinal.mul_iSup],?_⟩
  intro W c _ f
  rw [show jump 0 U.length 3=3 from rfl,←mul_assoc]
  exact f.first

theorem Block.mul (h : Block U a) (k : Block V b) : Block (product U V) (a*b) := by
  rw [←layer_mul]
  exact (law_mul U a).apply h k

theorem as_product (U V : Pat) : stem++product U V=put U V :=
  (List.append_assoc ..).symm

theorem Block.literal (h : Block U a) (k : Block V b) :
    Root (put U V) ∧ HasRankRaw (put U V) (a*b) := by
  rw [←as_product]
  exact ⟨(h.mul k).root,(h.mul k).rank⟩


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.unit
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.build
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Law.apply
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.law_mul
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.mul
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.literal
