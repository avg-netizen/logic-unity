import LogicUnity.CrossRepo.BOPathIndexPass

/-!
# Every linked rank gives a level of the Veblen hierarchy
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
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}

open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction

variable {T : ℕ → Pat} {F G : O → O}

open Order (IsNormal)


theorem Lesser.build (ih : Lesser (stem++V)) (k : Block V b) : Lifts V b := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · intro T F s e
    rw [hasRankRaw_unique k.rank unit.rank,veblenWith_one s.normal,higher_unit]
    exact s.upgrade e
  have v := k.root.valid
  rw [←List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with z|⟨p,lo,fit,rfl⟩
  · exact ih.up k z
  rcases lo.eq_or_lt with w|l
  · subst p
    obtain ⟨c,j,e⟩ := k.prefix
    have small := ih.short j e (by intro eq;have := congrArg List.length eq;simp at this)
    rw [hasRankRaw_unique k.rank j.first.rank]
    exact small.first j.positive
  exact ih.later k l fit (by simp)

private theorem lift_accessible (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → Reaches P (stem++V) → Lifts V b := by
  induction w with
  | intro P _ ih =>
    intro V b k r
    cases r with
    | refl =>
      refine Lesser.build ?_ k
      intro W c q X e z
      exact ih X e q z
    | tail w e => exact ih _ e k w

theorem Block.lifts (k : Block V b) : Lifts V b :=
  lift_accessible (raw_calls_accessible k.rank) k (.refl _)

theorem eps_range : EpsilonRange (fun x=>ε_ x) := by
  intro x
  exact omega0_opow_epsilon x

theorem Block.veblen_step (k : Block V b) : Advances (higher V epsStep) (veblen (1+b)) := by
  have w := k.lifts base_step eps_range
  change Advances _ (veblenWith (veblenWith (fun x : O=>(ω:O)^x) 1) b) at w
  rw [LogicUnity.Lanes.AstraA6.veblenWith_rebase (isNormal_opow one_lt_omega0)] at w
  exact w


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Lesser.build
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.lifts
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.eps_range
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.veblen_step
