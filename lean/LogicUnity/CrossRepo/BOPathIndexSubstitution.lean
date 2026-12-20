import LogicUnity.CrossRepo.BOPathIndexAction

/-!
# Substitution of any linked block for an index increment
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


theorem Advances.build (s : Advances T F) (k : Block V b) (ih : Smaller T F (stem++V)) :
    Acts (placed T V) F b := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · rw [hasRankRaw_unique k.rank unit.rank]
    intro U a u l
    simpa [placed,relabel] using s.step u l
  have v := k.root.valid
  rw [←List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with z|⟨p,lo,fit,rfl⟩
  · intro U a u l
    rw [place_at]
    exact transfer_m (φ:=fun x=>F (a+x)) (s.step u l) k z (ih.prev u l)
  rcases lo.eq_or_lt with e|l
  · subst p
    exact s.return_first k ih
  exact s.return_later k l fit (by simp) ih

private theorem Advances.accessible (s : Advances T F) (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → Reaches P (stem++V) → Acts (placed T V) F b := by
  induction w with
  | intro P _ ih =>
    intro V b k r
    cases r with
    | refl =>
      apply s.build k
      intro W c q X e z
      exact ih X e q z
    | tail w e => exact ih _ e k w

theorem Advances.index (s : Advances T F) (k : Block V b) : Acts (placed T V) F b :=
  s.accessible (raw_calls_accessible k.rank) k (.refl _)

def epsStep (j : ℕ) : Pat := [stub j,nodeRow j (j+1)]

theorem base_step : Advances epsStep (fun x=>ε_ x) := by
  refine ⟨⟨fun j _=>⟨_,rfl⟩,?_⟩,isNormal_veblen 1,?_⟩
  · intro j g c e l d
    simp [epsStep,stub,liftAt,nodeRow,mapRow,sh,show j≠0 by omega,
      show ¬j<c by omega,show ¬j+1<c by omega,show ¬j+2<c by omega,
      show 3<c by omega,e]
    omega
  intro U a h _
  simpa only [advance,closeAt,slot_add,List.length_singleton,List.append_assoc,
    List.cons_append,List.nil_append,epsStep] using h.next

theorem epsilon_add (h : Block U (ε_ a)) (k : Block V b) :
    Block (U++placed epsStep V (slot U)) (ε_ (a+b)) := by
  apply base_step.index k h
  by_contra! e
  obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero e)
  exact (one_lt_omega0.trans (omega0_lt_epsilon _)).ne
    (hasRankRaw_unique unit.rank h.rank)


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.build
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.index
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.base_step
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.epsilon_add
