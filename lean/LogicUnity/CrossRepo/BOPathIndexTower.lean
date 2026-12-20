import LogicUnity.CrossRepo.BOPathIndexPair

/-!
# Lifting a normal enumerator along a linked block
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


def Lifts (V : Pat) (b : O) :=
  ∀ ⦃T : ℕ → Pat⦄ ⦃F : O → O⦄, Advances T F → EpsilonRange F →
    Advances (higher V T) (veblenWith F b)

def Lesser (P : Pat) :=
  ∀ ⦃W : Pat⦄ ⦃c : O⦄, Block W c → ∀ ⦃X⦄, StepR rawStep X P →
    Reaches X (stem++W) → Lifts W c

theorem Lesser.short (ih : Lesser P) (k : Block W x)
    (e : Reaches P (stem++W)) (ne : P≠stem++W) : Lifts W x := by
  cases e with
  | refl => exact False.elim (ne rfl)
  | tail w r => exact ih k r w

theorem Lifts.pow (u : Lifts V b) (s : Advances T F) (e : EpsilonRange F) (n : ℕ) :
    Advances ((higher V)^[n] T) (veblenWith F (b*(n : O))) := by
  induction n with
  | zero => simpa using s
  | succ n ih =>
    have w := u ih (e.level s.normal _)
    rw [LogicUnity.Lanes.AstraA6.veblenWith_rebase s.normal] at w
    rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one]
    exact w

theorem Lifts.repeat (u : Lifts V b) (p : 0 < b) (s : Advances T F) (e : EpsilonRange F)
    (h : Block U (veblenWith F (b*ω) x)) (l : 0<U.length) (n : ℕ) :
    Block (sequence (U++T (slot U)) (placed (pairAt (slot U)) V (slot (U++T (slot U)))) n)
      (veblenWith F (b*(n : O)) (veblenWith F (b*ω) x+1)) := by
  rw [pair_iter s.toSegment l]
  apply (u.pow s e n).step _ l
  rw [level_above s.normal ((isNormal_mul_right p).strictMono (natCast_lt_omega0 n))]
  exact h

theorem Lifts.first (u : Lifts V b) (p : 0 < b) :
    Lifts (V++[nodeRow 3 (slot V)]) (b*ω) := by
  intro T F s e
  refine ⟨s.toSegment.higher _,isNormal_veblenWith s.normal _,?_⟩
  intro U x h l
  let f (m : ℕ) := b*((2^(m+1) : ℕ) : O)
  have strict (m : ℕ) : f m < b*ω :=
    (isNormal_mul_right p).strictMono (natCast_lt_omega0 _)
  have cof : b*ω=⨆ m,f m := by
    unfold f
    rw [dyadic_subseq (f:=fun n : ℕ=>b*(n : O)) (by
      intro i j v
      exact mul_le_mul_right (by exact_mod_cast v) _),←Ordinal.mul_iSup,iSup_natCast]
  have z := u.repeat p s e h l 1
  rw [pair_iter s.toSegment l,Function.iterate_one,higher_open] at z
  rw [higher_first,←index_sup s.normal strict cof x]
  exact Block.close z (by simp [placed,pairAt]) (fun m=>u.repeat p s e h l _)


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Lesser.short
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Lifts.pow
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Lifts.repeat
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Lifts.first
