import LogicUnity.CrossRepo.BOPathIndexSeed

/-!
# Entering the first level along a block with a return to the low address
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


variable {z : O}

theorem Launch.lt_level (s : Launch T F z) (b : O) : z < veblenWith F b 0 := by
  have t := veblenWith_left_monotone s.normal 0 (show (0:O)≤b from zero_le)
  change veblenWith F 0 0 ≤ veblenWith F b 0 at t
  rw [veblenWith_zero] at t
  exact s.below.trans_le t

def Enters (V : Pat) (b : O) :=
  ∀ ⦃T : ℕ → Pat⦄ ⦃F : O → O⦄ ⦃z⦄, Launch T F z → EpsilonRange F → (ω:O)^z=z →
    Launch (higher V T) (veblenWith F b) z

def Earlier (P : Pat) :=
  ∀ ⦃W : Pat⦄ ⦃c : O⦄, Block W c → ∀ ⦃X⦄, StepR rawStep X P →
    Reaches X (stem++W) → Enters W c

theorem Earlier.short (ih : Earlier P) (k : Block W x)
    (e : Reaches P (stem++W)) (ne : P≠stem++W) : Enters W x := by
  cases e with
  | refl => exact False.elim (ne rfl)
  | tail w r => exact ih k r w

theorem Enters.pow (u : Enters V b) (s : Launch T F z) (e : EpsilonRange F)
    (r : (ω:O)^z=z) (n : ℕ) :
    Launch ((higher V)^[n] T) (veblenWith F (b*(n : O))) z := by
  induction n with
  | zero => simpa using s
  | succ n ih =>
    have w := u ih (e.level s.normal _) r
    rw [LogicUnity.Lanes.AstraA6.veblenWith_rebase s.normal] at w
    rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one]
    exact w

theorem Enters.first (u : Enters V b) (k : Block V b) :
    Enters (V++[nodeRow 3 (slot V)]) (b*ω) := by
  intro T F z s e r
  refine ⟨k.first.lifts s.toAdvances e,s.lt_level _,?_⟩
  intro U h l
  have v := isNormal_veblenWith_zero s.normal (e.pos 0)
  have cof : (⨆ m : ℕ, veblenWith F (b*((2^(m+1) : ℕ) : O)) 0)=veblenWith F (b*ω) 0 := by
    rw [dyadic_subseq (f:=fun n : ℕ=>veblenWith F (b*(n : O)) 0) (by
      intro i j d
      exact v.monotone (mul_le_mul_right (by exact_mod_cast d) _)),
      ←v.map_iSup bddAbove_of_small,←Ordinal.mul_iSup,iSup_natCast]
  have p := (u s e r).enter h l
  rw [higher_open] at p
  rw [higher_first,←cof]
  refine Block.close p (by simp [placed,pairAt]) fun m=>?_
  rw [pair_iter s.toSegment l]
  exact (u.pow s e r _).enter h l


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Launch.lt_level
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Earlier.short
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Enters.pow
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Enters.first
