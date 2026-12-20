import LogicUnity.CrossRepo.BOPathIndexCore

/-!
# Starting a segment just before its first enumerated value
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

/-- A segment can be used once from z to enter the range at its least point. -/
structure Launch (T : ℕ → Pat) (F : O → O) (z : O) : Prop extends Advances T F where
  below : z < F 0
  enter : ∀ ⦃U⦄, Block U z → 0<U.length → Block (U++T (slot U)) (F 0)

noncomputable def prepend (z : O) (F : O → O) (x : O) :=
  if x=0 then z else F (x-1)

theorem prepend_zero (z : O) (F : O → O) : prepend z F 0=z := if_pos rfl

theorem prepend_tail (z : O) (F : O → O) (x : O) : prepend z F (1+x)=F x := by
  have p : 0 < 1+x := zero_lt_one.trans_le le_self_add
  rw [prepend,if_neg p.ne',Ordinal.add_sub_cancel]

theorem zero_or_tail (x : O) : x=0 ∨ ∃ y, x=1+y := by
  rcases eq_or_lt_of_le (show 0≤x from zero_le) with w|p
  · exact Or.inl w.symm
  exact Or.inr ⟨_,(Ordinal.add_sub_cancel_of_le (show 1≤x by simpa [Order.succ_eq_add_one] using Order.succ_le_iff.mpr p)).symm⟩

theorem prepend_normal (v : IsNormal F) (e : z < F 0) : IsNormal (prepend z F) := by
  rw [Order.isNormal_iff]
  constructor
  · intro x y p
    obtain rfl|⟨j,rfl⟩ := zero_or_tail y
    · exact False.elim (not_lt_zero p)
    rw [prepend_tail]
    obtain rfl|⟨i,rfl⟩ := zero_or_tail x
    · rw [prepend_zero]
      exact e.trans_le (v.monotone zero_le)
    rw [prepend_tail]
    exact v.strictMono ((isNormal_add_right _).strictMono.lt_iff_lt.mp p)
  intro x l a h
  have g : 1 < x := by simpa [Order.succ_eq_add_one,bot_eq_zero] using l.succ_lt l.bot_lt
  have w := Ordinal.add_sub_cancel_of_le g.le
  rw [prepend,if_neg (zero_lt_one.trans g).ne']
  refine (Order.isNormal_iff.mp v).2 _ (isSuccLimit_sub l.isSuccPrelimit g) _ ?_
  intro y t
  rw [←prepend_tail z F y]
  exact h _ (((isNormal_add_right _).strictMono t).trans_eq w)

theorem Launch.prepend_step (s : Launch T F z) : Advances T (prepend z F) := by
  refine ⟨s.toSegment,prepend_normal s.normal s.below,?_⟩
  intro U a h l
  obtain rfl|⟨i,rfl⟩ := zero_or_tail a
  · rw [prepend_zero] at h
    rw [zero_add,show (1:O)=1+0 by simp,prepend_tail]
    exact s.enter h l
  rw [prepend_tail] at h
  rw [add_assoc,prepend_tail]
  exact s.step h l


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.prepend_zero
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.prepend_tail
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.zero_or_tail
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.prepend_normal
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Launch.prepend_step
