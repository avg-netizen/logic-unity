import LogicUnity.CrossRepo.BOPathIndexTail

/-!
# The level at the current rank and the first value there strictly above that rank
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


noncomputable def after (F : O → O) (a : O) (x : O) := F (a+1+x)

theorem Advances.after (s : Advances T F) (a : O) : Launch T (Product.after F a) (F a) := by
  refine ⟨⟨s.toSegment,s.normal.comp (isNormal_add_right (a+1)),?_⟩,?_,?_⟩
  · intro U b h l
    unfold Product.after at *
    rw [←add_assoc]
    exact s.step h l
  · rw [Product.after,add_zero]
    exact s.normal.strictMono (lt_add_one _)
  intro U h l
  rw [Product.after,add_zero]
  exact s.step h l

theorem after_tail (v : IsNormal F) (a : O) : Tail F (after F a) (F a) := by
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨v.strictMono ((lt_add_one _).trans_le le_self_add),_,rfl⟩
  rintro ⟨p,x,rfl⟩
  have h : a+1≤x := Order.succ_le_iff.mpr (v.strictMono.lt_iff_lt.mp p)
  exact ⟨x-(a+1),by rw [after,Ordinal.add_sub_cancel_of_le h]⟩

noncomputable def diagonalStep (F : O → O) (x : O) :=
  if veblenWith F x 0=x then veblenWith F x 1 else veblenWith F x 0

theorem diagonal_lt (v : IsNormal F) (e : EpsilonRange F) (x : O) :
    x < diagonalStep F x := by
  rw [diagonalStep]
  split
  next h => exact h.symm.trans_lt ((isNormal_veblenWith v x).strictMono zero_lt_one)
  next h => exact (left_le_veblenWith v (e.pos 0) x 0).lt_of_ne (Ne.symm h)

theorem diagonal_tail (v : IsNormal F) (u : IsNormal G) (e : EpsilonRange F) (h : Tail F G x) :
    veblenWith G x 0=diagonalStep F x := by
  have t := h.level v u e x
  have w := (t _).mp ⟨0,rfl⟩
  have l := diagonal_lt v e x
  have inc := (isNormal_veblenWith v x).strictMono
  apply le_antisymm
  · have d : diagonalStep F x ∈ Set.range (veblenWith F x) := by
      rw [diagonalStep]
      split <;>exact ⟨_,rfl⟩
    obtain ⟨i,b⟩ := (t _).mpr ⟨l,d⟩
    exact ((isNormal_veblenWith u x).monotone zero_le).trans_eq b
  obtain ⟨j,b⟩ := w.2
  rw [diagonalStep,←b]
  split
  next a =>
    have k := inc.lt_iff_lt.mp (a.trans_lt (w.1.trans_eq b.symm))
    have p : 1 ≤ j := by simpa [Order.succ_eq_add_one] using Order.succ_le_iff.mpr k
    exact inc.monotone p
  next => exact inc.monotone zero_le

theorem Advances.self_level (s : Advances T F) (e : EpsilonRange F)
    (h : Block U (F a)) (l : 0<U.length) :
    Block (U++higher U T (slot U)) (diagonalStep F (F a)) := by
  have v := s.after a
  rw [←diagonal_tail s.normal v.normal e (after_tail s.normal a)]
  exact (h.enters v (fun _=>e _) (e _)).enter h l


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.after
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.after_tail
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.diagonal_lt
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.diagonal_tail
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Advances.self_level
