import LogicUnity.CrossRepo.BOPathIndexDerivative
import LogicUnity.Lanes.AstraA6.FiniteArityCalibration

/-!
# A limit of indices evaluated from one common fixed point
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


theorem EpsilonRange.level (e : EpsilonRange F) (v : IsNormal F) (a : O) :
    EpsilonRange (veblenWith F a) := by
  intro x
  obtain ⟨y,k⟩ := veblenWith_mem_range v (o:=a) (a:=x)
  rw [←k]
  exact e _

theorem index_sup (v : IsNormal F) {f : ℕ → O} (l : ∀ i, f i < b)
    (cof : b=⨆ i,f i) (x : O) :
    (⨆ i, veblenWith F (f i) (veblenWith F b x+1))=veblenWith F b (x+1) := by
  let p := veblenWith F b x+1
  let q := veblenWith F b (x+1)
  let g (i : ℕ) := veblenWith F (f i) p
  have inc := veblenWith_right_strictMono v b
  have t : p ≤ q := by
    rw [show p=Order.succ (veblenWith F b x) from rfl]
    exact Order.succ_le_iff.mpr (inc (lt_add_one x))
  refine le_antisymm (Ordinal.iSup_le fun i=>?_) ?_
  · exact ((isNormal_veblenWith v (f i)).monotone t).trans_eq
      (veblenWith_veblenWith_of_lt v (l i) _)
  have z : (⨆ i,g i) ∈ Set.range (veblenWith F b) := by
    rw [mem_range_veblenWith v (l 0).ne_bot]
    intro a h
    refine le_antisymm ?_ (right_le_veblenWith v _ _)
    rw [(isNormal_veblenWith v _).map_iSup bddAbove_of_small]
    refine Ordinal.iSup_le fun n=>?_
    have y : max a (f n) < b := max_lt h (l n)
    rw [cof] at y
    obtain ⟨m,mx⟩ := Ordinal.lt_iSup_iff.mp y
    obtain ⟨u,w⟩ := max_lt_iff.mp mx
    have d : g n ≤ g m := veblenWith_left_monotone v p w.le
    exact (((isNormal_veblenWith v a).monotone d).trans_eq
      (veblenWith_veblenWith_of_lt v u _)).trans (Ordinal.le_iSup g m)
  obtain ⟨y,r⟩ := z
  have low : p ≤ veblenWith F b y := (right_le_veblenWith v (f 0) p).trans
    ((Ordinal.le_iSup g 0).trans_eq r.symm)
  have h : x < y := inc.lt_iff_lt.mp (Order.succ_le_iff.mp low)
  exact (inc.monotone (Order.succ_le_iff.mpr h)).trans_eq r

theorem level_above (v : IsNormal F) (l : a < b) :
    veblenWith F a (veblenWith F b x)=veblenWith F b x :=
  veblenWith_veblenWith_of_lt v l _


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.EpsilonRange.level
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.index_sup
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.level_above
