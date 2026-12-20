import LogicUnity.CrossRepo.BOPathAritySections

/-!
# Limits of first points above a fixed cut, at any finite arity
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

open FiniteArityVeblen (Sec sec_zero sec_props range_sec)
open LogicUnity.Lanes.AstraA6 (higherDerivative higherDerivative_step rangeHierarchy
  rangeHierarchy_zero rangeHierarchy_succ rangeHierarchy_limit rangeHierarchy_stages
  rangeHierarchy_diag_normal finiteVeblen_eq_rangeHierarchy)
variable {z : O} {rnk : ℕ}


theorem sec_down (v : IsNormal F) (e : EpsilonRange F) (r : ℕ) (l : a<b) :
    Set.range (Sec r F b) ⊆ Set.range (Sec r F a) := by
  rintro _ ⟨i,rfl⟩
  exact ⟨_,sec_lower v e r l i⟩

theorem sec_limit (v : IsNormal F) (e : EpsilonRange F) (r : ℕ)
    (p : Order.IsSuccLimit b) (h : ∀ a<b, Sec r F a x=x) : x ∈ Set.range (Sec r F b) := by
  cases r with
  | zero => exact (mem_range_veblenWith v p.ne_bot).mpr h
  | succ r =>
    have u : ¬ BddAbove {z | ∀ a<b, z ∈ Set.range (Sec (r+1) F a)} := by
      intro m
      apply (sec_normal v e (r+1) b).strictMono.not_bddAbove_range_of_wellFoundedLT
      apply m.mono
      intro z y i l
      exact sec_down v e _ l y
    rw [sec_hier v e r] at u h ⊢
    rw [rangeHierarchy_limit _ _ p,range_enumOrd u]
    exact fun a l=>⟨_,h a l⟩

theorem strict_limit {f : ℕ → O} (l : ∀ i,f i<b) (w : b=⨆ i,f i) : Order.IsSuccLimit b := by
  rw [isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
  refine ⟨(l 0).ne_bot,?_⟩
  intro i p
  rw [w] at p
  obtain ⟨m,h⟩ := Ordinal.lt_iSup_iff.mp p
  exact (Order.succ_le_iff.mpr h).trans_lt (l m)

noncomputable def past (r : ℕ) (F : O → O) (z b : O) := nextOf (Sec r F b) z

theorem past_mono (v : IsNormal F) (e : EpsilonRange F) (r : ℕ) (z : O) : Monotone (past r F z) := by
  intro a b p
  rcases p.eq_or_lt with rfl|l
  · exact le_rfl
  have h := next_spec (sec_normal v e r b) z
  exact (next_spec (sec_normal v e r a) z).2 ⟨h.1.1,sec_down v e r l h.1.2⟩

theorem past_limit (v : IsNormal F) (e : EpsilonRange F) (r : ℕ)
    {f : ℕ → O} (l : ∀ i,f i<b) (w : b=⨆ i,f i) (z : O) :
    past r F z b=⨆ i,past r F z (f i) := by
  have m := past_mono v e r z
  have h (n : ℕ) := (next_spec (sec_normal v e r (f n)) z).1
  let g (n : ℕ) := past r F z (f n)
  refine le_antisymm ((next_spec (sec_normal v e r b) z).2
    ⟨(h 0).1.trans_le (Ordinal.le_iSup g 0),sec_limit v e r (strict_limit l w) ?_⟩)
    (Ordinal.iSup_le fun i=>m (l i).le)
  intro a u
  have j := sec_normal v e r a
  refine le_antisymm ?_ j.strictMono.le_apply
  rw [j.map_iSup bddAbove_of_small]
  refine Ordinal.iSup_le fun n=>?_
  have y := max_lt u (l n)
  rw [w] at y
  obtain ⟨k,p⟩ := Ordinal.lt_iSup_iff.mp y
  obtain ⟨c,d⟩ := max_lt_iff.mp p
  obtain ⟨i,q⟩ := (h k).2
  have fix : Sec r F a (g k)=g k := by
    change Sec r F (f k) i=g k at q
    rw [←q,sec_lower v e r c]
  exact ((j.monotone (m d.le)).trans_eq fix).trans (Ordinal.le_iSup g k)


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.sec_down
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.sec_limit
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.strict_limit
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.past_mono
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.past_limit
