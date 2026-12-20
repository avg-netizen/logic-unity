import LogicUnity.CrossRepo.BOPathPositionRebase

/-!
# Strictly higher sections and the continuity of the next value

The argument applies independently to the coefficient and the position.
A sequence need not be increasing as long as every term lies strictly
below the supremum.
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

open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef diag_normal mem_range_sec sec_fix
  base_fix_of_sec range_sec_mono range_sec_base diag_eq_self_iff)
open TransfiniteVeblenCodeFinite (fin_sec_eq fixAll_succ_iff)
variable {π ρ σ : O} {A B : ℕ → ℕ → Pat}

structure Decreasing (L : O → O → O) : Prop where
  normal : ∀ a, IsNormal (L a)
  lower : ∀ ⦃a b⦄, a<b → ∀ x, L a (L b x)=L b x
  closed : ∀ ⦃b x⦄, Order.IsSuccLimit b → (∀ a<b, L a x=x) → x ∈ Set.range (L b)

variable {L : O → O → O}
noncomputable def afterAt (L : O → O → O) (z a : O) := nextOf (L a) z

theorem Decreasing.mono (h : Decreasing L) (z : O) : Monotone (afterAt L z) := by
  intro a b p
  rcases p.eq_or_lt with rfl|l
  · exact le_rfl
  have k := next_spec (h.normal b) z
  refine (next_spec (h.normal a) z).2 ⟨k.1.1,?_⟩
  obtain ⟨i,w⟩ := k.1.2
  rw [afterAt,←w]
  exact ⟨_,h.lower l _⟩

theorem Decreasing.sup (s : Decreasing L) {f : ℕ → O}
    (l : ∀ i, f i<b) (w : b=⨆ i,f i) (z : O) :
    afterAt L z b=⨆ i,afterAt L z (f i) := by
  have m := s.mono z
  have h (n : ℕ) := (next_spec (s.normal (f n)) z).1
  let g (n : ℕ) := afterAt L z (f n)
  refine le_antisymm ((next_spec (s.normal b) z).2
    ⟨(h 0).1.trans_le (Ordinal.le_iSup g 0),s.closed (strict_limit l w) ?_⟩)
    (Ordinal.iSup_le fun i=>m (l i).le)
  intro a u
  have j := s.normal a
  refine le_antisymm ?_ j.strictMono.le_apply
  rw [j.map_iSup bddAbove_of_small]
  refine Ordinal.iSup_le fun n=>?_
  have y := max_lt u (l n)
  rw [w] at y
  obtain ⟨k,p⟩ := Ordinal.lt_iSup_iff.mp y
  obtain ⟨c,d⟩ := max_lt_iff.mp p
  obtain ⟨i,q⟩ := (h k).2
  have fix : L a (g k)=g k := by
    change L (f k) i=g k at q
    rw [←q,s.lower c]
  exact ((j.monotone (m d.le)).trans_eq fix).trans (Ordinal.le_iSup g k)

theorem by_coefficient (v : IsNormal F) (e : EpsilonRange F) (π : O) :
    Decreasing (level π F) := by
  refine ⟨level_normal v e π,fun _ _ p=>level_smaller v e π p,?_⟩
  intro b x l h
  refine (mem_range_sec π v (e.pos 0) l.ne_bot).mpr ?_
  intro a p
  exact sec_fix π v (e.pos 0) (lt_add_one a) ⟨x,h _ (l.add_one_lt p)⟩

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Decreasing.mono
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Decreasing.sup
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.by_coefficient
