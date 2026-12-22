import LogicUnity.CrossRepo.RankLinkedDerivative

/-!
# A two-row tail change and its initial position

The first frame is the derivative. Its two rows have width at most six.
Subsequent frames may be used with any ranked linked base.
-/

namespace LogicUnity.CrossRepo.RankLinked
open BOPath BOPath.Above BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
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


variable {pivot : ℕ} {z e : O} {φ F G : O → O} {T : ℕ → Pat}

variable {α β : O}

open Order (IsNormal)

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RoadRankA TailOp
open OpusRankWidthMove (itr itr_zero itr_pos itr_large mvRows mvOp mvRows_len mv_lift op_eq mv_node)
variable {Φ : TailOp} {γ : O}
open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef)
open TransfiniteVeblenCodeFinite (fin_sec_eq)
open FiniteArityVeblen (Sec)
variable {π ρ σ : O} {A B : ℕ → ℕ → Pat}

noncomputable def pairOp : TailOp := ⟨pairAt,2,deriv⟩

theorem pair_works : Works pairOp where
  pos := by decide
  size _ _ := rfl
  again j q d g l := by
    change liftAt q d (pairAt j q) = pairAt j (q+d)
    rw [pair_shift g l (by omega) le_rfl,sh,if_pos l]
  jumps {T F} s := by
    have eq : pairOp.op T = Product.upgrade T := by
      funext j
      rw [upgrade_eq]
      rfl
    rw [eq]
    exact s.derivative
  fixes s x := deriv_fp s.normal x

theorem wide_pair (h : 6 ≤ n) : WideOp n pairOp := by
  intro j q r m
  change r ∈ pairAt j q at m
  simp only [pairAt,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl|rfl
  · exact (show (back j q).1.length≤6 by simp [back]).trans h
  · exact (RoadRankB.node_len _ _).trans h

structure LevelFrame (A : ℕ → ℕ → Pat) (π : O) : Prop extends Frames A where
  atOne : ∀ ⦃T F⦄, Kernel T F → Kernel (Product.attach A T) (firstLevel F π)

theorem pair_zero : LevelFrame pairAt 0 := by
  refine ⟨pair_frame,?_⟩
  intro T F s
  have h : Kernel (grow 0 T) (Sec 0 F 1) := by
    rw [grow_zero,FiniteArityVeblen.sec_zero_len,veblenWith_one s.normal]
    exact s.derivative
  rw [fin_sec_eq _ s.normal (s.eps.pos 0),Nat.cast_zero] at h
  exact h

theorem after_sup {L : O → O → O} (s : Decreasing L) (f : ℕ → O) (z : O) :
    afterAt L z (⨆ i,f i) = ⨆ i,afterAt L z (f i) := by
  by_cases q : ∃ i,f i = ⨆ i,f i
  · obtain ⟨i,p⟩ := q
    refine le_antisymm ((congrArg (afterAt L z) p.symm).trans_le
      (Ordinal.le_iSup (fun i=>afterAt L z (f i)) i)) ?_
    exact Ordinal.iSup_le fun j=>(s.mono z) (Ordinal.le_iSup f j)
  exact s.sup (fun i=>lt_of_le_of_ne (Ordinal.le_iSup f i) (fun e=>q ⟨i,e⟩)) rfl z

end LogicUnity.CrossRepo.RankLinked

#print axioms LogicUnity.CrossRepo.RankLinked.pair_works
#print axioms LogicUnity.CrossRepo.RankLinked.wide_pair
#print axioms LogicUnity.CrossRepo.RankLinked.pair_zero
#print axioms LogicUnity.CrossRepo.RankLinked.after_sup
