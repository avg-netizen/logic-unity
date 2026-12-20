import LogicUnity.CrossRepo.BOPathArityDerivative

/-!
# Reindexing the leading coordinate at every finite arity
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


theorem sec_hier (v : IsNormal F) (e : EpsilonRange F) (r : ℕ) :
    Sec (r+1) F=rangeHierarchy (higherDerivative r) F :=
  funext (finiteVeblen_eq_rangeHierarchy r v (e.pos 0))

theorem sec_normal (v : IsNormal F) (e : EpsilonRange F) (r : ℕ) (b : O) :
    IsNormal (Sec r F b) := (sec_props _ v (e.pos _) b).1

theorem EpsilonRange.sec (e : EpsilonRange F) (v : IsNormal F) (r : ℕ) (b : O) :
    EpsilonRange (Sec r F b) := by
  intro x
  obtain ⟨i,w⟩ := range_sec r v (e.pos 0) b (z:=Sec r F b x) ⟨_,rfl⟩
  rw [←w]
  exact e _

theorem sec_lower (v : IsNormal F) (e : EpsilonRange F) (r : ℕ) (p : a<b) (x : O) :
    Sec r F a (Sec r F b x)=Sec r F b x := by
  cases r with
  | zero => exact veblenWith_veblenWith_of_lt v p x
  | succ r =>
    rw [sec_hier v e]
    exact (rangeHierarchy_stages (higherDerivative_step r) v (e.pos 0) b).2.2 a p x

theorem sec_rebase (v : IsNormal F) (e : EpsilonRange F) (r : ℕ) (a b : O) :
    Sec r (Sec r F a) b=Sec r F (a+b) := by
  cases r with
  | zero => exact LogicUnity.Lanes.AstraA6.veblenWith_rebase v a b
  | succ r =>
    rw [sec_hier (sec_normal v e _ _) (e.sec v _ _),sec_hier v e]
    let S := higherDerivative r
    induction b using Ordinal.limitRecOn with
    | zero => rw [rangeHierarchy_zero,add_zero]
    | add_one b ih => rw [←add_assoc,rangeHierarchy_succ,rangeHierarchy_succ,ih]
    | limit b l ih =>
      rw [rangeHierarchy_limit _ _ l,rangeHierarchy_limit _ _ (isSuccLimit_add a l)]
      congr 1
      ext x
      change (∀ j<b,x ∈ Set.range (rangeHierarchy S (rangeHierarchy S F a) j)) ↔
        ∀ i<a+b,x ∈ Set.range (rangeHierarchy S F i)
      constructor
      · intro h i p
        rcases lt_or_ge i a with u|u
        · have w := h 0 l.bot_lt
          rw [rangeHierarchy_zero] at w
          obtain ⟨y,rfl⟩ := w
          exact ⟨_,(rangeHierarchy_stages (higherDerivative_step r) v (e.pos 0) a).2.2 i u y⟩
        have g := Ordinal.add_sub_cancel_of_le u
        have d := (isNormal_add_right a).strictMono.lt_iff_lt.mp (g.trans_lt p)
        have w := h _ d
        rw [ih _ d,g] at w
        exact w
      intro h j p
      rw [ih j p]
      exact h _ ((isNormal_add_right _).strictMono p)

noncomputable def secLine (r : ℕ) (F : O → O) (x : O) := Sec r F x 0

theorem secLine_normal (v : IsNormal F) (e : EpsilonRange F) (r : ℕ) :
    IsNormal (secLine r F) := by
  cases r with
  | zero => exact line_normal v e
  | succ r =>
    unfold secLine
    rw [sec_hier v e]
    exact rangeHierarchy_diag_normal (higherDerivative_step r) v (e.pos 0)

theorem sec_successor (v : IsNormal F) (e : EpsilonRange F) (r : ℕ) :
    Sec (r+1) F 1=deriv (secLine r F) := by
  rw [sec_hier v e,show (1:O)=0+1 by simp,rangeHierarchy_succ,rangeHierarchy_zero]
  cases r with
  | zero => rfl
  | succ r => unfold secLine;rw [sec_hier v e];rfl


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.sec_hier
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.sec_normal
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.EpsilonRange.sec
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.sec_lower
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.sec_rebase
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.secLine_normal
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.sec_successor
