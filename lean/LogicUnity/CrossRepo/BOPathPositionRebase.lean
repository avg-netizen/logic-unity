import LogicUnity.CrossRepo.BOPathPositionLimit

/-!
# Changing the base at a fixed ordinal position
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

theorem level_normal (v : IsNormal F) (e : EpsilonRange F) (π b : O) :
    IsNormal (level π F b) := TransfiniteVeblenCodeSem.sec_normal π v (e.pos 0) _

theorem EpsilonRange.atLevel (e : EpsilonRange F) (v : IsNormal F) (π b : O) :
    EpsilonRange (Product.level π F b) := by
  intro x
  obtain ⟨y,w⟩ := range_sec_base π v (e.pos 0) (a:=b) (z:=Product.level π F b x) ⟨_,rfl⟩
  rw [←w]
  exact e _

theorem level_smaller (v : IsNormal F) (e : EpsilonRange F) (π : O) (p : a<b) (x : O) :
    level π F a (level π F b x)=level π F b x :=
  (sec_fix π v (e.pos 0) p ⟨_,rfl⟩).1

theorem level_rebase (v : IsNormal F) (e : EpsilonRange F) (π a b : O) :
    level π (level π F a) b=level π F (a+b) := by
  have j := level_normal v e π a
  have t := e.atLevel v π a
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    rcases eq_or_ne b 0 with rfl|p
    · rw [level,sec_zero_coef,add_zero]
    refine by_range (level_normal j t _ _) (level_normal v e _ _) ?_
    ext x
    rw [level,mem_range_sec π j (t.pos 0) p,level,mem_range_sec π v (e.pos 0)
      (ne_of_gt ((zero_le (a:=a)).trans_lt (lt_add_of_pos_right _ (bot_lt_iff_ne_bot.mpr p))))]
    constructor
    · intro w i l
      rcases lt_or_ge i a with q|q
      · have s := (w 0 (bot_lt_iff_ne_bot.mpr p)).1
        rw [sec_zero_coef] at s
        exact sec_fix π v (e.pos 0) q ⟨x,s⟩
      have g := Ordinal.add_sub_cancel_of_le q
      have d := (isNormal_add_right a).strictMono.lt_iff_lt.mp (g.trans_lt l)
      have u := w _ d
      change FixAll π (level π (level π F a) _) x at u
      rw [ih _ d,g] at u
      exact u
    intro w i l
    change FixAll π (level π (level π F a) i) x
    rw [ih i l]
    exact w _ ((isNormal_add_right _).strictMono l)

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.level_normal
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.EpsilonRange.atLevel
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.level_smaller
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.level_rebase
