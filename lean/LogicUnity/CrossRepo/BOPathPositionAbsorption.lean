import LogicUnity.CrossRepo.BOPathPositionLinked

/-!
# Agreement at position one propagates to every positive position

The first section at position one records the base and the diagonal
at position zero. This lets us change the base even beyond ω.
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

theorem fixed_split (u : 0<π) :
    FixAll π F x ↔ FixAll 1 F x ∧ ∀ q<π, 0<q → Diag q F x=x := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun q p=>h.2 q (p.trans_le (Order.one_le_iff_pos.mpr u))⟩,
      fun q p _=>h.2 q p⟩
  rintro ⟨h,j⟩
  refine ⟨h.1,fun q p=>?_⟩
  rcases eq_or_lt_of_le (zero_le (a:=q)) with rfl|l
  · exact h.2 _ zero_lt_one
  exact j _ p l

theorem change_base (v : IsNormal F) (f : 0<F 0) (w : IsNormal G) (g : 0<G 0)
    (a : level 1 F 1=level 1 G 1) (p : 0<π) (l : 0<b) :
    level π F b=level π G b := by
  induction π using Ordinal.lt_wf.induction generalizing b with
  | h π ih =>
    have eq (x : O) : FixAll π F x ↔ FixAll π G x := by
      rcases eq_or_lt_of_le (zero_le (a:=x)) with rfl|u
      · exact iff_of_false (fun h=>f.ne' h.1) (fun h=>g.ne' h.1)
      rw [fixed_split p,fixed_split p,←first_mem v f,←first_mem w g,a]
      have d (q : O) (j : q<π) (m : 0<q) : Diag q F x=Diag q G x :=
        congrFun (ih q j m u) 0
      exact and_congr Iff.rfl ⟨fun h q j m=>(d q j m).symm.trans (h q j m),
        fun h q j m=>(d q j m).trans (h q j m)⟩
    induction b using Ordinal.lt_wf.induction with
    | h b ib =>
      refine by_range (TransfiniteVeblenCodeSem.sec_normal _ v f _)
        (TransfiniteVeblenCodeSem.sec_normal _ w g _) ?_
      ext x
      rw [level,mem_range_sec π v f l.ne',mem_range_sec π w g l.ne']
      refine forall_congr' fun i=>forall_congr' fun h=>?_
      rcases eq_or_lt_of_le (zero_le (a:=i)) with rfl|r
      · rw [sec_zero_coef,sec_zero_coef]
        exact eq x
      exact iff_of_eq (congrArg (fun t=>FixAll π t x) (ib i h r))

theorem standard_level (p : 0<π) (l : 0<b) :
    level π (fun x=>ε_ x) b=level π omegaPower b := by
  refine change_base base_step.normal (eps_range.pos 0) power_normal power_positive ?_ p l
  have e := eps_section 0 zero_lt_one
  rw [fin_sec_eq _ base_step.normal (eps_range.pos 0),
    fin_sec_eq _ power_normal power_positive] at e
  simpa only [Nat.cast_zero,Nat.cast_succ,zero_add] using e

theorem linked_standard (k : Block V a) (w : Block W b) :
    Jumps (inscribe (atBlock V) W epsStep) (level a omegaPower b) := by
  rw [←standard_level k.positive w.positive]
  exact linked_level k w epsilon_jump

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.fixed_split
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.change_base
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.standard_level
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.linked_standard
