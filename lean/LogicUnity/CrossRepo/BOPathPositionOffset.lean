import LogicUnity.CrossRepo.BOPathPositionWords

/-!
# Reading the epsilon seed over the ordinary power base

A positive leading position absorbs the seed. A leading position
zero adds one on the left of the first coefficient.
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

namespace Words
open TransfiniteVeblenCodeSem (Entry V_cons)
open TransfiniteVeblenCodeSem renaming V → value
variable {ps : List Mark} {w : List Entry}

noncomputable def seeded : List Entry → List Entry
  | [] => [(0,1)]
  | (π,b)::w => if π=0 then (0,1+b)::w else (π,b)::w

theorem at_zero (b : O) : level 0 (fun x=>ε_ x) b=level 0 omegaPower (1+b) := by
  rw [level,TransfiniteVeblenCodeFinite.sec_zero_eq base_step.normal (eps_range.pos 0),
    TransfiniteVeblenCodeFinite.sec_zero_eq power_normal power_positive]
  exact LogicUnity.Lanes.AstraA6.veblenWith_rebase power_normal 1 b

theorem Encodes.read (k : Encodes ps w) :
    value (fun x=>ε_ x) w=value omegaPower (seeded w) := by
  cases k with
  | nil =>
    change _=level 0 omegaPower 1
    rw [level,TransfiniteVeblenCodeFinite.sec_zero_eq power_normal power_positive]
    rfl
  | zero h t =>
    rw [seeded,if_pos rfl,V_cons,V_cons]
    exact congrArg (fun f=>value f _) (at_zero _)
  | entry u v t =>
    rw [seeded,if_neg u.positive.ne',V_cons,V_cons]
    exact congrArg (fun f=>value f _) (standard_level u.positive v.positive)

theorem Encodes.power (k : Encodes ps w) :
    Jumps (emit ps epsStep) (value omegaPower (seeded w)) := by
  rw [←k.read]
  exact k.jumps epsilon_jump

theorem seeded_infinite (b : O) (h : ω≤b) (w : List Entry) :
    seeded ((0,b)::w)=(0,b)::w := by
  rw [seeded,if_pos rfl,one_add_of_omega0_le h]

end Words

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Words.at_zero
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Words.Encodes.read
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Words.Encodes.power
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Words.seeded_infinite
