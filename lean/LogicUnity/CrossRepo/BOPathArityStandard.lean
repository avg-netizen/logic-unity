import LogicUnity.CrossRepo.BOPathArityList

/-!
# Identifying the compiled action with the usual finite-arity functions over ω-exponentiation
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


open FiniteArityVeblen (V_cons V_single)

noncomputable def omegaPower (x : O) := (ω:O)^x

theorem power_normal : IsNormal omegaPower := isNormal_opow one_lt_omega0

theorem power_positive : 0<omegaPower 0 := by simp [omegaPower]

theorem eps_section (r : ℕ) (p : 0<b) :
    Sec (r+1) (fun x=>ε_ x) b=Sec (r+1) omegaPower b := by
  rw [sec_hier base_step.normal eps_range]
  change _=LogicUnity.Lanes.AstraA6.finiteVeblen (r+1) omegaPower
    (LogicUnity.Lanes.AstraA6.leadingCoordinates (r+1) b)
  rw [finiteVeblen_eq_rangeHierarchy _ power_normal power_positive,
    show (fun x : O=>ε_ x)=deriv omegaPower from funext epsilon_eq_deriv]
  exact LogicUnity.Lanes.AstraA6.higherDerivative_stages_absorption r power_normal power_positive
    (fun _ h=>h) b p

variable {ps : List (Option Pat)} {bs : List O}

theorem Vector.standard (k : Vector ps bs) (q : Block W b) (p : bs≠[]) :
    Jumps (compile (some W::ps) epsStep) (FiniteArityVeblen.V omegaPower (b::bs)) := by
  have t := (Vector.entry q k).jumps epsilon_jump
  rw [V_cons] at t ⊢
  have u : ∃ r, bs.length=r+1 :=
    ⟨bs.length-1,by have := List.length_pos_of_ne_nil p;omega⟩
  obtain ⟨r,j⟩ := u
  rw [j,eps_section r q.positive] at t
  rw [j]
  exact t

theorem standard_binary (k : Block W b) :
    Jumps (compile [some W] epsStep) (veblen (1+b)) := by
  have s := linked_coordinate 0 k
  change Jumps _ (veblenWith (veblenWith omegaPower 1) b) at s
  rw [LogicUnity.Lanes.AstraA6.veblenWith_rebase power_normal] at s
  exact s

theorem Vector.standard_rank (k : Vector ps bs) (q : Block W b) (p : bs≠[])
    (h : Block U z) (e : (ω:O)^z=z) (l : 0<U.length) :
    Block (U++compile (some W::ps) epsStep (slot U))
      (nextOf (FiniteArityVeblen.V omegaPower (b::bs)) z) :=
  (k.standard q p).step h e l


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.power_normal
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.power_positive
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.eps_section
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Vector.standard
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.standard_binary
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Vector.standard_rank
