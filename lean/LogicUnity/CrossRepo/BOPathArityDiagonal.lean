import LogicUnity.CrossRepo.BOPathArityCalls

/-!
# A moving coordinate tends to the first higher fixed point above its start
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


theorem next_orbit (v : IsNormal F) (a : ∀ x,x<G x) (b : ∀ x,F x≤G x)
    (c : ∀ ⦃x y⦄, x<y → F y=y → G x<y) (z : O) :
    (⨆ n : ℕ,G^[2^(n+1)] z)=nextOf (deriv F) z := by
  let g (n : ℕ) := G^[n] z
  have s (n : ℕ) : g (n+1)=G (g n) := Function.iterate_succ_apply' ..
  have m : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [s]
    exact a _
  rw [dyadic_subseq m.monotone]
  have t := next_spec (isNormal_deriv F) z
  have u := (mem_range_deriv v).mp t.1.2
  have l (n : ℕ) : g n<nextOf (deriv F) z := by
    induction n with
    | zero => exact t.1.1
    | succ n ih => rw [s];exact c ih u
  refine le_antisymm (Ordinal.iSup_le fun i=>(l i).le) (t.2
    ⟨(m (by decide : 0<1)).trans_le (Ordinal.le_iSup g 1),(mem_range_deriv v).mpr ?_⟩)
  refine le_antisymm ?_ v.strictMono.le_apply
  rw [v.map_iSup bddAbove_of_small]
  refine Ordinal.iSup_le fun i=>le_trans ?_ (Ordinal.le_iSup g (i+1))
  rw [s]
  exact b _

noncomputable def climbSec (r : ℕ) (F : O → O) (x : O) := past r F x x

theorem climb_high (v : IsNormal F) (e : EpsilonRange F) (r : ℕ) (x : O) :
    x < climbSec r F x := (next_spec (sec_normal v e r x) x).1.1

theorem climb_eps (v : IsNormal F) (e : EpsilonRange F) (r : ℕ) : EpsilonRange (climbSec r F) := by
  intro x
  obtain ⟨y,p⟩ := (next_spec (sec_normal v e r x) x).1.2
  change Sec r F x y=climbSec r F x at p
  rw [←p]
  exact e.sec v r _ _

theorem climb_diag (v : IsNormal F) (e : EpsilonRange F) (r : ℕ) (x : O) :
    secLine r F x ≤ climbSec r F x := by
  have j := sec_normal v e r x
  obtain ⟨y,p⟩ := (next_spec j x).1.2
  exact (j.monotone zero_le).trans_eq p

theorem climb_small (v : IsNormal F) (e : EpsilonRange F) (r : ℕ)
    (l : x<y) (w : secLine r F y=y) : climbSec r F x<y := by
  have u : (ω:O)^y=y := by
    have t : (ω:O)^secLine r F y=secLine r F y := e.sec v r _ _
    rwa [w] at t
  have p : x+1<y := (eps_limit u).add_one_lt l
  have j := sec_normal v e r x
  have a := sec_lower v e r l 0
  unfold secLine at w
  rw [w] at a
  exact ((next_spec j x).2 ⟨(lt_add_one x).trans_le j.strictMono.le_apply,_,rfl⟩).trans_lt
    ((j.strictMono p).trans_eq a)

theorem climb_sup (v : IsNormal F) (e : EpsilonRange F) (r : ℕ) (z : O) :
    (⨆ n : ℕ, (climbSec r F)^[2^(n+1)] z)=past (r+1) F z 1 := by
  rw [past,sec_successor v e]
  exact next_orbit (secLine_normal v e r) (climb_high v e r) (climb_diag v e r)
    (fun _ _ l w=>climb_small v e r l w) _


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.next_orbit
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.climb_high
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.climb_eps
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.climb_diag
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.climb_small
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.climb_sup
