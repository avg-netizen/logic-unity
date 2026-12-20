import LogicUnity.CrossRepo.BOPathArityThread

/-!
# A single tape selecting the first simultaneous fixed point

Five rows after the starting jump suffice. Two of those rows are
repeated to produce every finite section.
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

def omegaRows (T : ℕ → Pat) (j : ℕ) := grow 1 T j ++
  [nodeRow (j+(T j).length+2) (j+(T j).length+4)]

theorem omegaRows_len (T : ℕ → Pat) (j : ℕ) :
    (omegaRows T j).length=(T j).length+5 := by
  rw [omegaRows,List.length_append,grow_len]
  rfl

theorem Segment.omegaRows (s : Segment T) : Segment (Product.omegaRows T) := by
  have p := s.grow 1
  constructor
  · intro j g
    obtain ⟨R,e⟩ := p.head _ g
    unfold Product.omegaRows
    rw [e]
    exact ⟨_,rfl⟩
  intro j g c e l d
  have len : (T (j+d)).length=(T j).length := by rw [←s.shift _ g _ e l,lift_len]
  rw [Product.omegaRows,Product.omegaRows,lift_append,p.shift _ g _ e l,len,
    lift_row (by omega) (by omega) (by omega),sh,
    if_neg (show ¬j+(T j).length+2<c by omega)]
  congr 3 <;> omega

theorem omegaRows_eq (U : Pat) (T : ℕ → Pat) :
    U++omegaRows T (slot U) = closeAt (U++grow 0 T (slot U)) (arityRows T (slot U)) := by
  rw [omegaRows,←List.append_assoc,closeAt,List.append_assoc U (grow 0 _ _) (arityRows _ _),
    ←grow_one,slot_add,slot_add,grow_len,grow_len,←Nat.add_assoc,←Nat.add_assoc]
  rfl

theorem Jumps.tier (s : Jumps T F) (h : Block U z) (e : (ω:O)^z=z) (l : 0<U.length)
    (n : ℕ) : Block (sequence (U++grow 0 T (slot U)) (arityRows T (slot U)) n)
      (tierRanks F z n) := by
  rw [arity_copies s.toSegment l]
  exact (all_rungs n s).step h e l

theorem Jumps.omega (s : Jumps T F) : Jumps (omegaRows T) (atOmega F) := by
  refine ⟨s.toSegment.omegaRows,omega_normal _,omega_eps s.normal s.eps,?_⟩
  intro U z h e l
  rw [omegaRows_eq,←omega_dyadic s.normal s.eps]
  have t := (all_rungs 1 s).step h e l
  rw [grow_one,←List.append_assoc] at t
  exact Block.close t (show 0<2 by decide) (fun m=>s.tier h e l _)

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omegaRows_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Segment.omegaRows
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.omegaRows_eq
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Jumps.tier
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Jumps.omega
