import LogicUnity.CrossRepo.BOPathIndexInitial

/-!
# Restricting an enumerator to values above a cut commutes with the Veblen hierarchy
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


variable {z : O}

def Tail (F G : O → O) (z : O) := ∀ y, y ∈ Set.range G ↔ z < y ∧ y ∈ Set.range F

theorem compare_ranges (u : IsNormal F) (v : IsNormal G) (p : Set.range G ⊆ Set.range F) :
    F ≤ G := by
  have h := enumOrd_le_of_subset v.strictMono.not_bddAbove_range_of_wellFoundedLT p
  rwa [enumOrd_range u.strictMono,enumOrd_range v.strictMono] at h

theorem eps_limit (e : (ω:O)^x=x) : Order.IsSuccLimit x := by
  have p : 0<x := omega0_pos.trans_le (epsilon_ge e)
  exact e ▸ isSuccLimit_opow_left isSuccLimit_omega0 p.ne'

theorem Tail.fixed (h : Tail F G z) (u : IsNormal F) (v : IsNormal G) (e : EpsilonRange F) :
    G x=x ↔ z<x ∧ F x=x := by
  constructor
  · intro w
    have t := compare_ranges u v fun _ m=>((h _).mp m).2
    exact ⟨((h _).mp ⟨x,w⟩).1,le_antisymm ((t x).trans_eq w) u.strictMono.le_apply⟩
  rintro ⟨p,w⟩
  have r : (ω:O)^x=x := by simpa only [w] using e x
  have q : z+1<x := (eps_limit r).succ_lt p
  have a := add_omega0_opow (q.trans_eq r.symm)
  rw [r] at a
  have t := compare_ranges v (u.comp (isNormal_add_right (z+1))) (by
    rintro _ ⟨i,rfl⟩
    exact (h _).mpr ⟨((lt_add_one z).trans_le le_self_add).trans_le u.strictMono.le_apply,_,rfl⟩)
  refine le_antisymm ((t x).trans_eq ?_) v.strictMono.le_apply
  change F (z+1+x)=x
  rwa [a]

theorem Tail.level (h : Tail F G z) (u : IsNormal F) (v : IsNormal G) (e : EpsilonRange F)
    (b : O) : Tail (veblenWith F b) (veblenWith G b) z := by
  induction b using Ordinal.lt_wf.induction with
  | h b ih =>
    by_cases k : b=0
    · simpa only [k,veblenWith_zero] using h
    intro y
    rw [mem_range_veblenWith u k,mem_range_veblenWith v k]
    have m (i : O) (p : i<b) :=
      (ih i p).fixed (x:=y) (isNormal_veblenWith u _) (isNormal_veblenWith v _) (e.level u i)
    constructor
    · intro t
      have l := (show 0≤b from zero_le).lt_of_ne (Ne.symm k)
      exact ⟨((m 0 l).mp (t 0 l)).1,fun i p=>((m i p).mp (t i p)).2⟩
    exact fun t i p=>(m i p).mpr ⟨t.1,t.2 i p⟩


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.compare_ranges
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.eps_limit
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Tail.fixed
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Tail.level
