import LogicUnity.CrossRepo.BOPathProductExponential

/-!
# Iterating the power operation on literal linked blocks

Every new copy of U is inserted at the same pivot. The preceding
tape remains a literal prefix because the later suffix is extended
by the same relabeling at every stage.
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
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction

def pile (U : Pat) (n : ℕ) : Pat := (layer 1 U)^[n] []

noncomputable def iter (a : O) (n : ℕ) := (fun x : O=>a^x)^[n] 1

def piled (U : Pat) (n : ℕ) := stem ++ pile U n

theorem pile_next (U : Pat) (n : ℕ) : pile U (n+1)=layer 1 U (pile U n) :=
  Function.iterate_succ_apply' _ _ _

theorem iter_next (a : O) (n : ℕ) : iter a (n+1)=a^iter a n :=
  Function.iterate_succ_apply' _ _ _

theorem Block.iterate (h : Block U a) (l : 0<U.length) (n : ℕ) :
    Block (pile U n) (iter a n) := by
  induction n with
  | zero => exact unit
  | succ n ih =>
    rw [pile_next,iter_next]
    exact h.opow ih l

theorem pile_len (U : Pat) (n : ℕ) : (pile U n).length=U.length*n := by
  induction n with
  | zero => simp [pile]
  | succ n ih =>
    simp only [pile_next,layer,relabel,List.length_append,List.length_map,ih,Nat.mul_succ]
    omega

theorem pile_mono (U : Pat) (l : m ≤ n) : pile U m <+: pile U n := by
  induction m generalizing n with
  | zero => exact List.nil_prefix
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨Z,e⟩ := ih (Nat.le_of_succ_le_succ l)
      rw [pile_next,pile_next]
      exact ⟨relabel 1 U.length Z,by simp [layer,relabel,←e]⟩

theorem piled_mono (U : Pat) (l : m ≤ n) : piled U m <+: piled U n := by
  obtain ⟨Z,e⟩ := pile_mono U l
  exact ⟨Z,by rw [piled,piled,List.append_assoc,e]⟩

noncomputable def endHeight (a : O) := nfp (fun x : O=>a^x) 1

theorem end_eq (a : O) : (⨆ n,iter a n) = endHeight a :=
  iSup_iterate_eq_nfp _ _

theorem Block.end_bound (h : Block U a) (l : 0<U.length) : endHeight a ≤ allRankSup := by
  rw [←end_eq]
  exact Ordinal.iSup_le fun n=>below_all (h.iterate l n).root.valid (h.iterate l n).rank


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.pile_next
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.iter_next
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.iterate
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.pile_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.pile_mono
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.piled_mono
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.end_eq
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.end_bound
