import LogicUnity.CrossRepo.BOPathProductDiagonal

/-!
# The rank of a self-copy and repeated suffixes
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


open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


def diagonal (U : Pat) := U ++ [stub (slot U)]

theorem Block.diagonal_rank (h : Block U a) (n : 0 < U.length) :
    Block (diagonal U) (a^a) := by
  have g : 4 < slot U := by rw [slot_eq];omega
  have k := h.opow h n
  have cp := diagonal_copy h.root.valid n
  have tag : Raw.case (stem++U++[stub (slot U)])=.M := by
    have len : (stem++U++[stub (slot U)]).length≠2 := by simp;omega
    rw [Raw.case,if_neg len,cp,if_neg (by simp)]
    exact kind_concat (q:=stem++U) (s:=[3,4,slot U,slot U+1]) (l:=1) (by simp;omega)
  have step := M_of_triv cp (fun r m z=>by simpa using k.root.stable [] r m z)
  have r := HasRankRaw.trans tag step k.rank
  have f : NoDel (stem++U++[stub (slot U)]) := by
    apply start (by rw [tag];decide)
    intro i Q e
    by_cases t : i=0
    · have eq : stem++layer 1 U U=Q := by simpa only [rawStep,tag,t,if_true,step,Option.some.injEq] using e
      exact eq ▸ k.root.free
    simp only [rawStep,tag,if_neg t,reduceCtorEq] at e
  rw [List.append_assoc] at f r
  unfold diagonal
  refine ⟨Linked.cat.mpr ⟨h.linked,?_⟩,⟨by rw [←List.append_assoc];exact valid_snoc h.root.valid (stub_at g),
    by rw [←List.append_assoc];exact stable_append_unsuitable h.root.stable (by simp [suitable,stub]),f,_,r⟩,r⟩
  intro t m
  obtain rfl := List.mem_singleton.mp m
  exact .upper (stub_form g)

theorem as_point (U : Pat) : point (leaf++U) = slot U := by
  rw [point,←List.append_assoc];rfl

def sequence (U V : Pat) (n : ℕ) := U ++ RawTransientClosure.copies (slot U) V n

def closeAt (U V : Pat) := U++V++[nodeRow (slot U) (slot (U++V))]

theorem Block.close {g : ℕ → O} (h : Block (U++V) a) (l : 0 < V.length)
    (k : ∀ m, Block (sequence U V (2^(m+1))) (g m)) :
    Block (closeAt U V) (⨆ m,g m) := by
  have u : 3 < slot U := by rw [slot_eq];omega
  have t : slot U < slot (U++V) := by rw [slot_eq,slot_eq,List.length_append];omega
  have v : Solid (leaf++U++V) a := by rw [List.append_assoc];exact h.powered
  have f := basic.close (D:=leaf++U) (U:=V) (a:=a) (g:=g) v (by rwa [as_point]) l
    (fun m=>by rw [repeats,as_point,List.append_assoc];exact (k m).powered)
  rw [push,List.append_assoc leaf U V,as_point,as_point,List.append_assoc] at f
  exact Block.ofSolid (h.linked.node u.le t) f


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.diagonal_rank
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.as_point
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.close
