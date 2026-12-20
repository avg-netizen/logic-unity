import LogicUnity.CrossRepo.BOPathProjectionTransport

/-!
# Uniform estimates for a single step of the descending sweep
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}
open RawAncestrySignatures RawOrderedCopy RawCompletionCost RawStableSweep
open RawCompletionLocality RawPersistentPrefix RawStablePrefixAccess
open RawStableCopy Relation
variable {d h u z p q : ℕ} {r r' : Row × ℕ}

theorem one_step (v : Valid P) (k : i<P.length) (a : suitable P[i].1=true)
    (g : Profile P (d+d) (n+2*d)) (h : ∀ p,p ≤ i+1 → depth P p≤d)
    (f : P[i].1.length≤n) (b : rowCost P i≤d) :
    Profile (fullcomp P (i+1)) (d+d) (n+2*d) := by
  let T := inserted P (gapLo P[i]) (gapHi P[i])
  have bound : gapHi P[i]≤P.length := by have := (gap_bounds (v.rows _ k) a).2.1;omega
  have sz : T.length≤d := by simpa only [rowCost,List.getD_eq_getElem _ _ k,a,if_true] using b
  have shape : fullcomp P (i+1)=comp P (i+1) T := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem k]
    rfl
  by_cases z : T=[]
  · rw [shape,z]
    simpa [comp] using g
  let S := T.insertionSort (·≤·)
  have perm : S.length=T.length := (List.perm_insertionSort ..).length_eq
  have ord := inserted_sort v (lo:=gapLo P[i]) bound
  have live : S≠[] := by
    intro u
    exact z (List.length_eq_zero_iff.mp (by rw [←perm,u];rfl))
  have fx : fullcomp P (i+1)=splice P i P[i] S := by
    rw [shape,splice_relation i (List.getElem?_eq_getElem k) z]
  have C := (fullcomp_post v k a).1
  have len : (fullcomp P (i+1)).length=P.length+S.length := by rw [perm]; exact full_length k
  rw [fx] at C len ⊢
  exact ⟨after_shift v C k len (predecessor_splice v k a live ord.1 ord.2) g h (perm.trans_le sz),
    splice_width v k g f S (perm.trans_le sz)⟩

theorem shared_depth (v : Valid P) (u : Valid U) (k : i≤P.length)
    (e : P.take i=U.take i) (t : p ≤ i) : depth P p=depth U p := by
  have h : p≤(P.take i).length := by simpa [k]
  have w : P.take i<+:U := by rw [e]; exact List.take_prefix ..
  exact congrArg List.length ((signature_prefix v (List.take_prefix ..) _ h).symm.trans
    (signature_prefix u w _ h))

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.one_step
#print axioms LogicUnity.CrossRepo.BOPath.Projection.shared_depth
