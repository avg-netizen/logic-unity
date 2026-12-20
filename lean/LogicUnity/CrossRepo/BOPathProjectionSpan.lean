import LogicUnity.CrossRepo.BOPathProjectionDepth

/-!
# Predecessors in the new part of a successful ordinary copy

Any edge that stays in the new part traces an actual predecessor
edge in the source interval.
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

structure Segment (P Q : Pat) (r : Row × ℕ) : Prop where
  tag : RowAt P.length r
  starts : 0<cutLo r
  body : ∃ B, optMap (remap r) (spanRows P r)=some B ∧ Q=P.dropLast++B

theorem segment (v : Valid P) (c : copied P=some Q) : ∃ r,Segment P Q r := by
  have l := v.base_len
  have t := v.rows (P.length-1) (by omega)
  rw [show P.length-1+1=P.length by omega] at t
  rw [copied] at c
  split at c
  · contradiction
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at c
  let r := P[P.length-1]'(by omega)
  refine ⟨r,?_⟩
  change (if r.1.length<r.2+2 ∨ cutLo r<1 then none else
    (optMap (remap r) (spanRows P r)).map (P.dropLast++·))=some Q at c
  split at c
  · contradiction
  rename_i ok
  obtain ⟨B,b,e⟩ := Option.map_eq_some_iff.mp c
  exact ⟨t,by omega,B,b,e.symm⟩

def source (P : Pat) (r : Row × ℕ) (p : ℕ) := cutLo r + (p-P.length)

theorem Segment.place (v : Valid P) (h : Segment P Q r)
    (l : P.length≤p) (t : p≤Q.length) :
    0<source P r p ∧ source P r p≤P.length ∧
    remap r (P.getD (source P r p-1) ([],0))=some (Q.getD (p-1) ([],0)) := by
  obtain ⟨B,b,rfl⟩ := h.body
  have d := optMap_rel _ b
  have z := h.starts
  have g := v.base_len
  have k : p-P.length<B.length := by rw [List.length_append,List.length_dropLast] at t;omega
  have e : p-P.length<(spanRows P r).length := k.trans_eq d.length_eq.symm
  obtain ⟨i,u⟩ := span_get _ e
  have m := d.get e k
  change remap r (spanRows P r)[p-P.length]=some B[p-P.length] at m
  rw [u] at m
  unfold source
  refine ⟨by omega,by omega,?_⟩
  rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega),
    List.getElem_append_right (by rw [List.length_dropLast];omega)]
  simp only [show cutLo r+(p-P.length)-1=cutLo r-1+(p-P.length) by omega,
    show p-1-P.dropLast.length=p-P.length by rw [List.length_dropLast];omega]
  exact m

theorem entry_above (tag : RowAt n r) (e : apEntry r.1 r.2 p=some q) (l : n≤q) :
    cutLo r+(q-n)=p := by
  have mid : apEntry r.1 r.2 (cutLo r)=some n := by
    rw [cutLo,entry_affine tag.increasing tag.step_fits (le_refl _) (cuts tag).1.le]
    simp [tag.own]
  have h : cutLo r≤p := le_of_not_gt fun w=>
    l.not_gt (apEntry_strict tag.increasing tag.step_pos tag.step_fits w e mid)
  have k : p≤cutHi r := by
    by_contra! b
    simp only [apEntry,if_pos (show fromEnd r.1 (r.2+1)<p from b)] at e
    contradiction
  rw [entry_affine tag.increasing tag.step_fits h k,tag.own,Option.some.injEq] at e
  unfold cutLo at *
  omega

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.segment
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Segment.place
#print axioms LogicUnity.CrossRepo.BOPath.Projection.entry_above
