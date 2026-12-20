import LogicUnity.CrossRepo.BOPathProjectionSpan

/-!
# Ordinary copying at most doubles predecessor depth

A predecessor path starts with a translated path in the copied
interval. After leaving it the path is in the unaltered prefix.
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

theorem Segment.ap (v : Valid P) (e : Segment P Q r)
    (l : P.length≤p) (t : p≤Q.length) :
    apEntry r.1 r.2 (predecessor P (source P r p))=some (predecessor Q p) ∧
    (Q.getD (p-1) ([],0)).1.length≤(P.getD (source P r p-1) ([],0)).1.length := by
  obtain ⟨a,b,g⟩ := e.place v l t
  have fit : source P r p-1<P.length := by omega
  have k := (v.rows _ fit).nontrivial
  rw [←List.getD_eq_getElem _ ([],0) fit] at k
  obtain ⟨z,u,y⟩ := Option.map_eq_some_iff.mp g
  unfold predecessor
  rw [←y]
  exact ⟨ap_fromEnd u (by decide) k,(ap_length u).symm.le⟩

theorem Segment.old_depth (v : Valid P) (w : Valid Q) (e : Segment P Q r) (l : p<P.length) :
    depth Q p=depth P p := by
  obtain ⟨B,_,rfl⟩ := e.body
  have f : p≤P.dropLast.length := by rw [List.length_dropLast];omega
  exact congrArg List.length ((signature_prefix w (List.prefix_append P.dropLast B) p f).symm.trans
    (signature_prefix v (List.dropLast_prefix P) p f))

theorem Segment.new_depth (v : Valid P) (w : Valid Q) (e : Segment P Q r)
    (h : Profile P d n) (l : P.length≤p) (t : p≤Q.length) :
    depth Q p≤d+depth P (source P r p) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have a := v.base_len.trans l
    have b : 0<p := by omega
    obtain ⟨z,j,_⟩ := e.place v l t
    have k := predecessor_lt w b t
    rw [depth_pred w b t,depth_pred v z j,← Nat.add_assoc]
    apply Nat.succ_le_succ
    by_cases u : predecessor Q p<P.length
    · rw [e.old_depth v w u]
      exact (h.chain _ u.le).trans (Nat.le_add_right ..)
    have m := le_of_not_gt u
    have y : source P r (predecessor Q p)=predecessor P (source P r p) :=
      entry_above e.tag (e.ap v l t).1 m
    rw [←y]
    exact ih _ k m (k.le.trans t)

theorem Profile.copy (v : Valid P) (h : Profile P d n) (c : copied P=some Q) :
    Profile Q (d+d) n := by
  have w := copied_valid v c
  obtain ⟨r,e⟩ := segment v c
  constructor
  · intro p t
    rcases lt_or_ge p P.length with l|l
    · rw [e.old_depth v w l]
      exact (h.chain _ l.le).trans (Nat.le_add_right ..)
    exact (e.new_depth v w h l t).trans
      (Nat.add_le_add_left (h.chain _ (e.place v l t).2.1) _)
  intro s m
  obtain ⟨i,k,rfl⟩ := List.mem_iff_getElem.mp m
  rcases lt_or_ge (i+1) P.length with l|l
  · obtain ⟨B,_,rfl⟩ := e.body
    have g : i<P.dropLast.length := by rw [List.length_dropLast];omega
    rw [List.getElem_append_left g]
    exact h.width _ ((List.dropLast_prefix P).subset (List.getElem_mem g))
  have u := (e.ap v l k).2
  obtain ⟨a,b,_⟩ := e.place v l k
  have g : source P r (i+1)-1<P.length := by omega
  rw [Nat.add_sub_cancel,List.getD_eq_getElem _ _ k,List.getD_eq_getElem _ _ g] at u
  exact u.trans (h.width _ (List.getElem_mem g))

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.Segment.ap
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Segment.old_depth
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Segment.new_depth
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Profile.copy
