import LogicUnity.CrossRepo.BOPathProjectionOne

/-!
# Width and depth through an arbitrarily long descending sweep

At each step the prefix through the selected row is still the old
one. The sharp input budget therefore applies at every splice.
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
open RawCompletionConfluence RawSpineCompletion

theorem sweep {C : Pat} (vC : Valid C) (t : Profile C d n) :
    ∀ k {P : Pat},Valid P→k≤ C.length→k≤ P.length→C.take k=P.take k→
      Profile P (d+d) (n+2*d) →
      Profile ((schedule C k).foldl (fun X i=>fullcomp X (i+1)) P) (d+d) (n+2*d) := by
  intro k
  induction k with
  | zero => intro P v fitC fit agree g;simpa [schedule] using g
  | succ i ih =>
    intro P v fitC fit agree g
    have ii : i< P.length := by omega
    have ic : i< C.length := by omega
    have same : C.getD i ([],0)=P[i] := by
      rw [List.getD_eq_getElem _ _ ic]
      have one := lookup_same agree (Nat.lt_succ_self i)
      rwa [List.getElem?_eq_getElem ic,List.getElem?_eq_getElem ii,Option.some.injEq] at one
    have before : C.take i=P.take i := take_eq agree (Nat.le_succ _)
    rw [schedule_succ,same]
    by_cases awake : suitable P[i].1=true
    · simp only [awake,if_true,List.singleton_append,List.foldl_cons]
      let Q := fullcomp P (i+1)
      have qv := (fullcomp_post v ii awake).1
      have old := fullcomp_keeps_before P i
      have iQ : i≤ Q.length := by have k := old.length_le; simp [List.length_take,ii.le] at k; exact k
      have stay : P.take i=Q.take i := by
        simpa only [List.length_take,Nat.min_eq_left ii.le] using List.prefix_iff_eq_take.mp old
      have join : C.take i=Q.take i := before.trans stay
      have width := t.width _ (List.getElem_mem ic)
      rw [List.getD_eq_getElem _ _ ic] at same
      rw [same] at width
      have c := cost_le vC t ic
      rw [shared_cost vC ic ii agree] at c
      have small (p : ℕ) (l : p ≤ i+1) : depth P p≤d :=
        (shared_depth vC v fitC agree l).symm.trans_le (t.chain _ (l.trans fitC))
      exact ih qv ic.le iQ join (one_step v ii awake g small width c)
    · have no := Bool.eq_false_iff.mpr awake
      simpa only [no,Bool.false_eq_true,if_false,List.nil_append] using ih v ic.le ii.le before g

theorem Profile.normalize (v : Valid P) (t : Profile P d n) :
    Profile (canonical P) (d+d) (n+2*d) := by
  refine sweep v t _ v le_rfl le_rfl rfl ⟨?_,?_⟩
  · exact fun p h=>(t.chain p h).trans (Nat.le_add_right ..)
  · exact fun r h=>(t.width r h).trans (Nat.le_add_right ..)

theorem Profile.materialize (v : Valid P) (t : Profile P d n) (u : M P=some Q) :
    Profile Q (4*d) (n+4*d) := by
  unfold M at u
  obtain ⟨C,c,rfl⟩ := Option.map_eq_some_iff.mp u
  have g := (t.copy v c).normalize (copied_valid v c)
  rw [show d+d+(d+d)=4*d by omega,show 2*(d+d)=4*d by omega] at g
  exact g

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.sweep
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Profile.normalize
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Profile.materialize
