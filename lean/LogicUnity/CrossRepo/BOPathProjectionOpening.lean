import LogicUnity.CrossRepo.BOPathProjectionUpper

/-!
# Limit transport requires no stability of the receiving prefix

During a pure extension there is no M sweep across the seam.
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
open RawFrozenSuffixCopy RawStableCopy RawTransientClosure
open RawPrefixRelativeRank (Relative)
open LogicUnity.Lanes.AstraA6.BlockAmplification
open Above.Words
open RawPointerWords (encode encode_pure encode_valid_iff)
variable {F : Pat}

theorem drop_shift (P : Pat) (n : D≠[]) :
    (inflate P D).dropLast=inflate P D.dropLast ∧
      (base++D).dropLast=base++D.dropLast := by
  obtain ⟨Y,t,rfl⟩ := (nil_or_last _).resolve_left n
  rw [inflate_snoc,List.dropLast_concat,List.dropLast_concat,← List.append_assoc,List.dropLast_concat]
  exact ⟨rfl,rfl⟩

theorem open_shift (u : Valid U) (v : Valid (base++D)) (i : Isolated D)
    (c : Raw.case (base++D)=.limit) (e : E (base++D) m=some Q) :
    ∃ Y,Q=base++Y ∧ E (inflate U D) m=some (inflate U Y) ∧ Isolated Y := by
  have n : D≠[] := by rintro rfl; contradiction
  obtain ⟨B,t,rfl⟩ := (nil_or_last _).resolve_left n
  obtain ⟨a,lo,fit,eq⟩ := RawLinearExpansion.limit_row_form v c
  simp only [←List.append_assoc,List.dropLast_concat,List.length_append,List.length_singleton,
    List.append_cancel_left_eq,List.cons.injEq,and_true] at eq fit
  subst t
  have big : 3 ≤ (base++B).length+1 := by simp [base]
  have old : Valid (base++B) := by
    rw [←List.append_assoc] at v
    have k := v.dropLast (by simp [base])
    rwa [List.dropLast_concat] at k
  have pref : Isolated B := fun r h=>i _ (List.mem_append_left _ h)
  obtain ⟨out,k1,k2,done⟩ := iterate_at_cut u old pref lo (by simpa using fit) m
  have f : mapRow (sh 3 (U.length-2)) (nodeRow a ((base++B).length+1))=
      nodeRow (a+(U.length-2)) ((base++B).length+1+(U.length-2)) := by
    rw [mapped_node le_rfl big (Or.inr lo)]
    simp only [sh,if_neg (not_lt.mpr lo),if_neg (not_lt.mpr big)]
  have g : Eiter a m (base++B)=some Q := by
    simpa only [←List.append_assoc,E,List.getLast?_concat,List.dropLast_concat,nodeRow,
      if_neg (show a≠0 by omega),fromEnd,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,
      Option.getD_some,List.length_cons,List.length_nil,show 6-3=3 by decide] using e
  obtain ⟨Y,z,eq⟩ := Option.map_eq_some_iff.mp (k1.symm.trans g)
  refine ⟨Y,eq.symm,?_,done _ z⟩
  rw [List.length_append] at f
  rw [inflate_snoc,f]
  simpa only [E,List.getLast?_concat,List.dropLast_concat,nodeRow,
    if_neg (show a+(U.length-2)≠0 by omega),fromEnd,List.getD,List.getElem?_cons_succ,
    List.getElem?_cons_zero,Option.getD_some,List.length_cons,List.length_nil,
    show 6-3=3 by decide,z,Option.map_some] using k2

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.drop_shift
#print axioms LogicUnity.CrossRepo.BOPath.Projection.open_shift
