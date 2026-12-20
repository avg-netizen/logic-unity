import LogicUnity.CrossRepo.BOPathProjectionNamedTicks
import LogicUnity.CrossRepo.BOPathLiteralEmptyCut

/-!
# A primitive recursive domain consisting of just the M sources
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
open Literal
open Primrec
open Notation (pathOf number path_number number_path)
open RankLowerBounds (LitLT litLT_isWellOrder)
variable {l : Row → Bool}

def sources (P : Pat) (xs : Row) := tree P xs &&
  decide (Primitive.tag (Raw.case ((walk rawStep P xs).getD []))=4)

theorem sources_pr : Primrec₂ sources :=
  Primrec.and.comp tree_pr
    (Primrec.eq.comp (Primitive.case_pr.comp
      (option_getD.comp Primitive.walks (const []))) (const 4)).decide

theorem source_iff : sources P xs=true ↔ ∃ Q,walk rawStep P xs=some Q ∧ Raw.case Q=.M := by
  cases w : walk rawStep P xs with
  | none => simp [sources,tree,w]
  | some Q => cases c : Raw.case Q <;> simp [sources,tree,w,c,Primitive.tag]

abbrev Sources (P : Pat) := {s // sources P s=true}

def included (P : Pat) : Branch (sources P) ↪r Branch (tree P) where
  toFun s := ⟨_,(Bool.and_eq_true _ _ |>.mp s.property).1⟩
  inj' := fun _ _ h=>Subtype.ext (congrArg (fun t : {s // tree P s=true}=>t.val) h)
  map_rel_iff' := Iff.rfl

theorem sources_well (r : HasRankRaw P a) : IsWellOrder _ (Branch (sources P)) := by
  letI : IsWellOrder _ (Branch (tree P)) := litLT_isWellOrder (raw_calls_accessible r)
  exact (included P).isWellOrder

theorem reached_walk (e : Reaches P Q) : ∃ ys,walk rawStep P ys=some Q := by
  induction e with
  | refl => exact ⟨[],rfl⟩
  | tail _ s ih =>
    obtain ⟨i,h⟩ := s
    obtain ⟨ys,w⟩ := ih
    exact ⟨i::ys,by simp [walk,h,w]⟩

theorem extends_kb (xs : Row) (i : ℕ) (ys : Row) : KB (xs++i::ys) xs := by
  induction xs with
  | nil => exact .beforeRoot _ _
  | cons _ _ ih => exact .same ih

theorem mark_after (w : walk rawStep P xs=some Q) (h : Hit R Q) :
    ∃ ys,sources P (xs++ys)=true ∧ walk rawStep P ((xs++ys)++[0])=some R := by
  obtain ⟨U,t,c,g⟩ := h
  obtain ⟨ys,e⟩ := reached_walk (show Reaches Q U from t.mono fun _ _ u=>u.1)
  have k : walk rawStep P (xs++ys)=some U := by rw [walk_append,w,Option.bind_some,e]
  exact ⟨ys,source_iff.mpr ⟨U,k,c⟩,by rw [walk_append,k];simp [walk,rawStep,c,g]⟩

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.sources_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.source_iff
#print axioms LogicUnity.CrossRepo.BOPath.Projection.included
#print axioms LogicUnity.CrossRepo.BOPath.Projection.sources_well
#print axioms LogicUnity.CrossRepo.BOPath.Projection.reached_walk
#print axioms LogicUnity.CrossRepo.BOPath.Projection.extends_kb
#print axioms LogicUnity.CrossRepo.BOPath.Projection.mark_after
