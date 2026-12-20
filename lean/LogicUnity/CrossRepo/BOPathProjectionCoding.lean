import LogicUnity.CrossRepo.BOPathProjectionSources

/-!
# Formal descent using only indices at M sources

The next M source always lies below the preceding one in the
Kleene–Brouwer comparison, regardless of intervening indices.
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

def Labels (P : Pat) (f : Sources P → O) :=
  ∀ u v, Branch (sources P) u v → f u<f v

def Covered (P : Pat) (f : Sources P → O) (xs : Row) (a : O) :=
  ∀ ys, ∀ h : sources P (xs++ys)=true, f ⟨xs++ys,h⟩ < a

theorem covers_hits {f : Sources P → O} (d : Labels P f)
    (w : walk rawStep P xs=some Q) (k : Covered P f xs a) :
    Acc Hit Q ∧ ticks Q ≤ a := by
  induction a using WellFoundedLT.induction generalizing Q xs with
  | ind a ih =>
    have c (R : Pat) (e : Hit R Q) : Acc Hit R ∧ ticks R<a := by
      obtain ⟨ys,h,t⟩ := mark_after w e
      have b : Covered P f ((xs++ys)++[0]) (f ⟨xs++ys,h⟩) := by
        intro zs l
        apply d
        change KB (((xs++ys)++[0])++zs) (xs++ys)
        rw [List.append_assoc]
        exact extends_kb _ _ _
      obtain ⟨u,m⟩ := ih _ (k ys h) t b
      exact ⟨u,m.trans_lt (k ys h)⟩
    have v : Acc Hit Q := .intro _ fun R e=>(c R e).1
    exact ⟨v,ticks_le v fun R e=>(c R e).2⟩

theorem sources_lower [IsWellOrder _ (Branch (sources P))] :
    Acc Hit P ∧ ticks P ≤ Ordinal.type (Branch (sources P)) := by
  apply covers_hits (f:=Ordinal.typein (Branch (sources P))) (xs:=[])
  · intro u v h
    exact (Ordinal.typein_lt_typein _).mpr h
  · rfl
  · exact fun _ _=>Ordinal.typein_lt_type _ _

theorem source_acc (w : WellFounded (Branch (sources P))) : Acc Hit P := by
  let f : Sources P → O := fun u=>(w.apply u).rank
  have d : Labels P f := by
    intro u v h
    exact (w.apply v).rank_lt_of_rel h
  refine (covers_hits (a:=⨆ u,f u+1) d (xs:=[]) (Q:=P) rfl ?_).1
  intro ys h
  exact (lt_add_one _).trans_le (Ordinal.le_iSup (fun u=>f u+1) ⟨[]++ys,h⟩)

theorem sources_iff (v : Valid P) : WellFounded (Branch (sources P)) ↔ Ranked P := by
  refine ⟨fun h=>(ranked_hits v).mpr (source_acc h),?_⟩
  rintro ⟨a,r⟩
  exact (sources_well r).wf

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.covers_hits
#print axioms LogicUnity.CrossRepo.BOPath.Projection.sources_lower
#print axioms LogicUnity.CrossRepo.BOPath.Projection.source_acc
#print axioms LogicUnity.CrossRepo.BOPath.Projection.sources_iff
