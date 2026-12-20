import LogicUnity.CrossRepo.BOPathProjectionCoding

/-!
# The primitive recursive order of materialization sites

At every stable deletion-free epsilon limit above ε₀, the subset
alone has the full order type. Completing its domain to all natural
numbers adds a left omega, absorbed at those ranks.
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

def proper (P : Pat) (u : Raw.case P≠.M) :
    Branch (sources P) ↪r Branch (below (tree P) (number [])) where
  toFun s := ⟨s.val,below_iff.mpr ⟨((included P) s).property,by
    rw [path_number]
    rcases s with ⟨_ | ⟨i,xs⟩,h⟩
    · obtain ⟨Q,k,g⟩ := source_iff.mp h
      have e : P=Q := Option.some.inj k
      exact (u (e.symm ▸ g)).elim
    · exact KB.beforeRoot i xs⟩⟩
  inj' := fun _ _ h=>Subtype.ext (congrArg (fun t : {s // below (tree P) (number []) s=true}=>t.val) h)
  map_rel_iff' := Iff.rfl

theorem sources_exact (p : Root P) (r : HasRankRaw P a) (l : Raw.case P=.limit)
    (e : (ω:O)^a=a) (g : ε₀<a) [IsWellOrder _ (Branch (sources P))] :
    Ordinal.type (Branch (sources P))=a := by
  letI : IsWellOrder _ (Branch (tree P)) := litLT_isWellOrder (raw_calls_accessible r)
  letI := litLT_isWellOrder (raw_calls_accessible r)
  obtain ⟨W,h⟩ := empty_segment (l:=tree P) rfl (branch_exact p r l e)
  letI := W
  have m := (proper P (by rw [l];decide)).trans (numberIso _).symm.toRelEmbedding
  exact le_antisymm (m.ordinal_type_le.trans_eq h)
    ((eps_ticks p r l e g).symm.trans_le sources_lower.2)

theorem source_pr (P : Pat) : PrimrecRel (before (sources P)) :=
  before_pr (sources_pr.comp (const _) Primitive.paths)

theorem wf_iff (v : Valid P) : WellFounded (before (sources P)) ↔ Ranked P := by
  refine ⟨fun t=>(sources_iff v).mp ((numberIso _).symm.toRelEmbedding.wellFounded
    (unpreface t)),?_⟩
  rintro ⟨a,r⟩
  letI := sources_well r
  letI := (numberIso (sources P)).toRelEmbedding.isWellOrder
  obtain ⟨w,_⟩ := prefaced (l:=sources P)
  exact w.wf

theorem source_order (p : Root P) (r : HasRankRaw P a) (l : Raw.case P=.limit)
    (e : (ω:O)^a=a) (g : ε₀<a) : Presents (sources P) a := by
  letI := sources_well r
  letI := (numberIso (sources P)).toRelEmbedding.isWellOrder
  obtain ⟨w,h⟩ := prefaced (l:=sources P)
  have z := (numberIso (sources P)).ordinalType_congr.trans (sources_exact p r l e g)
  exact ⟨source_pr P,w,h.trans (by rw [z,absorbs e])⟩

open Alexander313.Carlson (coreBound)
theorem sources_bo : Presents (sources Named.bo) coreBound :=
  source_order bo HeightWilkenTrace.rank_coreBound (by decide) Above.Product.core_power Series.core_large

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.proper
#print axioms LogicUnity.CrossRepo.BOPath.Projection.sources_exact
#print axioms LogicUnity.CrossRepo.BOPath.Projection.source_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.wf_iff
#print axioms LogicUnity.CrossRepo.BOPath.Projection.source_order
#print axioms LogicUnity.CrossRepo.BOPath.Projection.sources_bo
