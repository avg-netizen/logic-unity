import LogicUnity.CrossRepo.BOPathProjectionRestriction

/-!
# Exactly the same type remains at the failed pointer tests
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
variable {f : Nodes l → O} {μ : Row → Pat → O}

theorem Between.iff (z : Between P l x μ) (v : Valid P) (m : Branch l ↪r Branch (sources P)) :
    WellFounded (before l) ↔ Ranked P := by
  constructor
  · intro w
    exact (ranked_iff_acc v).mpr (z.well ((numberIso l).symm.toRelEmbedding.wellFounded
      (unpreface w)))
  · rintro ⟨a,r⟩
    letI := sources_well r
    letI := ((numberIso l).toRelEmbedding.trans m).isWellOrder
    obtain ⟨w,_⟩ := prefaced (l:=l)
    exact w.wf

theorem Between.exact (z : Between P l x μ) (m : Branch l ↪r Branch (sources P))
    (p : Root P) (r : HasRankRaw P a) (t : Raw.case P=.limit)
    (e : (ω:O)^a=a) (g : ε₀<a) (u : x*a=a) [IsWellOrder _ (Branch l)] :
    Ordinal.type (Branch l)=a := by
  letI := sources_well r
  exact le_antisymm (m.ordinal_type_le.trans_eq (sources_exact p r t e g)) (z.recovers r u)

theorem Between.presents (z : Between P l x μ) (m : Branch l ↪r Branch (sources P))
    (p : Root P) (r : HasRankRaw P a) (t : Raw.case P=.limit)
    (e : (ω:O)^a=a) (g : ε₀<a) (u : x*a=a) (b : Primrec l) : Presents l a := by
  letI := sources_well r
  letI := m.isWellOrder
  letI := (numberIso l).toRelEmbedding.isWellOrder
  obtain ⟨w,h⟩ := prefaced (l:=l)
  have k := (numberIso l).ordinalType_congr.trans (z.exact m p r t e g u)
  exact ⟨before_pr (b.comp Primitive.paths),w,h.trans (by rw [k,absorbs e])⟩

theorem left_absorb (e : (ω:O)^a=a) (l : 0<x) (g : x<a) : x*a=a := by
  have t := add_omega0_opow (g.trans_eq e.symm)
  rw [e] at t
  refine le_antisymm ?_ (isNormal_mul_right l).strictMono.le_apply
  calc
    x*a ≤ (ω:O)^x*ω^a := by rw [e];exact mul_le_mul_left (right_le_opow _ one_lt_omega0) _
    _ = a := by rw [←opow_add,t,e]

theorem faults_wf (v : Valid P) :
    PrimrecRel (before (faults P)) ∧ (WellFounded (before (faults P)) ↔ Ranked P) :=
  ⟨before_pr (faults_pr.comp (const P) Primitive.paths),(failure_between v).iff v (subset P)⟩

theorem faults_exact (p : Root P) (r : HasRankRaw P a) (t : Raw.case P=.limit)
    (e : (ω:O)^a=a) (g : ε₀<a) : Presents (faults P) a :=
  (failure_between p.valid).presents (subset P) p r t e g (left_absorb e (cap_lt 0) g)
    (faults_pr.comp (const P) Primrec.id)

open Alexander313.Carlson (coreBound)
theorem faults_bo : Presents (faults Named.bo) coreBound :=
  faults_exact bo HeightWilkenTrace.rank_coreBound (by decide) Above.Product.core_power Series.core_large

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.Between.iff
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Between.exact
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Between.presents
#print axioms LogicUnity.CrossRepo.BOPath.Projection.left_absorb
#print axioms LogicUnity.CrossRepo.BOPath.Projection.faults_wf
#print axioms LogicUnity.CrossRepo.BOPath.Projection.faults_exact
#print axioms LogicUnity.CrossRepo.BOPath.Projection.faults_bo
