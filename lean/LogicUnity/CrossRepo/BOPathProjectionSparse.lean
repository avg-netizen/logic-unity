import LogicUnity.CrossRepo.BOPathProjectionRecordCode

/-!
# Arbitrarily sparse length records preserve the full type at BO

Both the initial cutoff and the function setting subsequent cutoffs
are free. No global rank existence hypothesis is used.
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
variable {g : Row → Pat → ℕ} {b₀ : ℕ}

def recorded (g : Row → Pat → ℕ) (b₀ : ℕ) (P : Pat) :
    Branch (records g b₀ P) ↪r Branch (sources P) where
  toFun s := ⟨s.val,by
    obtain ⟨Q,e,h,_⟩ := records_iff.mp s.property
    exact source_iff.mpr ⟨Q,e,h.1⟩⟩
  inj' := fun _ _ h=>Subtype.ext (congrArg (fun t : Sources P=>t.1) h)
  map_rel_iff' := Iff.rfl

theorem record_between (g : Row → Pat → ℕ) (b₀ : ℕ) (v : Valid P) :
    Between P (records g b₀ P) (ε₀*ω) (fun xs=>interval (threshold g b₀ P xs)) where
  small := fun _ _ w=>interval_lt (walk_valid v w) _
  falls := by
    intro xs Q i R w e h
    simp only [new_threshold w i,h,Bool.false_eq_true,if_false]
    refine interval_drop (walk_valid v w) e fun k=>le_of_not_gt fun t=>?_
    exact Bool.eq_false_iff.mp h (records_iff.mpr ⟨Q,w,k,t⟩)

theorem sparse_iff (g : Row → Pat → ℕ) (b₀ : ℕ) (v : Valid P) :
    WellFounded (before (records g b₀ P)) ↔ Ranked P :=
  (record_between g b₀ v).iff v (recorded ..)

theorem sparse_pr (u : Primrec₂ g) (b₀ : ℕ) (P : Pat) :
    PrimrecRel (before (records g b₀ P)) :=
  before_pr ((records_pr u b₀).comp (const P) Primitive.paths)

theorem interval_absorbed (e : (ω:O)^a=a) (h : ε₀<a) : ε₀*ω*a=a := by
  have k := isPrincipal_mul_omega0_opow_opow a
  rw [e,e] at k
  exact left_absorb e (mul_pos (cap_lt 0) omega0_pos) (k h ((omega0_lt_epsilon 0).trans h))

theorem sparse_exact (g : Row → Pat → ℕ) (b₀ : ℕ) (p : Root P) (r : HasRankRaw P a)
    (t : Raw.case P=.limit) (e : (ω:O)^a=a) (h : ε₀<a)
    [IsWellOrder _ (Branch (records g b₀ P))] : Ordinal.type (Branch (records g b₀ P))=a :=
  (record_between g b₀ p.valid).exact (recorded ..) p r t e h (interval_absorbed e h)

theorem sparse_presents (u : Primrec₂ g) (b₀ : ℕ) (p : Root P) (r : HasRankRaw P a)
    (t : Raw.case P=.limit) (e : (ω:O)^a=a) (h : ε₀<a) : Presents (records g b₀ P) a :=
  (record_between g b₀ p.valid).presents (recorded ..) p r t e h (interval_absorbed e h)
    ((records_pr u b₀).comp (const P) Primrec.id)

open Alexander313.Carlson (coreBound)
theorem sparse_bo (u : Primrec₂ g) (b₀ : ℕ) : Presents (records g b₀ Named.bo) coreBound :=
  sparse_presents u b₀ bo HeightWilkenTrace.rank_coreBound (by decide)
    Above.Product.core_power Series.core_large

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.record_between
#print axioms LogicUnity.CrossRepo.BOPath.Projection.sparse_iff
#print axioms LogicUnity.CrossRepo.BOPath.Projection.sparse_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.sparse_exact
#print axioms LogicUnity.CrossRepo.BOPath.Projection.sparse_presents
#print axioms LogicUnity.CrossRepo.BOPath.Projection.sparse_bo
