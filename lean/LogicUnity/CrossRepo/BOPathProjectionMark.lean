import LogicUnity.CrossRepo.BOPathProjectionPointerCode

/-!
# An executable guard for M steps that defeat the pointer test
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
open RawAffineProjection (shadowRow shadow_valid shadow_pure shadow_length shadow_limit
  shadow_affine_M shadowFits shadowFits_iff)
open RawMinimalBadSpine (CutMove)
open RawAffineTransient (Affine)
local notation "π" => RawAffineProjection.shadow

open Primrec Literal
open RawAffineProjection (shadowIndex)

theorem fits_pr : Primrec₂ shadowFits := by
  have u := Primitive.raw.comp (shadow_pr.comp (fst (β:=Pat))) index_pr
  have v := shadow_pr.comp (snd (α:=Pat))
  have e := (Primrec.eq.comp v (list_take.comp (list_length.comp v)
    (option_getD.comp u (const [])))).decide
  apply (Primrec.and.comp (option_isSome.comp u) e).of_eq
  rintro ⟨P,Q⟩
  change ((rawStep (π P) (shadowIndex P Q)).isSome &&
    decide (π Q = ((rawStep (π P) (shadowIndex P Q)).getD []).take (π Q).length)) = shadowFits P Q
  unfold shadowFits
  cases rawStep (π P) (shadowIndex P Q) with
  | none => rfl
  | some R => simp [List.prefix_iff_eq_take]

def mark (P : Pat) : Bool :=
  decide (Primitive.tag (Raw.case P)=4) && (M P).isSome && !shadowFits P ((M P).getD [])

theorem mark_pr : Primrec mark :=
  Primrec.and.comp (Primrec.and.comp (Primrec.eq.comp Primitive.case_pr (const 4)).decide
    (option_isSome.comp Primitive.move))
    (Primrec.not.comp (fits_pr.comp Primrec.id (option_getD.comp Primitive.move (const []))))

theorem mark_iff : mark P=true ↔ Failed P := by
  cases k : M P <;> cases c : Raw.case P <;> simp [mark,k,c,Failed,Primitive.tag]

def faults (P : Pat) (xs : Row) : Bool :=
  tree P xs && mark ((walk rawStep P xs).getD [])

theorem faults_pr : Primrec₂ faults :=
  Primrec.and.comp tree_pr (mark_pr.comp (option_getD.comp Primitive.walks (const [])))

theorem faults_iff : faults P xs=true ↔ ∃ Q, walk rawStep P xs=some Q ∧ Failed Q := by
  cases w : walk rawStep P xs <;> simp [faults,tree,w,mark_iff]

def subset (P : Pat) : Branch (faults P) ↪r Branch (sources P) where
  toFun s := ⟨s.val,by
    obtain ⟨Q,e,h⟩ := faults_iff.mp s.property
    exact source_iff.mpr ⟨Q,e,h.1⟩⟩
  inj' := fun _ _ h=>Subtype.ext (congrArg (fun t : Sources P=>t.1) h)
  map_rel_iff' := Iff.rfl

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.fits_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.mark_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.mark_iff
#print axioms LogicUnity.CrossRepo.BOPath.Projection.faults_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.faults_iff
#print axioms LogicUnity.CrossRepo.BOPath.Projection.subset
