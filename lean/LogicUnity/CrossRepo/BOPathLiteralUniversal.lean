import LogicUnity.CrossRepo.BOPathLiteralSyntax

/-!
# The existing common address order is primitive recursive

The artificial root decodes and validates a single pattern. All
remaining steps use the literal raw recursion.
-/

namespace LogicUnity.CrossRepo.BOPath.Literal
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RankLowerBounds (LitLT litLT_isWellOrder rank_lt_literal_type)
open Order (IsSuccLimit)
variable {c d : O} {f g : List ℕ → O}

open Primrec
open Notation (pathOf number path_number number_path)
variable {X : Type} [Primcodable X]
open OmegaLinedSeeds (rowSyntax patternSyntax)

theorem start_pr : Primrec startPattern := by
  have f := option_bind₁ (Primrec.ite (Primrec.eq.comp valid_pr (const true)) option_some
    (const (none : Option Pat)))
  apply (f.comp Primrec.decode).of_eq
  intro i
  unfold startPattern
  cases Encodable.decode (α:=Pat) i with
  | none => rfl
  | some p => simp [Option.filter]

theorem step_pr : Primrec₂ universalStep := by
  have u : Primrec fun q : Option Pat × ℕ=> (startPattern q.2).map some :=
    (option_map₁ option_some).comp (start_pr.comp snd)
  apply (option_casesOn fst u
    ((option_map₁ option_some).comp (Primitive.raw.comp snd (snd.comp fst))).to₂).to₂.of_eq
  rintro (_|p) i <;> rfl

theorem walks_pr {S : Type} [Primcodable S]
    {step : S → ℕ → Option S} (p : Primrec₂ step) : Primrec₂ (walk step) := by
  let move (q : Option S) (i : ℕ) := q.bind (fun z=>step z i)
  have g : Primrec₂ move := option_bind fst (p.comp snd (snd.comp fst)).to₂
  have k (xs : Row) : xs.foldl move none=none := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact ih
  apply (list_foldl snd (option_some.comp fst) (Primrec.comp g snd).to₂).to₂.of_eq
  intro z xs
  induction xs generalizing z with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons,walk]
    change xs.foldl move (step z i)=_
    cases step z i with
    | none => exact k _
    | some q => exact ih q

theorem universal_pr : Primrec universalLive :=
  option_isSome.comp ((walks_pr step_pr).comp (const none) Primrec.id)

def inOrder (i : ℕ) := universalLive (pathOf i)
def leftOf (i j : ℕ) := KB (pathOf i) (pathOf j)

theorem inOrder_pr : Primrec inOrder := universal_pr.comp Primitive.paths

theorem leftOf_pr : PrimrecRel leftOf :=
  kb_pr.comp (Primitive.paths.comp fst) (Primitive.paths.comp snd)

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.start_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.step_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.walks_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.universal_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.inOrder_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.leftOf_pr
