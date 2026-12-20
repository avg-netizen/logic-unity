import LogicUnity.CrossRepo.BOPathLiteralUniversal

/-!
# Every proper initial segment has a numerical cut address

The same comparison on natural numbers is used at all cuts.
A parameter encodes the first excluded path.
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

abbrev Branch (l : Row → Bool) (s t : {v // l v=true}) := KB s.1 t.1
abbrev Domain (l : Row → Bool) := {i : ℕ // l (pathOf i)=true}
abbrev On (l : Row → Bool) (i j : Domain l) := leftOf i.1 j.1
variable {l : Row → Bool}

def below (l : Row → Bool) (u : ℕ) (s : Row) :=
  l s && decide (kbCompare s (pathOf u)=.lt)

theorem below_iff : below l i xs=true ↔ l xs=true ∧ KB xs (pathOf i) := by
  simp [below,kb_decision]

theorem below_pr (p : Primrec l) : Primrec₂ (fun i j=>below l i (pathOf j)) :=
  Primrec.and.comp (p.comp (Primitive.paths.comp snd))
    (compare_pr.comp (Primitive.paths.comp snd) (Primitive.paths.comp fst))

def numberIso (l : Row → Bool) : On l ≃r Branch l where
  toFun i := ⟨pathOf i.val,i.property⟩
  invFun s := ⟨number s.val,by rw [path_number];exact s.property⟩
  left_inv i := Subtype.ext (number_path _)
  right_inv s := Subtype.ext (path_number _)
  map_rel_iff' := Iff.rfl

def cutIso (s : {v // l v=true}) :
    Branch (below l (number s.val)) ≃r Subrel (Branch l) (Branch l · s) where
  toFun t := ⟨⟨_,(below_iff.mp t.property).1⟩,by
    change KB t.val s.val
    simpa only [path_number] using (below_iff.mp t.property).2⟩
  invFun u := ⟨u.val.val,below_iff.mpr ⟨u.val.property,by rw [path_number];exact u.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem initial [IsWellOrder _ (Branch l)] (t : a<Ordinal.type (Branch l)) :
    ∃ i, l (pathOf i)=true ∧
      ∃ w : IsWellOrder _ (On (below l i)), @Ordinal.type _ (On (below l i)) w=a := by
  let s := Ordinal.enum (Branch l) ⟨a,t⟩
  let e := (numberIso _).trans (cutIso s)
  letI w := e.toRelEmbedding.isWellOrder
  exact ⟨number s.val,by rw [path_number];exact s.property,w,
    e.ordinalType_congr.trans ((Ordinal.type_subrel _ s).trans (Ordinal.typein_enum _ t))⟩

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.below_iff
#print axioms LogicUnity.CrossRepo.BOPath.Literal.below_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.numberIso
#print axioms LogicUnity.CrossRepo.BOPath.Literal.cutIso
#print axioms LogicUnity.CrossRepo.BOPath.Literal.initial
