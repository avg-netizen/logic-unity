import LogicUnity.CrossRepo.BOPathLiteralSegment

/-!
# An exact initial segment for an arbitrary ranked input

No stability or absence of deletion is needed. The location of the
cut is existential. Selecting the path at ordinal position a uses
the well-order theorem for the full literal tree.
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

def tree (P : Pat) (s : Row) := (walk rawStep P s).isSome

theorem tree_pr : Primrec₂ tree := option_isSome.comp Primitive.walks

theorem window_pr : Primrec (fun x : Pat × ℕ × ℕ=>below (tree x.1) x.2.1 (pathOf x.2.2)) :=
  Primrec.and.comp (tree_pr.comp fst (Primitive.paths.comp (snd.comp snd)))
    (compare_pr.comp (Primitive.paths.comp (snd.comp snd))
      (Primitive.paths.comp (fst.comp snd)))

theorem segment (r : HasRankRaw P a) (t : b≤a) :
    ∃ i,tree P (pathOf i)=true ∧
      ∃ w : IsWellOrder _ (On (below (tree P) i)), @Ordinal.type _ (On (below (tree P) i)) w=b := by
  letI w : IsWellOrder _ (Branch (tree P)) := litLT_isWellOrder (raw_calls_accessible r)
  exact initial (l:=tree P) (t.trans_lt (rank_lt_literal_type r))

theorem exact_rank (r : HasRankRaw P a) :
    ∃ i, tree P (pathOf i)=true ∧ Primrec (fun j=>below (tree P) i (pathOf j)) ∧
      PrimrecRel leftOf ∧
      ∃ w : IsWellOrder _ (On (below (tree P) i)), @Ordinal.type _ (On (below (tree P) i)) w=a := by
  obtain ⟨i,t,w⟩ := segment r le_rfl
  exact ⟨i,t,((below_pr (tree_pr.comp (const P) Primrec.id)).comp (const i) Primrec.id),leftOf_pr,w⟩

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.tree_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.window_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.segment
#print axioms LogicUnity.CrossRepo.BOPath.Literal.exact_rank
