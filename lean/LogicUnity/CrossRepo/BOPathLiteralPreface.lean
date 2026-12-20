import LogicUnity.CrossRepo.BOPathLiteralPrefix

/-!
# Prefixing ω preserves and reflects well-foundedness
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

variable {l : Row → Bool}

def supply (l : Row → Bool) (n : ℕ) : Early l :=
  ⟨Nat.pair n 0,by simp [marked]⟩

theorem earlyType (l : Row → Bool) : typeLT (Early l) = ω := by
  apply le_antisymm
  · rw [←Ordinal.type_nat_lt]
    exact Ordinal.type_set_le {n | ¬marked l n}
  · rw [←Ordinal.type_nat_lt]
    refine (RelEmbedding.ofMonotone (r:=(·<·)) (s:=(·<·)) (supply l) ?_).ordinal_type_le
    intro i j h
    change Nat.pair i 0<Nat.pair j 0
    simp only [Nat.pair,Nat.not_lt_zero,ite_false]
    nlinarith

theorem prefaced [IsWellOrder _ (On l)] :
    ∃ w : IsWellOrder ℕ (before l), @Ordinal.type _ _ w=ω+Ordinal.type (On l) := by
  letI w := (blocks l).toRelEmbedding.isWellOrder
  refine ⟨w,(blocks l).ordinalType_congr.trans ?_⟩
  rw [Ordinal.type_sum_lex]
  exact congrArg (·+Ordinal.type (On l)) (earlyType _)

def late (l : Row → Bool) : On l ↪r before l where
  toFun j := move j.val
  inj' := by
    intro i j h
    exact Subtype.ext (by simpa [move] using congrArg (fun n=>n.unpair.1) h)
  map_rel_iff' := by
    intro i j
    change before l (move i.val) (move j.val) ↔ On l i j
    simp only [before,move_marked i,move_marked j,not_true_eq_false,false_and,false_or,true_and]
    simp only [move,Nat.unpair_pair,On]

theorem unpreface : WellFounded (before l) → WellFounded (On l) :=
  (late l).wellFounded

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.earlyType
#print axioms LogicUnity.CrossRepo.BOPath.Literal.prefaced
#print axioms LogicUnity.CrossRepo.BOPath.Literal.late
#print axioms LogicUnity.CrossRepo.BOPath.Literal.unpreface
