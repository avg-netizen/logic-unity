import LogicUnity.CrossRepo.BOPathLiteralSegment

/-!
# A primitive recursive order on all natural numbers

Keep the accepted codes in the second block. All other inputs form
an initial copy of the natural numbers, ordered numerically.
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

def marked (l : Row → Bool) (i : ℕ) :=
  i.unpair.2=1 ∧ l (pathOf i.unpair.1)=true

instance (l : Row → Bool) : DecidablePred (marked l) :=
  fun _=>instDecidableAnd

abbrev Early (l : Row → Bool) := {i // ¬marked l i}

def move (i : ℕ) := Nat.pair i 1

def splitAt (l : Row → Bool) (i : ℕ) : Early l ⊕ Domain l :=
  if e : marked l i then Sum.inr ⟨_,e.2⟩ else Sum.inl ⟨_,e⟩

def combine (l : Row → Bool) : Early l ⊕ Domain l → ℕ
  | Sum.inl i => i.1
  | Sum.inr j => move j.1

theorem move_marked (j : Domain l) : marked l (move j) := by
  simp only [marked,move,Nat.unpair_pair,true_and]
  exact j.property

def partition (l : Row → Bool) : ℕ ≃ Early l ⊕ Domain l where
  toFun := splitAt l
  invFun := combine l
  left_inv i := by
    unfold splitAt
    split
    · rename_i e
      change Nat.pair i.unpair.1 1 = i
      rw [← e.1,Nat.pair_unpair]
    · rfl
  right_inv := by
    rintro (i|j)
    · simp only [combine,splitAt,dif_neg i.property]
    · simp only [combine,splitAt,dif_pos (move_marked j)]
      congr 1
      exact Subtype.ext (by simp [move])

def before (l : Row → Bool) (i j : ℕ) : Prop :=
  (¬marked l i ∧ (marked l j ∨ i<j)) ∨
    (marked l i ∧ marked l j ∧ leftOf i.unpair.1 j.unpair.1)

theorem marked_pr (p : Primrec (fun j=>l (pathOf j))) : PrimrecPred (marked l) :=
  (Primrec.eq.comp (snd.comp unpair) (const 1)).and
    (Primrec.eq.comp (p.comp (fst.comp unpair)) (const true))

theorem before_pr (p : Primrec (fun j=>l (pathOf j))) : PrimrecRel (before l) := by
  have a := (marked_pr p).comp (fst (α:=ℕ) (β:=ℕ))
  have b := (marked_pr p).comp (snd (α:=ℕ) (β:=ℕ))
  exact (a.not.and (b.or nat_lt)).or (a.and (b.and (leftOf_pr.comp
    (fst.comp (unpair.comp fst)) (fst.comp (unpair.comp snd)))))

def blocks (l : Row → Bool) : before l ≃r Sum.Lex ((·<·) : Early l → Early l → Prop) (On l) where
  toEquiv := partition l
  map_rel_iff' := by
    intro i j
    change Sum.Lex _ _ (splitAt l i) (splitAt l j) ↔ before l i j
    by_cases a : marked l i <;> by_cases b : marked l j <;>
      simp only [splitAt,dif_pos,dif_neg,a,b,before,Sum.lex_inl_inl,Sum.lex_inr_inr,
        Sum.lex_inr_inl,Sum.Lex.sep,not_true_eq_false,not_false_eq_true,
        false_and,true_and,false_or,or_false,true_or]
    rfl

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.partition
#print axioms LogicUnity.CrossRepo.BOPath.Literal.marked_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.before_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.blocks
