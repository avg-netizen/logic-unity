import LogicUnity.Lanes.AstraA5.Translation

/-! An ordinary leaf *inside* K duplicates the K and its remaining body.
The lexical triple and parent outside the block are retained across every shift. -/
namespace LogicUnity.Lanes.AstraA5

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3

/-- The K starts at 7 and reads unit (3,4,5) under marker 6. The supplied row
word describes its children, so references bound inside it also shift. -/
def copyLayout (w : Word) : Layout :=
  (Word.headed .copy w).layout (by change 0 < 1+w.size; omega) ⟨6,5,4,3⟩ 7
    (by decide) (by decide : 6<7 ∧ 5<7 ∧ 4<7 ∧ 3<7)

def insideCopy (e : ℕ) : Pat := CopyChild.before ++ (copyLayout (ordinaryBody e).word).atRow 7

/-- No shape hypothesis on the truncated descendant word is needed for E. -/
theorem E_inside_word (w : Word) (m : ℕ) :
    E ((CopyChild.before ++ (copyLayout w).atRow 7) ++ [nodeRow 7 (8+w.size)]) m =
    some (CopyChild.before ++ (copyLayout w).blocks 7 (2^m)) :=
  (copyLayout w).E_leaf rfl le_rfl (by decide) _ _

theorem inside_succ (e : ℕ) :
    insideCopy (e+1) = insideCopy e ++ [nodeRow 7 (8+(ordinaryBody e).word.size)] := by
  have h : ordinaryBody (e+1) = .node (ordinaryBody e) .nil := Term.rep_succ ..
  simp [insideCopy,copyLayout,Word.layout,Word.headed,Word.join,h,Term.word,
    Tag.row,Tag.down,Word.empty,List.append_assoc]

theorem E_inside_copy (e m : ℕ) :
    E (insideCopy (e+1)) m =
    some (CopyChild.before ++ (copyLayout (ordinaryBody e).word).blocks 7 (2^m)) := by
  rw [inside_succ]; exact E_inside_word _ _

theorem inside_one : insideCopy 1 = copyWithChild := by decide

theorem inside_one_prefix (e : ℕ) : copyWithChild <+: insideCopy (e+1) := by
  induction e with
  | zero => rw [inside_one]
  | succ e ih =>
    rw [inside_succ (e+1)]
    exact ih.trans (List.prefix_append ..)

/-- Every nonempty list of leaf children inside K already has Q′ as a stable
prefix. This lower bound needs no general rank-existence hypothesis on the grammar. -/
theorem inside_lower (e : ℕ) {α : O} (h : HasRankRaw (insideCopy (e+1)) α) : candidate ≤ α := by
  obtain ⟨β,hle,hr⟩ := rank_prefix (P := copyWithChild) (stable_of_local (by decide))
    (by decide) h (inside_one_prefix e)
  exact (hasRankRaw_unique raw_Qprime hr) ▸ hle

end LogicUnity.Lanes.AstraA5

#print axioms LogicUnity.Lanes.AstraA5.E_inside_word
#print axioms LogicUnity.Lanes.AstraA5.E_inside_copy
#print axioms LogicUnity.Lanes.AstraA5.inside_lower
