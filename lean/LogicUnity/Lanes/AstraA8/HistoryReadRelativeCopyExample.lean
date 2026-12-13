import LogicUnity.Lanes.AstraA8.HistoryReadRelativeCopy
import LogicUnity.Lanes.AstraA8.HistoryCleanMatchedDebtExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds.ReadRelativeCopyExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₃ P₄ P₅ P₆ P₇ P₈ P₉)
open CleanMatchedDebtExample (tag)
set_option maxHeartbeats 1000000

def g (x : ℕ) := if x=6 then 7 else x

local macro "syntax_tape" : tactic =>
  `(tactic| exact ⟨valid_iff_syntax.mpr (by decide),by decide⟩)
local macro "add_node" u:term : tactic =>
  `(tactic| exact Real.cons Unbounded.policy $u (by decide)
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) (by syntax_tape))
local macro "keep_node" u:term : tactic =>
  `(tactic| exact Real.extend Unbounded.policy $u
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by syntax_tape))

private theorem paidOther : Unbounded.Real [7,5,4,3] P₉ := by
  have a : Unbounded.Real [] base := ⟨by decide,
    (ranked_iff_acc (valid_iff_syntax.mpr (by decide))).mp ⟨_,.zero (by decide)⟩⟩
  have b : Unbounded.Real [3] P₃ := by add_node a
  have c : Unbounded.Real [4,3] P₄ := by add_node b
  have d : Unbounded.Real [5,4,3] P₅ := by add_node c
  have e : Unbounded.Real [5,4,3] P₆ := by keep_node d
  have f : Unbounded.Real [7,5,4,3] P₇ := by add_node e
  have k : Unbounded.Real [7,5,4,3] P₈ := by keep_node f
  keep_node k

/-- Both old worlds are paid. The ambient sparse placement
takes save 6 to 7, so the literal donor rows are not its image.
Their read-relative coordinates still agree and yield exactly
the same ordinary copied suffix at the actual writes. -/
theorem paid_read_ignores_displaced_internal_save :
    Unbounded.Real [6,5,4,3] P₉ ∧ Unbounded.Real ([6,5,4,3].map g) P₉ ∧
    SparseMove [6,5,4,3] 10 [tag] g ∧
    spanRows P₉ (mapRow g tag)≠(spanRows P₉ tag).map (mapRow g) ∧
    spanRows P₉ (mapRow g tag)=(spanRows P₉ tag).map (mapRow (readPlace tag g)) ∧
    (spanRows P₉ (mapRow g tag)).map (mapRow (act (mapRow g tag)))=
      ((spanRows P₉ tag).map (mapRow (act tag))).map (mapRow g) := by
  have world : Unbounded.Real [6,5,4,3] P₉ := Unbounded.Example.paid.tail.tail.tail
  have F : Ren 9 9 (fun x=>x≠7) g := by
    refine ⟨by decide,le_rfl,?_,?_,?_,?_,?_⟩
    · omega
    · intro x h;unfold g;rw [if_neg (by omega)]
    · omega
    · intro x h;unfold g;rw [if_neg (by omega)];simp
    intro x y _ ny xy
    unfold g
    split_ifs <;> omega
  have m : SparseMove [6,5,4,3] 10 [tag] g :=
    SparseMove.ofRen F (by decide) (by decide) (by unfold OnRows;decide)
  have v : Valid (P₉++[]++[tag]) := valid_iff_syntax.mpr (by decide)
  have t : Valid (P₉++([].map (mapRow g))++[mapRow g tag]) := valid_iff_syntax.mpr (by decide)
  have fx := fits_of_copy v (by decide) (by decide)
  have low := world.read_relative_low_names v (by unfold Clear;decide)
    (by decide) (by decide) (by decide) fx
  have align := read_relative_copy_align (H:=P₉) (K:=P₉) (V:=[]) m.ren v t fx low (by decide)
  exact ⟨world,paidOther,m,by decide,by decide,by simpa only [List.append_nil,List.map_nil] using align⟩

#print axioms paid_read_ignores_displaced_internal_save
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds.ReadRelativeCopyExample
