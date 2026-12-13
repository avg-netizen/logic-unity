import LogicUnity.Lanes.AstraA8.HistoryUnboundedWide

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded.Example
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient

def P₃ := base++[nodeRow 0 3]
def P₄ := P₃++[nodeRow 0 4]
def P₅ := P₄++[nodeRow 3 5]
def P₆ := P₅++[nodeRow 4 6]
def P₇ := P₆++[nodeRow 0 7]
def P₈ := P₇++[nodeRow 0 8]
def P₉ := P₈++[nodeRow 0 9]
def tag : R := ([3,4,5,7,8,9,10,11],4)

local macro "syntax_tape" : tactic =>
  `(tactic| exact ⟨valid_iff_syntax.mpr (by decide),by decide⟩)

local macro "add_node" u:term : tactic =>
  `(tactic| exact Worlds.Real.cons policy $u (by decide)
    (simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) (by syntax_tape))

theorem paid : Real [9,8,7,6,5,4,3] P₉ := by
  have u₀ : Real [] base := ⟨by decide,(ranked_iff_acc (valid_iff_syntax.mpr (by decide))).mp
    ⟨_,.zero (by decide)⟩⟩
  have u₁ : Real [3] P₃ := by add_node u₀
  have u₂ : Real [4,3] P₄ := by add_node u₁
  have u₃ : Real [5,4,3] P₅ := by add_node u₂
  have u₄ : Real [6,5,4,3] P₆ := by add_node u₃
  have u₅ : Real [7,6,5,4,3] P₇ := by add_node u₄
  have u₆ : Real [8,7,6,5,4,3] P₈ := by add_node u₅
  add_node u₆

theorem two_fresh :
    Real [5,4,3] P₉ ∧ Tape (P₉++[tag]) ∧ Saved [5,4,3] tag ∧ Horizon [5,4,3] tag ∧
    Raw.case (P₉++[tag])=.M ∧
    (∀ x, (∃ t∈spanRows P₉ tag, src t∈Wide.inputs tag ∧
      cutLo tag<act tag (src t) ∧ act tag (src t)=x) ↔ x=8 ∨ x=9) ∧
    Ranked (P₉++[tag]) := by
  have s : Tape P₉ := by syntax_tape
  have t : Tape (P₉++[tag]) := by syntax_tape
  have fit := fits_of_copy t.1 (by decide) (by decide)
  refine ⟨paid.tail.tail.tail.tail,t,by unfold Saved;decide,by unfold Horizon;decide,
    by decide,?_,(wide paid s t.1 (by decide) fit (by unfold Simple;decide) (by decide)).1⟩
  intro x
  have e : spanRows P₉ tag=[nodeRow 3 5,nodeRow 4 6] := by decide
  rw [e]
  constructor
  · rintro ⟨t,m,_,_,eq⟩
    rcases (by simpa using m : t=nodeRow 3 5 ∨ t=nodeRow 4 6) with rfl|rfl
    · exact .inl eq.symm
    exact .inr eq.symm
  rintro (rfl|rfl)
  · exact ⟨nodeRow 3 5,by simp,by decide,by decide,by decide⟩
  exact ⟨nodeRow 4 6,by simp,by decide,by decide,by decide⟩

#print axioms paid
#print axioms two_fresh
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded.Example
