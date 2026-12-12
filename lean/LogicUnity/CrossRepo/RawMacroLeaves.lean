import LogicUnity.CrossRepo.RawOrdinalCover
import Mathlib.Logic.Relation

/-! Collapse a well-founded macro grammar to all of its
unclassified bare exits. Each rule must be an exact
rank-existence equivalence, not just a rank lower bound. -/
namespace LogicUnity.CrossRepo.RawMacroLeaves

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open Relation

def Ranked (P : Pat) : Prop := ∃ α, HasRankRaw P α

universe u v

structure Grammar (S : Type u) where
  code : S → Pat
  budget : S → Ordinal.{v}
  exit : S → Option Pat
  next : S → S → Prop
  lower : ∀ {s t},next t s → budget t<budget s
  noNext : ∀ {s p},exit s=some p → ∀ t,¬next t s
  atExit : ∀ {s p},exit s=some p → (Ranked (code s) ↔ Ranked p)
  atBranch : ∀ {s},exit s=none → (Ranked (code s) ↔ ∀ t,next t s → Ranked (code t))

theorem Grammar.rank_child {S : Type u} (G : Grammar.{u,v} S) {s t : S}
    (step : G.next t s) (rank : Ranked (G.code s)) : Ranked (G.code t) := by
  cases ex : G.exit s with
  | some p => exact False.elim (G.noNext ex t step)
  | none => exact (G.atBranch ex).mp rank t step

theorem Grammar.rank_ancestor {S : Type u} (G : Grammar.{u,v} S) {s t : S}
    (path : ReflTransGen G.next t s) (rank : Ranked (G.code s)) : Ranked (G.code t) := by
  induction path with
  | refl => exact rank
  | tail _ step ih => exact ih (G.rank_child step rank)

theorem Grammar.rank_iff_all_exits {S : Type u} (G : Grammar.{u,v} S) (s : S) :
    Ranked (G.code s) ↔
      ∀ t p,ReflTransGen G.next t s → G.exit t=some p → Ranked p := by
  constructor
  · intro rank t p path ex
    exact (G.atExit ex).mp (G.rank_ancestor path rank)
  · have wf : WellFounded (fun t s : S=>G.budget t<G.budget s) :=
      InvImage.wf G.budget Ordinal.lt_wf
    induction s using wf.induction with
    | h s ih =>
      intro all
      cases ex : G.exit s with
      | some p => exact (G.atExit ex).mpr (all s p .refl ex)
      | none =>
        apply (G.atBranch ex).mpr
        intro t step
        apply ih t (G.lower step)
        intro u p path exu
        exact all u p (.tail path step) exu

end LogicUnity.CrossRepo.RawMacroLeaves

#print axioms LogicUnity.CrossRepo.RawMacroLeaves.Grammar.rank_iff_all_exits
