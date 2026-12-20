import LogicUnity.CrossRepo.BOPathElimination
import LogicUnity.CrossRepo.BOPathCeiling

/-!
# An effective cut-elimination height at the actual BO root

The exact new height need not be computed. For two inputs whose first
calls are at most m, use the single raw call m+3 and normalize it.
The output is independent of the formula, sequent and proof tree.
-/

namespace LogicUnity.CrossRepo.BOPath.Notation
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open Alexander313.Carlson (coreBound)
open HeightWilkenTrace (rank_coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


open CarlsonRankedBetaCalculus

theorem raise {S : Type*} {C : RuleSystem S} {s : S} {c d : Code}
    (l : c ≤ d) (h : Derivable (onCodes C) (s,c)) :
    Derivable (onCodes C) (s,d) := by
  obtain ⟨P,t,r⟩ := ranked_step.mp h
  refine ranked_step.mpr ⟨P,t,fun p u => ?_⟩
  obtain ⟨e,v,w⟩ := r p u
  exact ⟨e,v.trans_le l,w⟩

theorem effective_cut_free {Γ : Sequent} {c d : Code} (h : proves d.val Γ c) :
    Derivable (onCodes (CInf ∅)) (Γ,c.ceiling d) := by
  obtain ⟨e,⟨t,k⟩,_⟩ := cut_free h
  exact raise ((e.le _).mpr (t.trans_le (c.ceiling_bound d).le)) k

theorem uniform_cut_free {Γ : Sequent} {c d : Code} (h : proves d.val Γ c)
    (u : c.firstIndex ≤ m) (v : d.firstIndex ≤ m) :
    Derivable (onCodes (CInf ∅)) (Γ,Code.atStep (m+3)) := by
  obtain ⟨e,⟨t,k⟩,_⟩ := cut_free h
  apply raise _ k
  rw [Code.le,Code.atStep_val,t]
  exact ((Bounds.std_closed (d.inside v) (c.inside u)).trans (window_gain m)).le

/-- Partial on arbitrary numbers, total on two accepted inputs. -/
def eliminateAt (i j : ℕ) : Option ℕ :=
  if h : valid i = true then
    if t : valid j = true then
      some ((Code.mk i h).ceiling ⟨j,t⟩).num
    else none
  else none

theorem accepts {i j : ℕ} : (eliminateAt i j).isSome = true ↔
    valid i = true ∧ valid j = true := by
  unfold eliminateAt
  split <;> simp_all

theorem transferred (c d : Code) :
    eliminateAt c.num d.num = some (c.ceiling d).num ∧
    valid (c.ceiling d).num = true ∧
    (c.ceiling d).num ≤ number [max c.firstIndex d.firstIndex + 3] ∧
    ∀ Γ : Sequent, proves d.val Γ c →
      Derivable (onCodes (CInf ∅)) (Γ,c.ceiling d) := by
  refine ⟨?_,(c.ceiling d).ok,Code.atStep_le _,fun _ h => effective_cut_free h⟩
  rw [eliminateAt,dif_pos c.ok,dif_pos d.ok]


end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.raise
#print axioms LogicUnity.CrossRepo.BOPath.Notation.effective_cut_free
#print axioms LogicUnity.CrossRepo.BOPath.Notation.uniform_cut_free
#print axioms LogicUnity.CrossRepo.BOPath.Notation.accepts
#print axioms LogicUnity.CrossRepo.BOPath.Notation.transferred
