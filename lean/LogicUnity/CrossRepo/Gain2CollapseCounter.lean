import LogicUnity.CrossRepo.Gain2CollapseMove
import LogicUnity.CrossRepo.Gain2NaturalCounter

/-! The two counterexamples that broke the frame-read designs, read through the collapse
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-COLLAPSE-draft.md`, §3).

* **A-R1036 `unit0_raises`** (`Gain2Natural.Counter`): the same scoped root term `t` and the
  same `unit0` move `t ⟶ u`. Under the collapse reading `V u ≤ V t` (`unit0_cleared`).
  The unit `K = unit j nil` is `ψ_1(0, Ω_1')` with `Ω_1' = ω^Ω_1` the value of
  `j = req 0 nil nil`; its material `node j j = Ω_1' + ω^Ω_1'` is generated from the
  parameter by `+` and `ω^·`, so it lies below the collapse (`unit0_le`).
* **A-R1044 `mark0_AD_fails_rel`**: its configuration realized in the grammar. Frame 0 is
  a unit at the root, frame 1 a unit with list `L1 = node j nil` inside frame 0's marker
  body, and the move is `mark0` inside frame 1's forest. Under the collapse reading the
  material `node nil L1` is `ω^(Ω + ⟦L1⟧)` against the atom `ω^(Ω·2)`, where `Ω` is frame
  1's symbol and `⟦L1⟧ < Ω`; so the move does not raise the value (`mark0_cleared`).
  There are no bottoms, so there is nothing for the argument to raise.

Both are instances of general laws proved for every list (`unit0_le`, `mark0_le`), under
the hypothesis that the prefix value lies below some level. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace LogicUnity.CrossRepo.Gain2Collapse
open Ordinal
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.Lanes.AstraA3 (Zone)

variable (S : CollapseSys)

/-! ### A-R1036's `unit0_raises` term -/

namespace CounterA
open LogicUnity.CrossRepo.Gain2Natural.Counter

/-- The prefix value of `K` is below `Ω_(E1 0 + 1)`. -/
theorem j_lt (E : List ℕ) : val S j E none < S.Om (E.getD 0 0 + 1) := by
  change 0 + ω ^ (sym S E 0 + 0) < _
  rw [zero_add, add_zero]
  exact S.Om_opow _ _ (S.Om_lt_succ _)

theorem K_le (E : List ℕ) : val S K' E none ≤ val S K E none :=
  unit0_le S E none j ⟨_, j_lt S E⟩

theorem b_le (E : List ℕ) : val S b' E none ≤ val S b E none := by
  change val S (Term.nil : Body) E none * ω ^ (ω ^ (val S K' E none)) ≤
    val S (Term.nil : Body) E none * ω ^ (ω ^ (val S K E none))
  gcongr
  all_goals first | exact omega0_pos | exact one_lt_omega0.le | exact K_le S E

theorem T_le : val S T' [] none ≤ val S T [] none := by
  change S.psi _ (val S (Term.mark .nil b') _ none) _ ≤ S.psi _ (val S (Term.mark .nil b) _ none) _
  refine S.psi_mono ?_ le_rfl
  change val S (Term.nil : Forest) _ none + val S b' _ none ≤
    val S (Term.nil : Forest) _ none + val S b _ none
  gcongr
  exact b_le S _

/-- **A-R1036's counterexample is cleared by the collapse reading.** The same scoped term
and the same `unit0` move, with `V u ≤ V t`. -/
theorem unit0_cleared :
    t.Ok DeepRequests.Top 0 ∧ Term.Move [] none t u ∧ V S u ≤ V S t := by
  refine ⟨t_ok, move, ?_⟩
  change 0 + ω ^ (0 + ω ^ (val S T' [] none)) ≤ 0 + ω ^ (0 + ω ^ (val S T [] none))
  gcongr
  all_goals first | exact omega0_pos | exact one_lt_omega0.le | exact T_le S

end CounterA

/-! ### A-R1044's configuration in the grammar -/

namespace CounterB

def j : Items := .req 0 .nil .nil
/-- Frame 1's list `L1 = node j nil` (value `ω^Ω_1 + 1`). -/
def L1 : Items := .node j .nil
/-- Frame 1: a unit over `L1` whose forest is the bare marker. -/
def K : Items := .unit L1 (.mark .nil .nil)
/-- After `mark0` inside frame 1's forest. -/
def K' : Items := .unit L1 (.node .nil (L1.lift 1 1))
def b : Body := .node .nil K
def b' : Body := .node .nil K'
def T : Items := .unit .nil (.mark .nil b)
def T' : Items := .unit .nil (.mark .nil b')
def t : Roots := .node .nil (.node .nil T)
def u : Roots := .node .nil (.node .nil T')

theorem t_ok : t.Ok DeepRequests.Top 0 := by
  simp [t, T, b, K, L1, j, Term.Ok, DeepRequests.Top]

/-- The move is `mark0` inside frame 1's forest. -/
theorem move : Term.Move [] none t u :=
  .node (.node (.unit (.mark (.node (.unit
    (Term.Move.mark0 (gs := [⟨none, .nil⟩]) (F := ⟨none, L1⟩) (own := none) (l := .nil)))))))

theorem L1_lift : L1.lift 1 1 = L1 := rfl

theorem L1_lt (E : List ℕ) : val S L1 E none < S.Om (E.getD 0 0 + 1) := by
  change 0 + ω ^ (sym S E 0 + 0) + ω ^ (0 : O) < _
  rw [zero_add, add_zero, opow_zero]
  have h1 := S.Om_opow _ _ (S.Om_lt_succ (E.getD 0 0))
  exact S.Om_add _ _ _ h1 (lt_of_lt_of_le (S.one_lt_Om _) le_rfl)

theorem K_le (a : ℕ) : val S K' [a] none ≤ val S K [a] none := by
  set I := val S L1 [a] none
  set μ := lvl S [a] none I
  change S.psi μ (val S (Term.node .nil (L1.lift 1 1) : Forest) ([a] ++ [μ + 1]) none) I ≤
    S.psi μ (val S (Term.mark .nil .nil : Forest) ([a] ++ [μ + 1]) none) I
  refine S.psi_mono ?_ le_rfl
  have htop : top S ([a] ++ [μ + 1]) = S.Om (μ + 1) := rfl
  have hE : val S L1 ([a] ++ [μ + 1]) none = I := rfl
  have hk : val S (L1.lift 1 1) ([a] ++ [μ + 1]) none < top S ([a] ++ [μ + 1]) := by
    rw [L1_lift, hE, htop]
    exact lt_Om_lvl S ⟨_, L1_lt S [a]⟩
  exact mark0_le S _ none none .nil _ μ htop hk (fun _ h => by cases h)

theorem b_le (a : ℕ) : val S b' [a] none ≤ val S b [a] none := by
  change val S (Term.nil : Body) [a] none * ω ^ (ω ^ (val S K' [a] none)) ≤
    val S (Term.nil : Body) [a] none * ω ^ (ω ^ (val S K [a] none))
  gcongr
  all_goals first | exact omega0_pos | exact one_lt_omega0.le | exact K_le S a

theorem T_le : val S T' [] none ≤ val S T [] none := by
  change S.psi _ (val S (Term.mark .nil b') _ none) _ ≤ S.psi _ (val S (Term.mark .nil b) _ none) _
  refine S.psi_mono ?_ le_rfl
  change val S (Term.nil : Forest) _ none + val S b' ([] ++ [_]) none ≤
    val S (Term.nil : Forest) _ none + val S b ([] ++ [_]) none
  gcongr
  exact b_le S _

/-- **A-R1044's configuration is cleared by the collapse reading.** The `mark0` move inside
frame 1's forest does not raise the root value. -/
theorem mark0_cleared :
    t.Ok DeepRequests.Top 0 ∧ Term.Move [] none t u ∧ V S u ≤ V S t := by
  refine ⟨t_ok, move, ?_⟩
  change 0 + ω ^ (0 + ω ^ (val S T' [] none)) ≤ 0 + ω ^ (0 + ω ^ (val S T [] none))
  gcongr
  all_goals first | exact omega0_pos | exact one_lt_omega0.le | exact T_le S

end CounterB
end LogicUnity.CrossRepo.Gain2Collapse

#print axioms LogicUnity.CrossRepo.Gain2Collapse.CounterA.unit0_cleared
#print axioms LogicUnity.CrossRepo.Gain2Collapse.CounterB.mark0_cleared
