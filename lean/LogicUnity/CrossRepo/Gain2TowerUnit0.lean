import LogicUnity.CrossRepo.Gain2BodyForest

/-! A-R1036's `unit0` counterexample read in A-R1028's changed-base semantics
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-TOWER-draft.md`, §2).

`Gain2NaturalCounter.unit0_raises` gives a scoped root move `t ⟶ u` (by `unit0`,
`K = unit j nil ⟶ node j j`, `j = req 0 nil nil`) that raises the single-base value. The
term uses only constructors of A-R1028's model grammar `Tm` (root nodes are Items nodes
there). In the changed-base semantics `Gain2BodyForest.sem`, where a unit hands the
**whole numeral family** of its list to its forest, the same move is exact **for every
atom family**, at every base, frame depth and owner form, hence also for every tower
atom family that is a function of the base alone.

So the `unit0` failure is specific to semantics in which a unit evaluates its list to an
ordinal before applying the forest; it does not transfer to any semantics of the
A-R1028 shape. -/
namespace LogicUnity.CrossRepo.Gain2TowerUnit0
open LogicUnity.CrossRepo.Gain2Body hiding rep rep_succ Lim val val_nil val_leaf val_lim
open LogicUnity.CrossRepo.Gain2BodyForest

/-- A-R1036's terms, transcribed into `Tm`. -/
def j : Tm .it := .req 0 .nil .nil
def K : Tm .it := .unit j .nil
def K' : Tm .it := .node j j
def b : Tm .bd := .node .nil K
def b' : Tm .bd := .node .nil K'
def T : Tm .it := .unit .nil (.mark .nil b)
def T' : Tm .it := .unit .nil (.mark .nil b')
def t : Tm .it := .node .nil (.node .nil T)
def u : Tm .it := .node .nil (.node .nil T')

/-- The moved subterm: equal denotations, at every base, depth, owner and atom family. -/
theorem sem_K (Atm : AtomFam) (n : ℕ) (X : Type 1) (S : Base X) :
    sem Atm K n none X S = sem Atm K' n none X S := rfl

/-- **The whole terms have equal denotations** (every atom family, base and depth). -/
theorem sem_t (Atm : AtomFam) (n : ℕ) (own : Option ℕ) (X : Type 1) (S : Base X) :
    sem Atm t n own X S = sem Atm u n own X S := rfl

/-- **`unit0_raises`'s move is exact at the root** for every atom family. -/
theorem val_t (Atm : AtomFam) : val Atm t = val Atm u := rfl

end LogicUnity.CrossRepo.Gain2TowerUnit0

#print axioms LogicUnity.CrossRepo.Gain2TowerUnit0.sem_t
#print axioms LogicUnity.CrossRepo.Gain2TowerUnit0.val_t
