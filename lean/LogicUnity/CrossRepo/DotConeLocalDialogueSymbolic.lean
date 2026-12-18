
import LogicUnity.CrossRepo.DotConeLocalDialogueCopy

/-! A symbolic control retains the choice of owner until each successive
copy head is applied. The existing S/D semantics is recovered on the
sublanguage without owner queries. -/
namespace LogicUnity.CrossRepo.DotConeLocalDialogue
open DotConeForest (Term Items)
open O10Gain2 (S D dy request)
open O15Gain2 (U C)
open DotConeDialogueDirect (copyDialog nuOK copyLocalZero Thick)

inductive ScopedControl
  | z
  | s (t : ScopedControl)
  | lim (f : ℕ→ScopedControl)
  | askS (f : S→ScopedControl)
  | askOwner (r : ℕ) (f : D→ScopedControl)

def embedD : D → ScopedControl
  | .z => .z
  | .s t => .s (embedD t)
  | .lim f => .lim fun n => embedD (f n)
  | .ask f => .askS fun x => embedD (f x)
termination_by structural t => t

def readCopy (env : List D) (c : C) : ScopedControl → C
  | .z => O15Gain2.nu c
  | .s t => fun u v => .lim fun n =>
    dy (fun b => readCopy env b t) c n u v
  | .lim f => fun u v => .lim fun n => readCopy env c (f n) u v
  | .askS f => fun u v => .ask fun s => readCopy env c (f s) u v
  | .askOwner r f => fun u v => readCopy env c (f ((env++[v]).getD r .z)) u v
termination_by structural t => t

theorem read_embed (env : List D) (c : C) (d : D) :
    readCopy env c (embedD d)=copyDialog c d := by
  induction d generalizing c with
  | z => rfl
  | s d ih => simp [embedD,readCopy,copyDialog,ih]
  | lim f ih => simp [embedD,readCopy,copyDialog,ih]
  | ask f ih => simp [embedD,readCopy,copyDialog,ih]

def ownerControl : ScopedControl := .askOwner 0 fun v => embedD (request .z v)

theorem ownerControl_exact (c : C) : readCopy [] c ownerControl = copyLocalZero c := by
  funext u v
  change readCopy [] c (embedD (request .z v)) u v = _
  rw [read_embed]; rfl

theorem positiveControl_exact (c : C) : readCopy [] c (.s ownerControl)=dynamicLocal c := by
  unfold dynamicLocal
  rw [readCopy]
  simp only [ownerControl_exact]

theorem control_replay {b c} (h : DotConeDialogueDirect.BA b c) :
    DotConeDialogueDirect.BA (.copy b (.node (.req 1 .nil .nil) .nil))
      (readCopy [] c (.s ownerControl)) := by
  rw [positiveControl_exact]
  exact copyLocalPositive h

#print axioms read_embed
#print axioms control_replay


private def pick (n : ℕ) : S :=
  match n with
  | 0 => .z
  | 1 => .s .z
  | 2 => .s (.s .z)
  | _ => .lim fun k => if k=0 then .z else .s .z

/-! A finite constructor observation along a fixed choice of limit branches
and S probes. No ordinals are assigned in this test. -/
def probe (fuel j : ℕ) (t : D) : ℕ :=
  match fuel with
  | 0 => 0
  | n+1 => match t with
    | .z => 1
    | .s r => 2+5*probe n (j/7+31*j) r
    | .lim f => 3+5*probe n (j/7+31*j) (f (j%3))
    | .ask f => 4+5*probe n (j/7+31*j) (f (pick (j%4)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem exact_tree_ne_frozen :
    dynamicLocal O15Gain2.mu O15Gain2.seed .z ≠
      frozenLocal O15Gain2.mu O15Gain2.seed .z := by
  intro e
  have witness :
      probe 26 391 (dynamicLocal O15Gain2.mu O15Gain2.seed .z) ≠
        probe 26 391 (frozenLocal O15Gain2.mu O15Gain2.seed .z) := by decide
  exact witness (congrArg (probe 26 391) e)

/-- The contrast uses actual represented fixtures, not arbitrary functions
unrelated to Qi. Still, tree inequality is not ordinal rank inequality. -/
theorem realized_not_frozen :
    DotConeDialogueDirect.BA (.copy .nil (.node (.req 1 .nil .nil) .nil))
        (dynamicLocal O15Gain2.mu) ∧
    DotConeDialogueDirect.WA .nil O15Gain2.seed ∧ Thick .nil .z ∧
    dynamicLocal O15Gain2.mu O15Gain2.seed .z ≠
      frozenLocal O15Gain2.mu O15Gain2.seed .z :=
  ⟨copyLocalPositive DotConeDialogueDirect.muOK,DotConeDialogueDirect.seedOK,.nil,exact_tree_ne_frozen⟩

#print axioms exact_tree_ne_frozen
#print axioms realized_not_frozen

end LogicUnity.CrossRepo.DotConeLocalDialogue
