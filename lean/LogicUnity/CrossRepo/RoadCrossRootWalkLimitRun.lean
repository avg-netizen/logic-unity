import LogicUnity.CrossRepo.RoadCrossRootWalkLimit
import LogicUnity.CrossRepo.RoadCrossRootWalkExec

/-!
# CROSS-ROOT: the limit clause executed

`sameGR P fuel`, evaluated by the kernel on raw limit tapes that are no composite inputs.

* **`missed_exec`**: on `missed epsStep` (41 rows), fuel 29, the clause returns `(0,twinWalk)`,
  the name that round 1 found for the chain twin. `missed_from_tape`: it denotes the rank
  of `missed epsStep`.
* `ss_exec`: the closing row over two steps on the same base (57 rows): the same name.
  `cap_exec`: the closing row over the closed step (42 rows): fuel 124, 30 steps.
  `letterBase_exec`: the closing row over one step on the base `letterSrc`, which is outside
  every finite window (62 rows): fuel 35, 35 steps.
* `limit_order`: the order of the four ranks involved, from executed comparisons.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- The closing row over the word `e` in the first inscribed step, over the rows of the Mixed
term `M`. -/
def closeOver (M : Mixed) (e : SegE Unit) : Pat :=
  stem ++ closeAt (M.rows epsStep) (e.den (fun _ => gStep .seed .seed) (slot (M.rows epsStep)))

theorem missed_eq : missed epsStep = closeOver first (.atom ()) := by
  decide +kernel

def capWalk : List Step :=
  [.call 0,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 32,
    .call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 33,.call 0,.call 1,.cut 34,
    .call 0,.cut 34,.call 0,.cut 34,.call 0,.cut 34,.call 0,.cut 34]

def letterBaseWalk : List Step :=
  [.call 0,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 27,.call 0,.cut 32,
    .call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 32,.call 0,.cut 37,.call 0,.cut 37,.call 0,
    .cut 37,.call 0,.cut 54,.call 0,.call 0,.call 0,.cut 54,.call 0,.cut 54,.call 0,.cut 54,
    .call 0,.cut 54]

/-- **The tape `transFirst` misses, from the raw tape.** -/
theorem missed_exec : sameGR (missed epsStep) 29 = some (0,twinWalk) := by
  decide +kernel

theorem missed_low : sameGR (missed epsStep) 28 = none := by
  decide +kernel

/-- The closing row over two steps: the same ordinal, the same name. -/
theorem ss_exec : sameGR (closeOver first (.cat (.atom ()) (.atom ()))) 29 = some (0,twinWalk) := by
  decide +kernel

/-- The closing row over the closed step. The fuel is that of the scan over small codes for
the block of rank `ω^2` (code 123). -/
theorem cap_exec : sameGR (closeOver first (.cap (.atom ()))) 124 = some (0,capWalk) := by
  decide +kernel

/-- A base outside every finite window. -/
theorem letterBase_exec : sameGR (closeOver letterSrc (.atom ())) 35 = some (0,letterBaseWalk) := by
  decide +kernel

/-- An executed result of the clause on a tape of its class denotes the rank of the tape. -/
theorem same_denotes {M : Mixed} {e : SegE Unit} {s : Cnf} (lg : M.legal)
    (fm : Mixed.Normal.form M = .move 0 (Mixed.Normal.form Src.seed.term)
      (Mixed.Normal.form Src.seed.term) s) {fuel : ℕ} {i : CutAddr}
    (k : sameGR (closeOver M e) fuel = some i) :
    ∃ x, HasRankRaw (closeOver M e) x ∧ denotesC epsStep i x := by
  obtain ⟨x,tg,_⟩ := sameG_names (sameG_mixed (p:=.seed) (q:=.seed) e rfl rfl lg fm)
  exact ⟨x,tg.2.1,sameGR_safe tg k⟩

/-- **`missed epsStep` translated from the tape alone.** -/
theorem missed_from_tape : ∃ x, HasRankRaw (missed epsStep) x ∧ denotesC epsStep (0,twinWalk) x := by
  have k := missed_exec
  rw [missed_eq] at k ⊢
  exact same_denotes (s:=[]) first_legal rfl k

theorem cap_from_tape : ∃ x, HasRankRaw (closeOver first (.cap (.atom ()))) x ∧
    denotesC epsStep (0,capWalk) x :=
  same_denotes (s:=[]) first_legal rfl cap_exec

theorem letterBase_from_tape : ∃ x, HasRankRaw (closeOver letterSrc (.atom ())) x ∧
    denotesC epsStep (0,letterBaseWalk) x :=
  same_denotes (s:=[(some .seed,0)]) letterSrc_legal rfl letterBase_exec

/-! ## Executed comparisons -/

theorem move_lt_twin : cmpCut epsStep (0,moveWalk) (0,twinWalk) = .lt := by
  decide +kernel

theorem twin_lt_cap : cmpCut epsStep (0,twinWalk) (0,capWalk) = .lt := by
  decide +kernel

theorem cap_lt_letter : cmpCut epsStep (0,capWalk) (0,letterWalk) = .lt := by
  decide +kernel

theorem letter_lt_letterBase : cmpCut epsStep (0,letterWalk) (0,letterBaseWalk) = .lt := by
  decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.missed_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.missed_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.missed_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.ss_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cap_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.letterBase_exec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.same_denotes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.missed_from_tape
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cap_from_tape
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.letterBase_from_tape
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.move_lt_twin
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.twin_lt_cap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cap_lt_letter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.letter_lt_letterBase
