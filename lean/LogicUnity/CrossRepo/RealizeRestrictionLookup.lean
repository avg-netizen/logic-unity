import LogicUnity.CrossRepo.RealizeRestrictionTable

/-!
# Finite lookup for every inherited action

The checked interface returns a finite prefix and a translation length.
The outer option records whether the supplied level sufficed. A missing
entry inside the prefix means the image genuinely leaves the orbit.
-/

namespace LogicUnity.CrossRepo.RealizeRestriction

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    (C : ComposeLaws E) (j : E.A) {a b : Code} {i k n m p : ℕ}

local notation "κ" => kappa E j

def entry (n : ℕ) (w : Code) (i : ℕ) : Option ℕ :=
  if i < cutoff w then
    (List.range (bound w)).find? fun k => read n (atOrbit w i) == read n (uL k)
  else some (i + weight w)

def holes (n : ℕ) (w : Code) : List ℕ :=
  (List.range (cutoff w)).filter fun i => (entry n w i).isNone

structure Record where
  early : List (Option ℕ)
  step : ℕ
  deriving DecidableEq, Repr

def record (n : ℕ) (w : Code) : Record :=
  ⟨(List.range (cutoff w)).map (entry n w),weight w⟩

def Record.atSlot (r : Record) (i : ℕ) := r.early.getD i (some (i+r.step))

def check (n : ℕ) (w : Code) : Option Record :=
  if accepts n w then some (record n w) else none

theorem at_slot (n : ℕ) (w : Code) (i : ℕ) : (record n w).atSlot i = entry n w i := by
  unfold Record.atSlot record
  dsimp only
  by_cases l : i < cutoff w
  · rw [List.getD_eq_getElem _ _ (by simpa using l),List.getElem_map,List.getElem_range]
  rw [List.getD_eq_default _ _ (by simpa using le_of_not_gt l),entry,if_neg l]

variable {C} (L : Laver E C)
include L

theorem entry_eq (c : accepts n a = true) (i k : ℕ) :
    entry n a i = some k ↔ E.act (eval C j a) (κ i) = κ k := by
  by_cases t : i < cutoff a
  · have valid {q : ℕ} (v : entry n a i = some q) : E.act (eval C j a) (κ i) = κ q := by
      rw [entry,if_pos t] at v
      have z := List.find?_some v
      exact (finite_orbit j L c t (List.mem_range.mp (List.mem_of_find?_eq_some v))).mp
        (beq_iff_eq.mp z)
    refine ⟨valid,fun e => ?_⟩
    have b : k < bound a := (kappa_strictMono E j).lt_iff_lt.mp
      (e.symm.trans_lt (short C j a t))
    cases r : entry n a i with
    | none =>
      rw [entry,if_pos t,List.find?_eq_none] at r
      exact (r k (List.mem_range.mpr b) (beq_iff_eq.mpr ((finite_orbit j L c t b).mpr e))).elim
    | some q =>
      exact congrArg some ((kappa_strictMono E j).injective ((valid r).symm.trans e))
  rw [entry,if_neg t,exact_tail C j _ (le_of_not_gt t),Option.some.injEq,
    (kappa_strictMono E j).injective.eq_iff]

theorem checked {r : Record} (q : check n a = some r) (i k : ℕ) :
    r.atSlot i = some k ↔ E.act (eval C j a) (κ i) = κ k := by
  unfold check at q
  split at q
  · rename_i c
    cases q
    rw [at_slot]
    exact entry_eq j L c i k
  contradiction

theorem none_iff (c : accepts n a = true) (i : ℕ) :
    entry n a i = none ↔ ¬Hit E j (eval C j a) i := by
  rw [←not_iff_not,not_not]
  change entry n a i ≠ none ↔ _
  rw [Option.ne_none_iff_exists']
  exact exists_congr fun k => (entry_eq j L c i k).trans eq_comm

theorem mem_holes (c : accepts n a = true) (i : ℕ) :
    i ∈ holes n a ↔ ¬Hit E j (eval C j a) i := by
  simp only [holes,List.mem_filter,List.mem_range,Option.isNone_iff_eq_none,none_iff j L c]
  exact ⟨And.right,fun h => ⟨lt_of_not_ge (fun l => h (tail_hit C j _ l)),h⟩⟩

omit L in
theorem available (H : Leveled) (w : Code) : ∃ n, accepts n w = true := by
  obtain ⟨n,h⟩ := H (uL (bound w))
  exact ⟨n,bne_iff_ne.mpr (laver_val_ne_zero.mp h)⟩

def level (H : Leveled) (w : Code) := Nat.find (available H w)

omit L in
theorem sufficient (H : Leveled) (w : Code) : accepts (level H w) w = true :=
  Nat.find_spec (available H w)

omit L in
theorem solution (H : Leveled) (w : Code) :
    check (level H w) w = some (record (level H w) w) := by
  rw [check,if_pos (sufficient H w)]

theorem read_entry (H : Leveled) (w : Code) (i k : ℕ) :
    (record (level H w) w).atSlot i = some k ↔ E.act (eval C j w) (κ i) = κ k :=
  checked j L (solution H w) i k

end LogicUnity.CrossRepo.RealizeRestriction

#print axioms LogicUnity.CrossRepo.RealizeRestriction.at_slot
#print axioms LogicUnity.CrossRepo.RealizeRestriction.entry_eq
#print axioms LogicUnity.CrossRepo.RealizeRestriction.checked
#print axioms LogicUnity.CrossRepo.RealizeRestriction.none_iff
#print axioms LogicUnity.CrossRepo.RealizeRestriction.mem_holes
#print axioms LogicUnity.CrossRepo.RealizeRestriction.available
#print axioms LogicUnity.CrossRepo.RealizeRestriction.sufficient
#print axioms LogicUnity.CrossRepo.RealizeRestriction.solution
#print axioms LogicUnity.CrossRepo.RealizeRestriction.read_entry
