import LogicUnity.CrossRepo.RealizeTapeCostRecord

/-!
# Searching a finite pool for the global minimum descent key

The cutoff restricts only the last index. A single witness below it
certifies that no chart at a larger height can improve the result.
-/

namespace LogicUnity.CrossRepo.RealizeTapeCost
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed RawCallOrder
open Proofs.III25 AppDyadicCritical AppFiniteCriticalAction AppFiniteSourceSupply
open AppFiniteLimitTransport AppSingleLevelPathBudget RealizeFiniteOrbits
open RealizeAdmittedChart RealizeTapeRecognition RealizeTapeMinimum
open AppMixedSuffix (valid_bounded)
set_option linter.unusedSectionVars false
variable {K N c m n t x y u : ℕ} {P Q : Pat} {xs : List ℕ} {w : LTerm}

abbrev Candidate := List ℕ × LTerm

def value (a : Candidate) := price (last a.1) a.2

def entries (m : ℕ) (P : Pat) (n : ℕ) : List Candidate :=
  (pool P n).flatMap fun xs =>
    if input m xs then
      ((RealizeRowSolver.choices (last xs+1)).filter (endCheck (last xs+1) P xs)).map (xs,·)
    else []

theorem mem_entries :
    (xs,w) ∈ entries m P n ↔ Record m P xs w ∧ last xs ≤ n ∧
      w ∈ RealizeRowSolver.choices (last xs+1) := by
  rw [entries,List.mem_flatMap]
  constructor
  · rintro ⟨ys,h,v⟩
    split at v
    · rename_i t
      obtain ⟨z,g,e⟩ := List.mem_map.mp v
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨l,a⟩ := pool_iff.mp h
      exact ⟨⟨l,t,(List.mem_filter.mp g).2⟩,a,(List.mem_filter.mp g).1⟩
    · contradiction
  · rintro ⟨a,h,u⟩
    exact ⟨xs,pool_iff.mpr ⟨a.fits,h⟩,by
      rw [if_pos a.starts]
      exact List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨u,a.ends⟩,rfl⟩⟩

theorem from_chart (C : Chart K m P) (h : C.top ≤ n) :
    ∃ a ∈ entries m P n, value a = C.key := by
  obtain ⟨v,u,a,e⟩ := (record_of_chart C).replica
  refine ⟨_,mem_entries.mpr ⟨a,(list_top C).trans_le h,u⟩,?_⟩
  change price (last (listOf C)) v = _
  rw [←e,list_top]
  rfl

theorem from_entry {a : Candidate} (h : a ∈ entries m P n) :
    ∃ C : Chart (n+1) m P, C.theta = read a.1 ∧ C.top = last a.1 ∧
      C.word = a.2 ∧ C.key = value a := by
  rcases a with ⟨xs,w⟩
  have f := mem_entries.mp h
  exact f.1.chart (Nat.lt_succ_of_le f.2.1)

def pick (m : ℕ) (P : Pat) (n : ℕ) (h : entries m P n ≠ []) :=
  (entries m P n).minOn value h

variable (h : entries m P n ≠ [])

theorem picked : pick m P n h ∈ entries m P n := List.minOn_mem

theorem optimal (C : Chart K m P) : value (pick m P n h) ≤ C.key := by
  by_cases l : C.top ≤ n
  · obtain ⟨a,u,e⟩ := from_chart C l
    rw [←e]
    exact List.apply_minOn_le_of_mem (f:=value) u
  obtain ⟨D,_,_,_,e⟩ := from_entry (picked h)
  rw [←e]
  exact D.key_lt_table.le.trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : n+1 ≤ C.top)).trans (Nat.le_add_right ..))

def Keys (P : Pat) (m : ℕ) : Set ℕ := {k | ∃ K, ∃ C : Chart K m P, C.key = k}

theorem least : IsLeast (Keys P m) (value (pick m P n h)) := by
  obtain ⟨C,_,_,_,e⟩ := from_entry (picked h)
  exact ⟨⟨_,C,e⟩,fun _ ⟨_,D,r⟩ => (optimal h D).trans_eq r⟩

theorem stable_value (g : entries m P t ≠ []) :
    value (pick m P n h) = value (pick m P t g) :=
  (least h).unique (least g)

theorem compiled_iff : entries m P n ≠ [] ↔ Nonempty (Chart (n+1) m P) := by
  constructor
  · intro f
    exact ⟨(from_entry (picked f)).choose⟩
  · rintro ⟨C⟩
    obtain ⟨_,e,_⟩ := from_chart C (Nat.le_of_lt_succ C.good.active)
    exact List.ne_nil_of_mem e


end LogicUnity.CrossRepo.RealizeTapeCost

#print axioms LogicUnity.CrossRepo.RealizeTapeCost.mem_entries
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.from_chart
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.from_entry
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.picked
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.optimal
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.least
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.stable_value
#print axioms LogicUnity.CrossRepo.RealizeTapeCost.compiled_iff

