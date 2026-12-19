import LogicUnity.CrossRepo.RealizeFiniteObservers
import LogicUnity.CrossRepo.RealizeQiUniversality

/-!
# Solving for an unknown row witness on a finite dyadic chart

Tests of either sign may share one witness. The solver uses a single
table, with an explicit cutoff and an explicit pure output term. It
has no measure, freeness or F-total parameter.
-/

namespace LogicUnity.CrossRepo.RealizeRowSolver

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open AppFiniteSourceSupply RealizeAbstractTables AppRibbonCopy RealizeLaverLists
open RealizeQiSource RealizeFiniteObservers

def check (N : ℕ) (w : LTerm) (xs : List ℕ) (k : ℕ) : Bool :=
  decide (0 < xs.length) && decide (sigN N w = xs.getD 0 0) &&
    (List.range (xs.length-k)).all (fun i =>
      decide (actN N w (xs.getD i 0) = xs.getD (i+k) 0))

theorem check_iff (N : ℕ) (w : LTerm) (xs : List ℕ) (k : ℕ) :
    check N w xs k = true ↔ AppFiniteSourceSupply.Row N w xs k := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    AppFiniteSourceSupply.Row]
  constructor
  · rintro ⟨⟨p,e⟩,h⟩
    refine ⟨⟨p,by rwa [List.getD_eq_getElem _ _ p] at e⟩,fun i l => ?_⟩
    specialize h i (by omega)
    rwa [List.getD_eq_getElem _ _ (show i < xs.length by omega),List.getD_eq_getElem _ _ l] at h
  · rintro ⟨⟨p,e⟩,h⟩
    refine ⟨⟨p,by rwa [List.getD_eq_getElem _ _ p]⟩,fun i l => ?_⟩
    have t : i+k < xs.length := by omega
    rw [List.getD_eq_getElem _ _ (show i < xs.length by omega),List.getD_eq_getElem _ _ t]
    exact h _ t

theorem sig_eq {N : ℕ} {w v : LTerm} (e : evalL N w = evalL N v) : sigN N w = sigN N v := by
  apply le_antisymm
  · rw [sigN_at_table v (sigN_le _ _),← e]
    exact (sigN_at_table w (sigN_le N w)).mp le_rfl
  · rw [sigN_at_table w (sigN_le _ _),e]
    exact (sigN_at_table v (sigN_le N v)).mp le_rfl

theorem check_eq {N : ℕ} {w v : LTerm} (e : evalL N w = evalL N v) (xs : List ℕ) (k : ℕ) :
    check N w xs k = check N v xs k := by
  have a : actN N w = actN N v := by
    funext i
    apply sig_eq
    change value (2^N) (evalL N w) _ = value (2^N) (evalL N v) _
    rw [e]
  simp only [check,sig_eq e,a]

structure Test where
  pins : List ℕ
  step : ℕ
  sign : Bool
  deriving DecidableEq, Repr

def cut (T : List Test) := (T.flatMap Test.pins).foldr max 0 + 1

theorem mem_max {x : ℕ} {xs : List ℕ} (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|t
    · exact le_max_left _ _
    exact (ih t).trans (le_max_right _ _)

theorem bound {T : List Test} {t : Test} (h : t ∈ T) : ∀ i ∈ t.pins, i < cut T :=
  fun _ l => Nat.lt_succ_of_le (mem_max (List.mem_flatMap.mpr ⟨_,h,l⟩))

def passes (T : List Test) (w : LTerm) : Bool :=
  T.all (fun t => check (cut T) w t.pins t.step == t.sign)

def choices (N : ℕ) := (List.range (2^N)).map shiftWord

def solve (T : List Test) : Option LTerm := (choices (cut T)).find? (passes T)

theorem replica (N : ℕ) (w : LTerm) :
    ∃ v ∈ choices N, evalL N w = evalL N v := by
  obtain ⟨p,l⟩ := evalL_range N w
  refine ⟨shiftWord (evalL N w-1),List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩,?_⟩
  rw [shiftWord_eval,Nat.sub_add_cancel p,positiveResidue_identity p l]

theorem solve_iff (T : List Test) : (solve T).isSome = true ↔ ∃ w, passes T w = true := by
  rw [solve,List.find?_isSome]
  constructor
  · rintro ⟨w,_,e⟩; exact ⟨w,e⟩
  rintro ⟨w,e⟩
  obtain ⟨v,m,d⟩ := replica (cut T) w
  refine ⟨v,m,?_⟩
  simpa only [passes,check_eq d] using e

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α) (j : E.A)

def Satisfies (x : E.A) (T : List Test) :=
  ∀ t ∈ T, RowActs E x (t.pins.map (gamma E j)) t.step ↔ t.sign = true

theorem passes_iff {T : List Test} {x : E.A} {w : LTerm}
    (u : Matches E j (cut T) x w) :
    passes T w = true ↔ Satisfies E j x T := by
  simp only [passes,List.all_eq_true,beq_iff_eq,Satisfies]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro h
  rw [u.row (bound h),← check_iff]
  cases t.sign <;> cases check (cut T) w t.pins t.step <;> simp

theorem result {T : List Test} {w : LTerm} (e : solve T = some w) :
    Satisfies E j (term E j w) T :=
  (passes_iff E j (atom E j (cut T) w)).mp (List.find?_some e)

theorem pure_iff (T : List Test) :
    (solve T).isSome = true ↔ ∃ w, Satisfies E j (term E j w) T := by
  rw [solve_iff]
  exact exists_congr fun w => passes_iff E j (atom E j (cut T) w)

variable {E} {C : ComposeLaws E} (L : Laver E C)

include L in
theorem all_iff (T : List Test) :
    (solve T).isSome = true ↔ ∃ a, Satisfies E j (eval C j a) T := by
  constructor
  · intro h
    obtain ⟨w,k⟩ := (pure_iff E j T).mp h
    exact ⟨RealizeQiComparison.pure w,by rwa [RealizeQiUniversality.eval_pure]⟩
  · rintro ⟨a,h⟩
    obtain ⟨w,r⟩ := RealizeFiniteObservers.finite C j L a (cut T)
    exact (solve_iff T).mpr ⟨w,(passes_iff E j r).mpr h⟩

def witness (xs : List ℕ) (k : ℕ) := solve [⟨xs,k,true⟩]

theorem witness_iff (xs : List ℕ) (k : ℕ) :
    (witness xs k).isSome = true ↔
      ∃ w, RowActs E (term E j w) (xs.map (gamma E j)) k := by
  simp [witness,pure_iff E j,Satisfies]

include L in
theorem witness_code_iff (xs : List ℕ) (k : ℕ) :
    (witness xs k).isSome = true ↔
      ∃ a, RowActs E (eval C j a) (xs.map (gamma E j)) k := by
  simp [witness,all_iff j L,Satisfies]

end LogicUnity.CrossRepo.RealizeRowSolver

#print axioms LogicUnity.CrossRepo.RealizeRowSolver.result
#print axioms LogicUnity.CrossRepo.RealizeRowSolver.pure_iff
#print axioms LogicUnity.CrossRepo.RealizeRowSolver.all_iff
#print axioms LogicUnity.CrossRepo.RealizeRowSolver.witness_code_iff
