import LogicUnity.CrossRepo.RealizeDyadicSlots
import LogicUnity.CrossRepo.AppFiniteCriticalAction

/-!
# Application using four slot queries

For the image of slot i use its level n, read g at start n and f at
that result, then query both maps at the last slot of the resulting
block. The two values determine the application on all of block n.
Every computation below the word action is finite.
-/

namespace LogicUnity.CrossRepo.RealizeDyadicApplication

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppMovingObserver
open RealizeDyadicSlots AppFiniteCriticalAction

abbrev Map := ℕ → ℕ

def undo (i : ℕ) := if column i = 1 then 2^(level i) else column i - 1

def table (f : Map) (n : ℕ) : ℕ :=
  PositiveResidue (2^n) (undo (f (mark n .gen)))

def representative (f : Map) (n : ℕ) : LTerm := shiftWord (table f n - 1)

def bound (f g : Map) (n : ℕ) := level (f (g (start n)))

def query (f g : Map) (i : ℕ) :=
  let n := level i
  let N := bound f g n
  let w := LTerm.dot (representative f N) (representative g N)
  mark (actN N w n) (.dot w (label i))

theorem four_queries {f g f' g' : Map} {i : ℕ}
    (e₀ : g (start (level i)) = g' (start (level i)))
    (e₁ : f (g (start (level i))) = f' (g (start (level i))))
    (e₂ : f (mark (bound f g (level i)) .gen) = f' (mark (bound f g (level i)) .gen))
    (e₃ : g (mark (bound f g (level i)) .gen) = g' (mark (bound f g (level i)) .gen)) :
    query f g i = query f' g' i := by
  have hb : bound f g (level i) = bound f' g' (level i) := by rw [bound,bound,e₁,e₀]
  simp only [query,←hb,representative,table,e₂,e₃]

theorem column_mark (n : ℕ) (a : LTerm) : column (mark n a) = evalL n a := by
  rw [column,level_mark,mark]
  have := evalL_range n a
  omega

theorem undo_first (n : ℕ) (a : LTerm) : undo (mark n (.dot a .gen)) = evalL n a := by
  rw [undo,column_mark,level_mark]
  change (if value (2^n) (evalL n a) 1 = 1 then 2^n
    else value (2^n) (evalL n a) 1 - 1) = _
  obtain ⟨pos,le⟩ := evalL_range n a
  rcases le.eq_or_lt with h|h
  · rw [h,(value_source _).top Nat.one_pos Nat.one_le_two_pow,if_pos rfl]
  · rw [(value_source _).first pos h,if_neg (by omega)]
    omega

variable (H : Leveled)

theorem table_move (a : LTerm) (n : ℕ) : table (move H a) n = evalL n a := by
  rw [table,move_mark,undo_first]
  exact evalL_residue (AppSourceSupply.le_act (canonicalAlgebra H)
    (Quotient.mk termSetoid a) n) a

theorem value_representative (a : LTerm) (n : ℕ) :
    evalL n (representative (move H a) n) = evalL n a := by
  rw [representative,table_move,shiftWord_eval,Nat.sub_add_cancel (evalL_range _ _).1,
    positiveResidue_identity (evalL_range _ _).1 (evalL_range _ _).2]

theorem bound_move (a b : LTerm) (n : ℕ) :
    action H (.dot a b) n ≤ bound (move H a) (move H b) n := by
  rw [bound,move_start,move_start,←mark_top (action H a (action H b n)),level_mark,
    ←action_app]
  exact (action_mono H _).monotone
    (AppSourceSupply.le_act (canonicalAlgebra H) (Quotient.mk termSetoid a) n)

theorem agree_below {N : ℕ} {a b : LTerm} (eq : evalL N a = evalL N b)
    (n : ℕ) (h : n ≤ N) : evalL n a = evalL n b := by
  rw [←evalL_residue h a,←evalL_residue h b,eq]

theorem act_of_table {N : ℕ} {a b : LTerm} (eq : evalL N a = evalL N b)
    (n : ℕ) (h : action H b n ≤ N) : actN N a n = action H b n := by
  have e : sigN N (.dot a (dyadic n)) = sigN N (.dot b (dyadic n)) := by
    apply sigN_eq_of_zeros
    intro k hk
    change value _ (evalL k a) _ = _ ↔ value _ (evalL k b) _ = _
    rw [agree_below eq k hk]
  rw [actN,e,sigN_agrees H]
  exact min_eq_right h

theorem query_move (a b : LTerm) : query (move H a) (move H b) = move H (.dot a b) := by
  funext i
  let n := level i
  let N := bound (move H a) (move H b) n
  let t := LTerm.dot (representative (move H a) N) (representative (move H b) N)
  have e : evalL N t = evalL N (.dot a b) := by
    change value _ (evalL N (representative (move H a) N))
      (evalL N (representative (move H b) N)) = _
    rw [value_representative,value_representative]
    rfl
  have l : action H (.dot a b) n ≤ N := bound_move H a b n
  change mark (actN N t n) (.dot t (label i)) =
    mark (action H (.dot a b) n) (.dot (.dot a b) (label i))
  rw [act_of_table H e n l,mark_eq]
  refine ⟨rfl,?_⟩
  change value _ (evalL _ t) _ = _
  rw [agree_below e _ l]
  rfl

theorem query_slots (a b : Canonical) : query (slots H a) (slots H b) = slots H (canonDot a b) :=
  Quotient.inductionOn₂ a b (query_move H)

theorem table_slots (a : Canonical) (n : ℕ) : table (slots H a) n = evalL n (read a) := by
  refine Quotient.inductionOn a ?_
  intro t
  exact (table_move H t n).trans (read_mk t n).symm

theorem application_ld (a b c : Canonical) :
    query (slots H a) (query (slots H b) (slots H c)) =
      query (query (slots H a) (slots H b)) (query (slots H a) (slots H c)) := by
  simp only [query_slots]
  rw [canonDot_ld]

end LogicUnity.CrossRepo.RealizeDyadicApplication

#print axioms LogicUnity.CrossRepo.RealizeDyadicApplication.four_queries
#print axioms LogicUnity.CrossRepo.RealizeDyadicApplication.table_move
#print axioms LogicUnity.CrossRepo.RealizeDyadicApplication.query_move
#print axioms LogicUnity.CrossRepo.RealizeDyadicApplication.query_slots
#print axioms LogicUnity.CrossRepo.RealizeDyadicApplication.application_ld
