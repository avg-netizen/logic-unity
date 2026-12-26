import LogicUnity.CrossRepo.RoadNamesInfo
/-!
# What a finite table does not show

A family of systems on the natural numbers, one for each program e, with steps given uniformly by one program: x+1 steps to x as long as program e has not stopped within x+1 steps; after that there are no steps.
The proposal is always the same: "the rank of x is x".

* **`right_iff`**: the proposal is right for e exactly if program e does not stop.
* **`right_upto`**: it is right up to x as long as program e has not stopped within x steps. So a wrong proposal can pass up to any size.
* **`no_table`**: no computable bound f(e) has the property "right up to f(e), so right everywhere".
* **`not_re`**: the right proposals cannot even be listed by a program.
Every single system of the family has a computable rank (`rank_eq`): the reason is not that names are missing.
-/
namespace LogicUnity.CrossRepo.RoadFootSearch
open Ordinal
open Nat.Partrec (Code)
open Nat.Partrec.Code

/-- program e has stopped (input 0) within k steps -/
def Stops (e : Code) (k : ℕ) : Prop := (evaln k e 0).isSome = true
instance (e : Code) (k : ℕ) : Decidable (Stops e k) := inferInstanceAs (Decidable (_ = true))

theorem Stops.mono {e : Code} {k l : ℕ} (h : k ≤ l) (hk : Stops e k) : Stops e l := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk
  exact Option.isSome_iff_exists.2 ⟨v, evaln_mono h hv⟩

theorem dom_iff {e : Code} : (eval e 0).Dom ↔ ∃ k, Stops e k := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := evaln_complete.1 (Part.get_mem h)
    exact ⟨k, Option.isSome_iff_exists.2 ⟨_, hk⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk
    exact Part.dom_iff_mem.2 ⟨v, evaln_complete.2 ⟨k, hv⟩⟩

/-- the calls of x in the system of program e -/
def step (e : Code) (x : ℕ) : List ℕ := if Stops e x then [] else (if x = 0 then [] else [x - 1])

def Rel (e : Code) (y x : ℕ) : Prop := y ∈ step e x

theorem rel_iff {e : Code} {y x : ℕ} : Rel e y x ↔ ¬ Stops e x ∧ x = y + 1 := by
  unfold Rel step
  split_ifs with h h0
  · simp [h]
  · simp [h0]
  · simp only [List.mem_singleton, h, not_false_eq_true, true_and]; omega

theorem rel_lt {e : Code} {y x : ℕ} (h : Rel e y x) : y < x := by
  have := (rel_iff.1 h).2; omega

instance (e : Code) : IsWellFounded ℕ (Rel e) := ⟨Subrelation.wf (fun h => rel_lt h) Nat.lt_wfRel.wf⟩

theorem rank_eq (e : Code) (x : ℕ) :
    IsWellFounded.rank (Rel e) x = if Stops e x then 0 else (x : Ordinal) := by
  induction x with
  | zero =>
    have : IsWellFounded.rank (Rel e) 0 = 0 := by
      rw [IsWellFounded.rank_eq]
      refine le_antisymm (Ordinal.iSup_le fun y => ?_) zero_le
      have := (rel_iff.1 y.2).2; omega
    simp [this]
  | succ x ih =>
    split_ifs with h
    · rw [IsWellFounded.rank_eq]
      refine le_antisymm (Ordinal.iSup_le fun y => ?_) zero_le
      exact absurd h (rel_iff.1 y.2).1
    · have hx : ¬ Stops e x := fun hs => h (hs.mono (Nat.le_succ x))
      rw [if_neg hx] at ih
      rw [IsWellFounded.rank_eq]
      apply le_antisymm
      · refine Ordinal.iSup_le fun y => ?_
        have hy : (y : ℕ) = x := by have := (rel_iff.1 y.2).2; omega
        rw [hy, ih]; simp
      · have hr : Rel e x (x + 1) := rel_iff.2 ⟨h, rfl⟩
        have := Ordinal.le_iSup (fun y : {y // Rel e y (x + 1)} => Order.succ (IsWellFounded.rank (Rel e) y)) ⟨x, hr⟩
        simpa [ih] using this

/-- the proposal is right at x -/
def Right (e : Code) (x : ℕ) : Prop := IsWellFounded.rank (Rel e) x = x

theorem right_upto {e : Code} {x : ℕ} (h : ¬ Stops e x) : ∀ y ≤ x, Right e y := by
  intro y hy
  have : ¬ Stops e y := fun hs => h (hs.mono hy)
  simp [Right, rank_eq, this]

theorem wrong_of_stops {e : Code} {x : ℕ} (h0 : x ≠ 0) (h : Stops e x) : ¬ Right e x := by
  simp only [Right, rank_eq, h, if_true]
  exact fun hx => h0 (by exact_mod_cast hx.symm)

theorem right_iff (e : Code) : (∀ x, Right e x) ↔ ¬ (eval e 0).Dom := by
  rw [dom_iff]
  constructor
  · rintro h ⟨k, hk⟩
    exact wrong_of_stops (Nat.succ_ne_zero k) (hk.mono (Nat.le_succ k)) (h _)
  · intro h x
    exact right_upto (fun hs => h ⟨x, hs⟩) x le_rfl

theorem not_re : ¬ REPred fun e : Code => ∀ x, Right e x := by
  have h := ComputablePred.halting_problem_not_re 0
  simpa only [right_iff] using h

theorem no_table : ¬ ∃ f : Code → ℕ, Computable f ∧ ∀ e, (∀ x ≤ f e, Right e x) → ∀ x, Right e x := by
  rintro ⟨f, hf, H⟩
  refine ComputablePred.halting_problem 0 ?_
  have key : ∀ e : Code, (eval e 0).Dom ↔ (evaln (f e) e 0).isSome = true := by
    intro e
    constructor
    · intro hd
      by_contra hs
      exact (right_iff e).1 (H e (right_upto hs)) hd
    · intro hs; exact dom_iff.2 ⟨f e, hs⟩
  have hc : Computable fun e : Code => (evaln (f e) e 0).isSome :=
    (Primrec.option_isSome.comp primrec_evaln).to_comp.comp ((hf.pair Computable.id).pair (Computable.const 0))
  refine ComputablePred.computable_iff.2 ⟨_, hc, ?_⟩
  funext e; exact propext (key e)

/-- the steps are given by one program for the whole family -/
theorem step_computable : Computable fun p : Code × ℕ => step p.1 p.2 := by
  have h1 : Primrec fun p : Code × ℕ => (evaln p.2 p.1 0).isSome :=
    (Primrec.option_isSome.comp primrec_evaln).comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0))
  have h2 : Primrec fun p : Code × ℕ => (if p.2 = 0 then ([] : List ℕ) else [p.2 - 1]) :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const [])
      (Primrec.list_cons.comp (Primrec.pred.comp Primrec.snd) (Primrec.const []))
  exact (Primrec.ite (Primrec.eq.comp h1 (Primrec.const true)) (Primrec.const []) h2).to_comp

#print axioms no_table
#print axioms not_re
#print axioms step_computable
end LogicUnity.CrossRepo.RoadFootSearch
