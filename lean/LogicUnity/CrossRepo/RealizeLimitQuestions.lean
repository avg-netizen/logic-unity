import LogicUnity.CrossRepo.RealizeLimitTopology
import LogicUnity.CrossRepo.RealizeAbstractRecovery

/-!
# The finite critical questions are the clopens of the table limit

A positive atom asks if an iterate of right application to the
generator has reached a dyadic critical threshold. A disjunction of
atoms at a single level suffices for every clopen. Logical equivalence
is decidable on finite powers, without F-total.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeAbstractTables

inductive Question
  | empty
  | high (n k : ℕ)
  | neg (q : Question)
  | either (p q : Question)
  deriving DecidableEq, Repr

namespace Question

def depth : Question → ℕ
  | .empty => 0
  | .high n _ => n
  | .neg q => q.depth
  | .either p q => max p.depth q.depth

def test (a : LTerm) : Question → Bool
  | .empty => false
  | .high n k => decide (evalL n (spin a k) = 2^n)
  | .neg q => !(test a q)
  | .either p q => test a p || test a q

def yes (x : Point) : Question → Bool
  | .empty => false
  | .high n k => decide (evalL n (spin (sample x n) k) = 2^n)
  | .neg q => !(yes x q)
  | .either p q => yes x p || yes x q

theorem spin_eq {a b : LTerm} {n : ℕ} (e : evalL n a = evalL n b) (k) :
    evalL n (spin a k) = evalL n (spin b k) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    simp only [spin,evalL,ih]

theorem on_word (a : LTerm) (q : Question) : yes (word a) q = test a q := by
  induction q with
  | empty => rfl
  | high n k =>
    have b : evalL n (sample (word a) n) = evalL n a := sample_eq _ le_rfl
    rw [yes,test,spin_eq b]
  | neg q h => rw [yes,test,h]
  | either p q h g => rw [yes,test,h,g]

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α) (j : E.A)

def reads (a : LTerm) : Question → Prop
  | .empty => False
  | .high n k => gamma E j n ≤ E.crit (term E j (spin a k))
  | .neg q => ¬reads a q
  | .either p q => reads a p ∨ reads a q

theorem semantics (a : LTerm) (q : Question) : yes (word a) q = true ↔ reads E j a q := by
  rw [on_word]
  induction q with
  | empty => simp [test,reads]
  | high => simp only [test,decide_eq_true_eq,reads,at_top E j]
  | neg q h => simp [test,reads,←h]
  | either p q h g => simp only [test,Bool.or_eq_true,h,g,reads]

theorem at_depth (q : Question) {n : ℕ} (l : q.depth ≤ n) {x y : Point} (e : x.val n = y.val n) :
    yes x q = yes y q := by
  induction q with
  | empty => rfl
  | high k t =>
    have u := earlier x y (show k ≤ n from l) e
    rw [yes,yes,show sample x k = sample y k by rw [sample,sample,u]]
  | neg q h => rw [yes,yes,h l]
  | either p q h g =>
    rw [depth,max_le_iff] at l
    rw [yes,yes,h l.1,g l.2]

def set (q : Question) := {x : Point | yes x q = true}

theorem clopen (q : Question) : IsClopen q.set :=
  (clopen_iff _).mpr ⟨q.depth,fun _ _ e => iff_of_eq (congrArg (· = true) (at_depth q le_rfl e))⟩

theorem atom (x y : Point) (n : ℕ) :
    yes x (.high n (2^n-y.val n)) = true ↔ x.val n = y.val n := by
  have h : evalL n (spin (sample y n) (2^n-y.val n)) = 2^n := by
    have b := (range y n).2
    rw [spin_read n (sample y n) _ (by rw [sample_eq _ le_rfl]),sample_eq _ le_rfl,
      Nat.add_sub_of_le b]
  rw [yes,decide_eq_true_eq]
  constructor
  · intro a
    have d := spin_back _ _ (a.trans h.symm)
    rwa [sample_eq _ le_rfl,sample_eq _ le_rfl] at d
  · intro e
    rwa [show sample x n = sample y n by rw [sample,sample,e]]

def disj (n : ℕ) : List ℕ → Question
  | [] => .empty
  | i::is => .either (.high n (2^n-i)) (disj n is)

theorem disj_spec (x : Point) (n : ℕ) (xs : List ℕ)
    (b : ∀ i ∈ xs, 0 < i ∧ i ≤ 2^n) :
    yes x (disj n xs) = true ↔ x.val n ∈ xs := by
  induction xs with
  | nil => simp [yes,disj]
  | cons i is ih =>
    let y := word (shiftWord (i-1))
    obtain ⟨p,u⟩ := b i (by simp)
    have r : y.val n = i := by
      change evalL n (shiftWord _) = i
      rw [shiftWord_eval,Nat.sub_add_cancel p,Proofs.III25.positiveResidue_identity p u]
    have e := atom x y n
    rw [r] at e
    rw [disj,yes,Bool.or_eq_true,e,ih (fun _ m => b _ (List.mem_cons_of_mem _ m)),List.mem_cons]

theorem normal (S : Set Point) (c : IsClopen S) :
    ∃ n xs, (∀ i ∈ xs, 0 < i ∧ i ≤ 2^n) ∧ S = (disj n xs).set := by
  classical
  obtain ⟨n,h⟩ := (clopen_iff S).mp c
  let xs := (List.range (2^n)).filterMap fun i =>
    if word (shiftWord i) ∈ S then some (i+1) else none
  have spec (i) : i ∈ xs ↔ 0 < i ∧ i ≤ 2^n ∧ word (shiftWord (i-1)) ∈ S := by
    unfold xs
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨r,a,b⟩
      rw [List.mem_range] at a
      split at b
      · obtain rfl := Option.some.inj b
        exact ⟨Nat.succ_pos _,a,by simpa⟩
      · contradiction
    · rintro ⟨p,l,a⟩
      exact ⟨i-1,List.mem_range.mpr (by omega),by rw [if_pos a,Nat.sub_add_cancel p]⟩
  have b : ∀ i ∈ xs, 0 < i ∧ i ≤ 2^n := fun i m =>
    ⟨((spec _).mp m).1,((spec _).mp m).2.1⟩
  refine ⟨n,xs,b,?_⟩
  ext x
  change x ∈ S ↔ yes x (disj n xs) = true
  rw [disj_spec _ _ _ b,spec]
  have t : word (sample x n) ∈ S ↔ x ∈ S := h _ _ (sample_eq x le_rfl)
  exact ⟨fun m => ⟨(range x n).1,(range x n).2,t.mpr m⟩,fun m => t.mp m.2.2⟩

def same (p q : Question) : Bool :=
  (List.range (2^(max p.depth q.depth))).all (fun i => test (shiftWord i) p == test (shiftWord i) q)

theorem same_iff (p q : Question) : same p q = true ↔ ∀ x, yes x p = yes x q := by
  simp only [same,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · intro h x
    let n := max p.depth q.depth
    let y := word (sample x n)
    have e : y.val n = x.val n := sample_eq _ le_rfl
    rw [←at_depth p (le_max_left _ _) e,←at_depth q (le_max_right _ _) e]
    have b := range x n
    exact (on_word _ p).trans ((h (x.val n-1) (by unfold n at *;omega)).trans (on_word _ q).symm)
  · intro h i _
    rw [←on_word,←on_word,h]

end Question
end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Question.semantics
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Question.clopen
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Question.normal
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Question.same_iff
