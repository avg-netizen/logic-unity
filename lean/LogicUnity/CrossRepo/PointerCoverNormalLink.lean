import LogicUnity.CrossRepo.PointerCoverNormalScope

/-!
# A pure exponent made entirely of links acts on one chosen child
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
open Script
variable {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}
variable {u v a b c e : Expr} {s t : Cnf} {f g : NONote}
open TransfiniteVeblenCodeSem (Diag FixAll sec_fix sec_zero_coef base_fix_of_sec)
open Alexander313.Carlson (coreBound)
variable {a' b' : Expr} {m : ℕ}
open Parse (occurs occurs_process)
variable {A H : Script} {l : ℕ} {z : Word}
variable {X : Type 1} [PartialOrder X] [Flow X]
open Flow
variable {ρ σ : ℕ → X} {rnk : ℕ → K}

theorem eval_free (a : Script) (v : ∀ i, occurs i a → ρ i = σ i) :
    Script.eval ρ a = Script.eval σ a := by
  induction a with
  | nil => rfl
  | say i => exact v i rfl
  | seq s t l r =>
    rw [Script.eval,Script.eval,l (fun i a => v i (.inl a)),r (fun i a => v i (.inr a))]
  | loop s t l _ => rw [Script.eval,Script.eval,l v]

/-- A renaming can identify old names. Allocation of new ones has to
stay injective and disjoint from the old ones. -/
theorem rename_out (f : ℕ → ℕ) (a : Word)
    (l : ∀ i p, f p = j+i ↔ p = d+i) (v : ∀ p, σ (f p) = ρ p) :
    out σ j (a.map f) = out ρ d a := by
  induction a generalizing X j d with
  | nil => rfl
  | cons p a h =>
    rw [List.map_cons,out_cons,out_cons,v]
    have w : ∀ i p, f p = j+1+i ↔ p = d+1+i := by
      intro i k
      rw [add_assoc,add_assoc]
      exact l _ _
    refine congrArg (fun t => Act.run t (ρ p)) (h w ?_)
    intro i
    have e : f i = j ↔ i = d := l 0 i
    simp only [Script.liftAt,v,e]

theorem eval_rep (x : X) (a : Script) :
    Script.eval (fun _ => x) a = rep x a.size := by
  induction a with
  | nil => exact (rep_zero _).symm
  | say i => exact (rep_one _).symm
  | seq s t p q => rw [Script.eval,p,q,Script.size,rep_add]
  | loop s t p _ => rw [Script.eval,p,Script.size,rep_mul];rfl

theorem repeat_jump (x y : K) :
    Act.run (rep (Act.jump : Act K) y) x = x * ω^y := by
  have u := @profile_jump K _ _
  apply le_antisymm
  · simpa only [Flow.finish,one_mul,up,rep_ord] using u.upper one_pos x y
  simpa only [one_mul,up,rep_ord] using u.lower one_pos x y

/-- In a fresh block at address d, replace every root of a pure
exponent word by a link to that address. -/
def target (d p : ℕ) := if p < 3 then d else d+1+(p-3)

def term (d i : ℕ) (w : Word) := i :: w.map (target d)

theorem term_scope (h : i < d) (u : Allowed w) : Scoped d (term d i w) := by
  intro k l
  cases k with
  | zero => exact h
  | succ k =>
    simp only [term,List.length_cons,List.length_map] at l
    have := scoped_of_allowed u k (by omega)
    simp only [term,List.getElem_cons_succ,List.getElem_map,target]
    split_ifs <;> omega

theorem term_value (rnk : ℕ → K) (h : i < d) (u : Allowed w) :
    amount rnk d (term d i w) = rnk i * ω^(code w).size := by
  rw [amount,term,out_cons,rates,if_pos h]
  let σ := Script.liftAt d (rates d rnk)
  have t : ∀ j p, target d p = d+1+j ↔ p = 3+j := by
    intro j p
    unfold target
    split_ifs <;> omega
  rw [rename_out (ρ := fun p => σ (target d p)) _ _ t (fun _ => rfl)]
  change Act.run (Script.eval _ (code w)) _ = _
  have l : ∀ p, occurs p (code w) → σ (target d p) = Act.jump := by
    intro p v
    have e := bound_free (scoped_of_allowed u) v
    simp [σ,target,e,Script.liftAt]
  rw [eval_free _ (σ := fun _ => Act.jump) l,eval_rep,repeat_jump]

#print axioms rename_out
#print axioms repeat_jump
#print axioms term_scope
#print axioms term_value

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
